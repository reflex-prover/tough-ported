//! Port of tough/src/io.rs and tough/src/fetch.rs: a download with its size limit and its digest.
//!
//! [port, T5] upstream wraps the transport's stream in two adapters; here one structure holds the stream and what the
//! adapters keep, and `poll_next` does what they do, in their order.
use vstd::prelude::*;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use super::coupling::*;
use super::error::{Error, Result, TransportErrorKind};
use super::given::*;
use super::host::{Host, asked_at, trouble};
use super::map::same_bytes;

verus! {

broadcast use io_facts;

pub struct DigestAdapter<H: Host> { pub hash: Vec<u8>, pub digest: H::Digest }

pub struct TransportStream<H: Host> {
    pub stream: H::Stream,
    pub size: u64,
    pub max_size: u64,
    pub digest: Option<DigestAdapter<H>>,
}

/// The hash a download must have.
pub open spec fn hash_of<H: Host>(d: Option<DigestAdapter<H>>) -> Option<Hash> { match d { Some(d) => Some(d.hash@), None => None } }

/// Within the limit, and with the hash.
pub open spec fn passed(e: Env, bytes: Bytes, max: nat, h: Option<Hash>) -> bool { bytes.len() <= max && (h matches Some(h) ==> (e.sha256)(bytes) == h) }

pub open spec fn of_download(e: Error) -> bool { e is Transport || e is MaxSizeExceeded || e is HashMismatch }

impl<H: Host> TransportStream<H> {
    pub open spec fn live(&self) -> bool {
        self.size == self.stream@.len() && self.size <= self.max_size && (self.digest matches Some(d) ==> d.digest@ == self.stream@)
    }

    /// The download is not over, and is the answer to the request for `w` that waits for one.
    pub open spec fn awaited(&self, a: Acts, w: Want) -> bool { H::under_way(self.stream) && asked_at(a, H::request_of(self.stream), w) }

    /// The download is held to the length and the hash of the file that the client asked for.
    pub open spec fn held_to(&self, s: Client, w: Want) -> bool {
        s.cycle matches Some(y) && asked(y, w) && self.max_size == limit(y, w) && hash_of(self.digest) == hash_wanted(y, w) && (w is Target ==> y.waiting is None)
    }

    // [port, T4] [port, T5]
    pub fn poll_next(&mut self, io: &mut Io<H>, Ghost(want): Ghost<Want>) -> (r: Option<Result<Vec<u8>>>)
        requires old(self).live(), old(io).at(None), old(self).held_to(old(io).s(), want), old(self).awaited(old(io).acts(), want),
        ensures
            self.max_size == old(self).max_size, hash_of(self.digest) == hash_of(old(self).digest),
            match r {
                Some(Ok(b)) => self.live() && self.awaited(io.acts(), want) && self.stream@ == old(self).stream@ + b@ && b@.len() > 0 && io.at(None) && io.idle(*old(io)),
                Some(Err(e)) => io.gave_up(*old(io), want, e),
                None => self.stream@ == old(self).stream@ && io.at(Some(Msg::Data(self.stream@))) && io.idle(*old(io))
                    && passed(io.env(), self.stream@, self.max_size as nat, hash_of(self.digest)),
            },
    {
        proof { follows_self(*io); }
        match io.next(&mut self.stream, Ghost(want)) {
            Some(Ok(bytes)) => {
                // max_size_adapter. [port, T6] upstream's sum saturates
                let size = match self.size.checked_add(bytes.len() as u64) { Some(n) => n, None => { return Some(Err(self.too_long(io, Ghost(want)))); } };
                self.size = size;
                if self.size > self.max_size { return Some(Err(self.too_long(io, Ghost(want)))); }
                // DigestAdapter
                if let Some(d) = &mut self.digest { io.host.digest_update(&mut d.digest, &bytes); }
                Some(Ok(bytes))
            }
            Some(Err(kind)) => {
                io.record(Ghost(Label::NoFile(want, true, trouble(kind))));
                Some(Err(Error::Transport(kind)))
            }
            None => {
                if let Some(d) = &self.digest {
                    let result = io.host.digest_finish(&d.digest);
                    if !same_bytes(&result, &d.hash) {
                        return Some(Err(io.refuse(Ghost(want), Ghost(self.stream@), Ghost(Reason::Hash), Error::HashMismatch)));
                    }
                }
                None
            }
        }
    }

    /// [port, T3] the end of a download that is longer than it may be; upstream drops the stream.
    // [port, T4] [port, T5]
    fn too_long(&mut self, io: &mut Io<H>, Ghost(want): Ghost<Want>) -> (r: Error)
        requires
            old(io).at(None), old(io).s().cycle matches Some(y) && asked(y, want) && old(self).stream@.len() > limit(y, want),
            old(self).awaited(old(io).acts(), want),
        ensures self.max_size == old(self).max_size, hash_of(self.digest) == hash_of(old(self).digest), io.gave_up(*old(io), want, r), r is MaxSizeExceeded,
    {
        io.stop(&mut self.stream, Ghost(want));
        io.record(Ghost(Label::Cut(want, self.stream@)));
        Error::MaxSizeExceeded
    }

    /// `IntoVec::into_vec`: the whole file, or an error.
    // [port, T5] [port, T7]
    pub fn into_vec(self, io: &mut Io<H>, Ghost(want): Ghost<Want>) -> (r: Result<Vec<u8>>)
        requires self.live(), self.stream@ == Seq::<u8>::empty(), old(io).at(None), self.held_to(old(io).s(), want), self.awaited(old(io).acts(), want),
        ensures
            match r {
                Ok(v) => io.at(Some(Msg::Data(v@))) && io.idle(*old(io))
                    && passed(io.env(), v@, self.max_size as nat, hash_of(self.digest)),
                Err(e) => io.gave_up(*old(io), want, e),
            },
    {
        let mut this = self;
        let mut acc: Vec<u8> = Vec::new();
        proof { follows_self(*io); }
        loop
            invariant
                this.live(), this.stream@ == acc@, this.max_size == self.max_size, hash_of(this.digest) == hash_of(self.digest),
                io.at(None), io.idle(*old(io)), this.held_to(old(io).s(), want), this.awaited(old(io).acts(), want),
            decreases this.max_size - this.size,
        {
            let next = this.poll_next(io, Ghost(want));
            match next {
                Some(Ok(bytes)) => { append(&mut acc, &bytes); }
                Some(Err(e)) => { return Err(e); }
                None => { return Ok(acc); }
            }
        }
    }

    /// Writes the stream to a temporary file. If that fails the stream is dropped.
    // [port, T3] [port, T4] [port, T5]
    pub fn into_temp(self, io: &mut Io<H>, f: H::Temp, Ghost(want): Ghost<Want>, Ghost(dir): Ghost<H::Path>) -> (r: Result<H::Temp>)
        requires
            self.live(), self.stream@ == Seq::<u8>::empty(), old(io).at(None), self.held_to(old(io).s(), want), self.awaited(old(io).acts(), want),
            f@ == Seq::<u8>::empty(), H::lies_in(f, dir),
        ensures
            match r {
                Ok(f) => io.at(Some(Msg::Data(f@))) && io.idle(*old(io)) && passed(io.env(), f@, self.max_size as nat, hash_of(self.digest)) && H::lies_in(f, dir),
                Err(e) => io.gave_up(*old(io), want, e) || e is FileWrite && io.env().fails.contains(Call::WriteTemp) && io.at(None) && io.idle(*old(io)),
            },
    {
        broadcast use host_facts;
        let mut this = self;
        let mut f = f;
        proof { follows_self(*io); }
        loop
            invariant
                this.live(), this.stream@ == f@, H::lies_in(f, dir), this.max_size == self.max_size, hash_of(this.digest) == hash_of(self.digest),
                io.at(None), io.idle(*old(io)), this.held_to(old(io).s(), want), this.awaited(old(io).acts(), want),
            decreases this.max_size - this.size,
        {
            match this.poll_next(io, Ghost(want)) {
                Some(Ok(bytes)) => {
                    let ghost io1 = *io;
                    let r = io.host.temp_write(&mut f, &bytes);
                    proof { assert(io.same(io1)); }
                    if let Err(_) = r { return Err(Error::FileWrite); }
                }
                Some(Err(e)) => { return Err(e); }
                None => { return Ok(f); }
            }
        }
    }
}

/// The state after a wait for `w` that ended with this error.
pub open spec fn left_with(s: Client, w: Want, err: Error) -> Client {
    if w is Root && err == Error::Transport(TransportErrorKind::FileNotFound) { at_newest(s) } else { without(s, w) }
}

impl<H: Host> Io<H> {
    /// The wait for `w` ended without the file, and `err` says how.
    pub open spec fn gave_up(&self, old: Io<H>, w: Want, err: Error) -> bool {
        let l = self.acts().last().0;
        &&& self.at(None) && self.follows(old) && gave(self.log()) == gave(old.log()) && self.blames(old, err) && of_download(err)
        &&& self.acts() == old.acts().push((l, old.s())) && answers(l, w) && self.s() == left_with(old.s(), w, err)
        &&& self.went(old, part_of(w))
    }
}

/// `acc.extend(bytes)`
// [port, T7]
pub fn append(acc: &mut Vec<u8>, bytes: &Vec<u8>)
    ensures acc@ == old(acc)@ + bytes@,
{
    let mut i = 0;
    while i < bytes.len()
        invariant 0 <= i <= bytes@.len(), acc@ == old(acc)@ + bytes@.take(i as int),
        decreases bytes@.len() - i,
    {
        acc.push(bytes[i]);
        proof { assert(bytes@.take(i as int + 1) =~= bytes@.take(i as int).push(bytes@[i as int])); }
        i += 1;
    }
    proof { assert(bytes@.take(bytes@.len() as int) =~= bytes@); }
}

/// The file is asked for, and the download is held to `max` and `hash`; or the request failed.
pub open spec fn requested<H: Host>(r: Result<TransportStream<H>>, io: Io<H>, old: Io<H>, w: Want, at: Place, max: nat, hash: Option<Hash>) -> bool {
    let ask = Label::Ask(w, at);
    &&& io.at(None) && io.follows(old) && gave(io.log()) == gave(old.log())
    &&& io.went(old, part_of(w))
    &&& match r {
        Ok(st) => io.acts() == old.acts().push((ask, old.s())) && io.s() == asking(old.s(), w)
            && st.live() && st.awaited(io.acts(), w) && st.stream@ == Seq::<u8>::empty() && st.max_size == max && hash_of(st.digest) == hash,
        Err(e) => io.blames(old, e) && e is Transport && io.s() == (if w is Root { at_newest(asking(old.s(), w)) } else { without(asking(old.s(), w), w) })
            && io.acts() == old.acts().push((ask, old.s())).push((io.acts().last().0, asking(old.s(), w))) && answers(io.acts().last().0, w),
    }
}

// [port, T4] [port, T5]
pub fn fetch_max_size<H: Host>(io: &mut Io<H>, url: &H::Url, max_size: u64, Ghost(want): Ghost<Want>) -> (r: Result<TransportStream<H>>)
    requires old(io).at(None), can_ask(old(io).env(), old(io).s(), want, url@), H::as_joined(*url),
    ensures requested(r, *io, *old(io), want, url@, max_size as nat, None),
{
    let ghost a = io.acts();
    let r = io.fetch(url, Ghost(want));
    proof {
        let (ask, no) = (Label::Ask(want, url@), Label::NoFile(want, false, Trouble::Other));
        let p = part_of(want);
        reveal(Io::went);
        went_same(a, p);
        went_on(a, a, (ask, old(io).s()), p);
        if r is Err { went_on(a, a.push((ask, old(io).s())), io.acts().last(), p); }
    }
    match r {
        Ok(stream) => Ok(TransportStream { stream, size: 0, max_size, digest: None }),
        Err(kind) => Err(Error::Transport(kind)),
    }
}

// [port, T5]
pub fn fetch_sha256<H: Host>(io: &mut Io<H>, url: &H::Url, size: u64, sha256: &Vec<u8>, Ghost(want): Ghost<Want>) -> (r: Result<TransportStream<H>>)
    requires old(io).at(None), can_ask(old(io).env(), old(io).s(), want, url@), H::as_joined(*url),
    ensures requested(r, *io, *old(io), want, url@, size as nat, Some(sha256@)),
{
    let mut stream = fetch_max_size(io, url, size, Ghost(want))?;
    stream.digest = Some(DigestAdapter { hash: sha256.clone(), digest: io.host.digest_new() });
    Ok(stream)
}

} // verus!
