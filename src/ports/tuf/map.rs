//! [port, T1] Upstream's `HashMap`, `BTreeMap`, `HashSet` and `BTreeSet` as vectors with verified look-ups: no two
//! entries have the same key. Upstream never depends on the order of a `HashMap`.
use vstd::prelude::*;

verus! {

/// A type whose values are compared by what they stand for.
pub trait Same: View + Sized {
    fn same(&self, other: &Self) -> (r: bool)
        ensures r == (self@ == other@);
}

impl Same for String {
    fn same(&self, other: &Self) -> (r: bool) { *self == *other }
}

pub fn same_bytes(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures r == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant 0 <= i <= a.len(), a.len() == b.len(), forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

impl Same for Vec<u8> {
    fn same(&self, other: &Self) -> (r: bool) { same_bytes(self, other) }
}

impl Same for u64 {
    fn same(&self, other: &Self) -> (r: bool) { *self == *other }
}

pub open spec fn entries_map<K: View, V: View>(e: Seq<(K, V)>) -> Map<K::V, V::V>
    decreases e.len(),
{
    if e.len() == 0 { Map::empty() } else { entries_map(e.drop_last()).insert(e.last().0@, e.last().1@) }
}

pub open spec fn distinct<K: View, V>(e: Seq<(K, V)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < e.len() ==> (#[trigger] e[i]).0@ != (#[trigger] e[j]).0@
}

proof fn entries_map_at<K: View, V: View>(e: Seq<(K, V)>)
    requires distinct(e),
    ensures
        forall|i: int| 0 <= i < e.len() ==> entries_map(e).contains_key((#[trigger] e[i]).0@) && entries_map(e)[e[i].0@] == e[i].1@,
        forall|k: K::V| #[trigger] entries_map(e).contains_key(k) ==> exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0@ == k,
        entries_map(e).dom().len() == e.len(),
    decreases e.len(),
{
    if e.len() > 0 {
        let f = e.drop_last();
        assert(distinct(f)) by { assert forall|i: int, j: int| 0 <= i < j < f.len() implies (#[trigger] f[i]).0@ != (#[trigger] f[j]).0@ by { assert(f[i] == e[i] && f[j] == e[j]); } }
        entries_map_at(f);
        assert forall|i: int| 0 <= i < e.len() implies entries_map(e).contains_key((#[trigger] e[i]).0@) && entries_map(e)[e[i].0@] == e[i].1@ by {
            if i < f.len() { assert(f[i] == e[i]); assert(e[i].0@ != e[e.len() - 1].0@); }
        }
        assert forall|k: K::V| #[trigger] entries_map(e).contains_key(k) implies exists|i: int| 0 <= i < e.len() && (#[trigger] e[i]).0@ == k by {
            if k == e.last().0@ { assert(e[e.len() - 1].0@ == k); } else {
                assert(entries_map(f).contains_key(k));
                let i = choose|i: int| 0 <= i < f.len() && (#[trigger] f[i]).0@ == k;
                assert(e[i].0@ == k);
            }
        }
        assert(!entries_map(f).contains_key(e.last().0@)) by {
            if entries_map(f).contains_key(e.last().0@) {
                let i = choose|i: int| 0 <= i < f.len() && (#[trigger] f[i]).0@ == e.last().0@;
                assert(e[i].0@ == e[e.len() - 1].0@);
            }
        }
        assert(entries_map(e).dom() =~= entries_map(f).dom().insert(e.last().0@));
    } else {
        assert(entries_map(e).dom() =~= Set::<K::V>::empty());
    }
}

#[verifier::reject_recursive_types(K)]
#[verifier::accept_recursive_types(V)]
pub struct VecMap<K: Same, V: View> { pub(super) entries: Vec<(K, V)> }

impl<K: Same, V: View> View for VecMap<K, V> {
    type V = Map<K::V, V::V>;
    closed spec fn view(&self) -> Map<K::V, V::V> { entries_map(self.entries@) }
}

impl<K: Same, V: View> VecMap<K, V> {
    #[verifier::type_invariant]
    spec fn unique(&self) -> bool { distinct(self.entries@) }

    pub closed spec fn at(&self, i: int) -> (K, V) { self.entries@[i] }
    pub closed spec fn size(&self) -> nat { self.entries@.len() }

    pub(super) proof fn view_is(self)
        ensures self@ == entries_map(self.entries@),
    {
    }

    pub fn new() -> (r: Self)
        ensures r@ == Map::<K::V, V::V>::empty(),
    {
        VecMap { entries: Vec::new() }
    }

    pub fn len(&self) -> (r: usize)
        ensures r == self@.dom().len(), r == self.size(),
    {
        proof { use_type_invariant(self); entries_map_at(self.entries@); }
        self.entries.len()
    }

    /// Every key is some entry's.
    pub proof fn covered(tracked &self)
        ensures forall|k: K::V| #[trigger] self@.contains_key(k) ==> exists|i: int| 0 <= i < self.size() && (#[trigger] self.at(i)).0@ == k,
    {
        use_type_invariant(self);
        entries_map_at(self.entries@);
        assert forall|k: K::V| #[trigger] self@.contains_key(k) implies exists|i: int| 0 <= i < self.size() && (#[trigger] self.at(i)).0@ == k by {
            let i = choose|i: int| 0 <= i < self.entries@.len() && (#[trigger] self.entries@[i]).0@ == k;
            assert(self.at(i).0@ == k);
        }
    }

    /// An entry is what its key finds.
    pub proof fn found(tracked &self)
        ensures forall|i: int| 0 <= i < self.size() ==> self@.contains_key((#[trigger] self.at(i)).0@) && self@[self.at(i).0@] == self.at(i).1@,
    {
        use_type_invariant(self);
        entries_map_at(self.entries@);
    }

    pub fn entry(&self, i: usize) -> (r: (&K, &V))
        requires i < self.size(),
        ensures *r.0 == self.at(i as int).0, *r.1 == self.at(i as int).1, self@.contains_key(r.0@), self@[r.0@] == r.1@,
    {
        proof { use_type_invariant(self); entries_map_at(self.entries@); }
        let e = &self.entries[i];
        (&e.0, &e.1)
    }

    fn position(&self, k: &K) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> i < self.entries@.len() && self.entries@[i as int].0@ == k@,
            r is None ==> !self@.contains_key(k@),
    {
        proof { use_type_invariant(self); entries_map_at(self.entries@); }
        let mut i = 0;
        while i < self.entries.len()
            invariant 0 <= i <= self.entries@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] self.entries@[j]).0@ != k@,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].0.same(k) { return Some(i); }
            i += 1;
        }
        None
    }

    pub fn get(&self, k: &K) -> (r: Option<&V>)
        ensures match r { Some(v) => self@.contains_key(k@) && self@[k@] == v@, None => !self@.contains_key(k@) },
    {
        proof { use_type_invariant(self); entries_map_at(self.entries@); }
        match self.position(k) { Some(i) => Some(&self.entries[i].1), None => None }
    }

    pub fn contains_key(&self, k: &K) -> (r: bool)
        ensures r == self@.contains_key(k@),
    {
        proof { use_type_invariant(self); entries_map_at(self.entries@); }
        self.position(k).is_some()
    }

    pub fn insert(&mut self, k: K, v: V)
        ensures self@ == old(self)@.insert(k@, v@),
    {
        proof { use_type_invariant(&*self); }
        let ghost e = self.entries@;
        let found = self.position(&k);
        let mut entries: Vec<(K, V)> = Vec::new();
        core::mem::swap(&mut entries, &mut self.entries);
        match found {
            Some(i) => {
                let ghost v1 = v@;
                entries.set(i, (k, v));
                proof {
                    let e2 = entries@;
                    assert(distinct(e2)) by {
                        assert forall|a: int, b: int| 0 <= a < b < e2.len() implies (#[trigger] e2[a]).0@ != (#[trigger] e2[b]).0@ by { assert(e[a].0@ != e[b].0@); }
                    }
                    entries_map_at(e);
                    entries_map_at(e2);
                    let (m, m2) = (entries_map(e).insert(k@, v1), entries_map(e2));
                    assert forall|x: K::V| #[trigger] m.contains_key(x) == m2.contains_key(x) by {
                        if m.contains_key(x) {
                            if x == k@ { assert(e2[i as int].0@ == x); } else {
                                let j = choose|j: int| 0 <= j < e.len() && (#[trigger] e[j]).0@ == x;
                                assert(e2[j].0@ == x);
                            }
                        }
                        if m2.contains_key(x) {
                            let j = choose|j: int| 0 <= j < e2.len() && (#[trigger] e2[j]).0@ == x;
                            assert(e[j].0@ == x);
                        }
                    }
                    assert forall|x: K::V| #[trigger] m.contains_key(x) implies m[x] == m2[x] by {
                        assert(m2.contains_key(x));
                        let j = choose|j: int| 0 <= j < e2.len() && (#[trigger] e2[j]).0@ == x;
                        if j != i { assert(e[j].0@ == x && e[i as int].0@ != x); }
                    }
                    assert(m =~= m2);
                }
            }
            None => {
                proof { entries_map_at(e); }
                let ghost (k1, v1) = (k@, v@);
                entries.push((k, v));
                proof {
                    let e2 = entries@;
                    assert(e2.drop_last() =~= e);
                    assert forall|a: int, b: int| 0 <= a < b < e2.len() implies (#[trigger] e2[a]).0@ != (#[trigger] e2[b]).0@ by {
                        if b == e.len() { assert(entries_map(e).contains_key(e[a].0@)); } else { assert(e[a].0@ != e[b].0@); }
                    }
                }
            }
        }
        self.entries = entries;
    }

    /// Takes an entry out.
    pub fn remove(&mut self, k: &K) -> (r: Option<V>)
        ensures
            self@ == old(self)@.remove(k@),
            match r { Some(v) => old(self)@.contains_key(k@) && old(self)@[k@] == v@, None => !old(self)@.contains_key(k@) },
    {
        proof { use_type_invariant(&*self); }
        let ghost e = self.entries@;
        let found = self.position(k);
        let mut entries: Vec<(K, V)> = Vec::new();
        core::mem::swap(&mut entries, &mut self.entries);
        let r = match found {
            Some(i) => {
                let x = entries.remove(i);
                proof {
                    let e2 = entries@;
                    assert(e2 =~= e.remove(i as int));
                    assert(distinct(e2)) by {
                        assert forall|a: int, b: int| 0 <= a < b < e2.len() implies (#[trigger] e2[a]).0@ != (#[trigger] e2[b]).0@ by {
                            let (a1, b1) = (if a < i { a } else { a + 1 }, if b < i { b } else { b + 1 });
                            assert(e2[a] == e[a1] && e2[b] == e[b1]);
                        }
                    }
                    entries_map_at(e);
                    entries_map_at(e2);
                    let (m, m2) = (entries_map(e).remove(k@), entries_map(e2));
                    assert forall|x: K::V| #[trigger] m.contains_key(x) == m2.contains_key(x) by {
                        if m.contains_key(x) {
                            let j = choose|j: int| 0 <= j < e.len() && (#[trigger] e[j]).0@ == x;
                            assert(e2[if j < i { j } else { j - 1 }].0@ == x);
                        }
                        if m2.contains_key(x) {
                            let j = choose|j: int| 0 <= j < e2.len() && (#[trigger] e2[j]).0@ == x;
                            let j1 = if j < i { j } else { j + 1 };
                            assert(e2[j] == e[j1] && e[j1].0@ != e[i as int].0@);
                        }
                    }
                    assert forall|x: K::V| #[trigger] m.contains_key(x) implies m[x] == m2[x] by {
                        assert(m2.contains_key(x));
                        let j = choose|j: int| 0 <= j < e2.len() && (#[trigger] e2[j]).0@ == x;
                        assert(e2[j] == e[if j < i { j } else { j + 1 }]);
                    }
                    assert(m =~= m2);
                }
                Some(x.1)
            }
            None => { proof { assert(entries_map(e).remove(k@) =~= entries_map(e)); } None }
        };
        self.entries = entries;
        r
    }
}

pub open spec fn names(v: Seq<String>) -> Seq<Seq<char>> { v.map_values(|m: String| m@) }

/// A set, as the vector of its members.
pub struct VecSet { members: Vec<String> }

impl View for VecSet {
    type V = Set<Seq<char>>;
    closed spec fn view(&self) -> Set<Seq<char>> { names(self.members@).to_set() }
}

impl VecSet {
    pub fn new() -> (r: Self)
        ensures r@ == Set::<Seq<char>>::empty(),
    {
        let r = VecSet { members: Vec::new() };
        proof { assert(names(r.members@).to_set() =~= Set::<Seq<char>>::empty()); }
        r
    }

    pub fn contains(&self, x: &String) -> (r: bool)
        ensures r == self@.contains(x@),
    {
        let ghost ms = names(self.members@);
        let mut i = 0;
        while i < self.members.len()
            invariant 0 <= i <= self.members@.len(), ms == names(self.members@), forall|j: int| 0 <= j < i ==> #[trigger] ms[j] != x@,
            decreases self.members@.len() - i,
        {
            if self.members[i] == *x { proof { assert(ms[i as int] == x@); assert(ms.contains(x@)); } return true; }
            assert(ms[i as int] != x@);
            i += 1;
        }
        proof { if ms.contains(x@) { let j = choose|j: int| 0 <= j < ms.len() && ms[j] == x@; assert(ms[j] != x@); } }
        false
    }

    pub fn insert(&mut self, x: String)
        ensures self@ == old(self)@.insert(x@),
    {
        let ghost a = names(self.members@);
        self.members.push(x);
        proof {
            let b = names(self.members@);
            assert(b =~= a.push(x@));
            assert forall|y: Seq<char>| #[trigger] b.contains(y) == a.to_set().insert(x@).contains(y) by {
                if a.contains(y) { let j = choose|j: int| 0 <= j < a.len() && a[j] == y; assert(b[j] == y); }
                if y == x@ { assert(b[a.len() as int] == y); }
                if b.contains(y) { let j = choose|j: int| 0 <= j < b.len() && b[j] == y; if j < a.len() { assert(a[j] == y); } }
            }
            assert(b.to_set() =~= a.to_set().insert(x@));
        }
    }

    /// Undoes `insert` of a new member.
    pub fn remove(&mut self, x: &String)
        ensures self@ == old(self)@.remove(x@),
    {
        let ghost a = names(self.members@);
        let mut left: Vec<String> = Vec::new();
        let mut i = 0;
        while i < self.members.len()
            invariant
                0 <= i <= self.members@.len(), a == names(self.members@),
                forall|y: Seq<char>| #[trigger] names(left@).contains(y) <==> y != x@ && a.take(i as int).contains(y),
            decreases self.members@.len() - i,
        {
            let ghost l0 = names(left@);
            let ghost y0 = a[i as int];
            assert(a.take(i as int + 1) =~= a.take(i as int).push(y0));
            if self.members[i] != *x {
                left.push(self.members[i].clone());
                assert(names(left@) =~= l0.push(y0));
            }
            proof {
                let l1 = names(left@);
                assert forall|y: Seq<char>| #[trigger] l1.contains(y) <==> y != x@ && a.take(i as int + 1).contains(y) by {
                    pushed(l0, y0, y);
                    pushed(a.take(i as int), y0, y);
                    assert(l0.contains(y) <==> y != x@ && a.take(i as int).contains(y));
                }
            }
            i += 1;
        }
        self.members = left;
        proof {
            assert(a.take(a.len() as int) =~= a);
            assert(names(left@).to_set() =~= a.to_set().remove(x@));
        }
    }
}

proof fn pushed<A>(s: Seq<A>, a: A, y: A)
    ensures s.push(a).contains(y) <==> s.contains(y) || y == a,
{
    if s.contains(y) { let j = choose|j: int| 0 <= j < s.len() && s[j] == y; assert(s.push(a)[j] == y); }
    if y == a { assert(s.push(a)[s.len() as int] == y); }
    if s.push(a).contains(y) { let j = choose|j: int| 0 <= j < s.push(a).len() && s.push(a)[j] == y; if j < s.len() { assert(s[j] == y); } }
}

} // verus!
