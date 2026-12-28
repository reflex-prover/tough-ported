//! [port, T7] The string operations that this port needs and that vstd has no specification for.
use vstd::prelude::*;
use vstd::string::*;
use crate::protocol::Tuf::{self as spec, decimal, digit, name_start, Env, Hash};

verus! {

/// `a == b` on string slices.
pub fn same_str(a: &str, b: &str) -> (r: bool)
    ensures r == (a@ == b@),
{
    let n = a.unicode_len();
    if n != b.unicode_len() { return false; }
    let mut i = 0;
    while i < n
        invariant n == a@.len(), n == b@.len(), 0 <= i <= n, forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases n - i,
    {
        if a.get_char(i) != b.get_char(i) { return false; }
        i += 1;
    }
    proof { assert(a@ =~= b@); }
    true
}

/// `a.starts_with(b)`.
pub fn starts_with(a: &str, b: &str) -> (r: bool)
    ensures r == b@.is_prefix_of(a@),
{
    let n = b.unicode_len();
    if a.unicode_len() < n { return false; }
    let mut i = 0;
    while i < n
        invariant n == b@.len(), n <= a@.len(), 0 <= i <= n, forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases n - i,
    {
        if a.get_char(i) != b.get_char(i) { proof { assert(a@.subrange(0, n as int)[i as int] == a@[i as int]); } return false; }
        i += 1;
    }
    proof { assert(b@ =~= a@.subrange(0, n as int)); }
    true
}

/// `a.starts_with('/')`
pub fn first_is_slash(a: &str) -> (r: bool)
    requires a@.len() > 0,
    ensures r == (a@[0] == '/'),
{
    a.get_char(0) == '/'
}

/// All but the first character.
pub fn drop_slash(a: &str) -> (r: String)
    requires a@.len() > 0,
    ensures r@ == a@.drop_first(),
{
    let n = a.unicode_len();
    let mut s = String::new();
    let mut i = 1;
    while i < n
        invariant n == a@.len(), 1 <= i <= n, s@ == a@.subrange(1, i as int),
        decreases n - i,
    {
        s.push(a.get_char(i));
        proof { assert(a@.subrange(1, i as int + 1) =~= a@.subrange(1, i as int).push(a@[i as int])); }
        i += 1;
    }
    proof { assert(a@.subrange(1, n as int) =~= a@.drop_first()); }
    s
}

/// `format!("{a}{b}")`.
pub fn concat(a: &str, b: &str) -> (r: String)
    ensures r@ == a@ + b@,
{
    let mut s = String::new();
    s.push_str(a);
    s.push_str(b);
    proof { assert(s@ =~= a@ + b@); }
    s
}

/// `format!("{version}.{file}")`, or `file` if snapshots are not consistent.
pub fn file_name(consistent: bool, version: u64, file: &str) -> (r: String)
    ensures r@ == if consistent { decimal(version as nat) + "."@ + file@ } else { file@ },
{
    proof { reveal_strlit(""); assert(""@ + file@ =~= file@); }
    if consistent { concat(concat(to_decimal(version).as_str(), ".").as_str(), file) } else { concat("", file) }
}

/// Nothing after the start of the file name is a `/`, and what stands before it is one.
proof fn name_starts(path: Seq<char>, k: int)
    requires 0 <= k <= path.len(), k == 0 || path[k - 1] == '/', forall|j: int| k <= j < path.len() ==> path[j] != '/',
    ensures name_start(path) == k,
    decreases path.len(),
{
    if k < path.len() { name_starts(path.drop_last(), k); }
}

/// `path` with the digest, whose digits are `hex`, before its last part.
pub fn insert_digest(hex: &str, path: &str, Ghost(e): Ghost<Env>, Ghost(h): Ghost<Hash>) -> (r: String)
    requires hex@ == (e.hex)(h),
    ensures r@ == spec::with_digest(e, h, path@),
{
    let n = path.unicode_len();
    let mut k = n;
    while k > 0 && path.get_char(k - 1) != '/'
        invariant n == path@.len(), 0 <= k <= n, forall|j: int| k <= j < n ==> path@[j] != '/',
        decreases k,
    {
        k -= 1;
    }
    proof { name_starts(path@, k as int); }
    let dir = path.substring_char(0, k);
    let file = path.substring_char(k, n);
    proof { assert(path@.subrange(0, k as int) =~= path@.take(k as int)); assert(path@.subrange(k as int, n as int) =~= path@.skip(k as int)); }
    concat(concat(concat(dir, hex).as_str(), ".").as_str(), file)
}

pub fn digit_char(d: u64) -> (r: char)
    requires d < 10,
    ensures r == digit(d as nat),
{
    if d == 0 { '0' } else if d == 1 { '1' } else if d == 2 { '2' } else if d == 3 { '3' } else if d == 4 { '4' }
    else if d == 5 { '5' } else if d == 6 { '6' } else if d == 7 { '7' } else if d == 8 { '8' } else { '9' }
}

/// `n.to_string()`.
pub fn to_decimal(n: u64) -> (r: String)
    ensures r@ == decimal(n as nat),
    decreases n,
{
    if n < 10 {
        let mut s = String::new();
        s.push(digit_char(n));
        proof { assert(s@ =~= seq![digit(n as nat)]); }
        s
    } else {
        let mut s = to_decimal(n / 10);
        s.push(digit_char(n % 10));
        s
    }
}

/// A decimal number has no `.` in it, is not empty, and does not begin with a letter.
pub proof fn decimal_plain(n: nat)
    ensures decimal(n).len() > 0, !decimal(n).contains('.'), decimal(n)[0] < 'a',
    decreases n,
{
    if n >= 10 {
        decimal_plain(n / 10);
        assert(decimal(n)[0] == decimal(n / 10)[0]);
        let (a, d) = (decimal(n / 10), digit(n % 10));
        if a.push(d).contains('.') {
            let j = choose|j: int| 0 <= j < a.push(d).len() && a.push(d)[j] == '.';
            if j < a.len() { assert(a[j] == '.'); assert(a.contains('.')); }
        }
    } else if decimal(n).contains('.') {
        let j = choose|j: int| 0 <= j < decimal(n).len() && decimal(n)[j] == '.';
    }
}

/// What stands before the first `.` and after it is fixed by the whole.
pub proof fn split_at_dot(a: Seq<char>, b: Seq<char>, x: Seq<char>, y: Seq<char>)
    requires a + "."@ + x == b + "."@ + y, !a.contains('.'), !b.contains('.'),
    ensures a == b, x == y,
{
    reveal_strlit(".");
    let (l, r) = (a + "."@ + x, b + "."@ + y);
    assert(l[a.len() as int] == '.');
    assert(r[b.len() as int] == '.');
    if a.len() < b.len() { assert(r[a.len() as int] == b[a.len() as int]); assert(b.contains('.')); }
    if b.len() < a.len() { assert(l[b.len() as int] == a[b.len() as int]); assert(a.contains('.')); }
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by { assert(l[i] == a[i] && r[i] == b[i]); }
    assert(a =~= b);
    assert(l.len() == a.len() + 1 + x.len() && r.len() == b.len() + 1 + y.len());
    assert forall|i: int| 0 <= i < x.len() implies x[i] == y[i] by { assert(l[a.len() + 1 + i] == x[i] && r[b.len() + 1 + i] == y[i]); }
    assert(x =~= y);
}

} // verus!
