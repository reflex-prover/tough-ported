//! Port of tough/src/target_name.rs.
use vstd::prelude::*;
use crate::protocol::Tuf::{TName, resolve};
use super::error::{Error, Result};
use super::given::of_name;
use super::host::Host;
use super::schema::TargetName;
use super::text::{concat, drop_slash, first_is_slash, same_str};

verus! {

impl TargetName {
    /// Construct a new `TargetName`. Unsafe names will return an error.
    // [port, T2]
    pub fn new<H: Host>(host: &H, raw: String) -> (r: Result<Self>)
        ensures match r {
            Ok(n) => resolve(host.env(), raw@) matches Some(p) && n@ == (TName { raw: raw@, resolved: p }),
            Err(err) => resolve(host.env(), raw@) is None && of_name(host.env(), raw@, err),
        },
    {
        let resolved = clean_name(host, raw.as_str())?;
        if raw == resolved { Ok(Self { raw, resolved: None }) } else { Ok(Self { raw, resolved: Some(resolved) }) }
    }
}

// [port, T2] [port, T4]
fn clean_name<H: Host>(host: &H, name: &str) -> (r: Result<String>)
    ensures match r { Ok(p) => resolve(host.env(), name@) == Some(p@), Err(err) => resolve(host.env(), name@) is None && of_name(host.env(), name@, err) },
{
    proof { reveal_strlit(".."); reveal_strlit("/"); }
    // This causes something to panic, so we check for it early.
    if same_str(name, "..") { return Err(Error::UnsafeTargetNameDotDot); }

    // Seems like bad things could happen if the target filename is the empty string.
    if name.unicode_len() == 0 { return Err(Error::UnsafeTargetNameEmpty); }

    // If our name starts with absolute, then we need to remember this so we can restore it later.
    let absolute = first_is_slash(name);

    let proposed = host.normalize(name);
    if proposed.as_str().unicode_len() == 0 { return Err(Error::TargetNameComponentsEmpty); }
    // If the first component isn't the main separator then there is a bug or behavior change in `normalize`. [port, T3]
    // upstream checks this for relative names only; the path is rooted by construction.
    if !first_is_slash(proposed.as_str()) { return Err(Error::TargetNameRootMissing); }
    // `normalize` gives a path that starts with `/`, so we remove it if the original name did not start with `/`
    let final_name = if absolute { proposed } else { drop_slash(proposed.as_str()) };

    // Check again to make sure we didn't end up with an empty string.
    if final_name.as_str().unicode_len() == 0 { return Err(Error::UnsafeTargetNameEmpty); }
    if same_str(final_name.as_str(), "/") { return Err(Error::UnsafeTargetNameSlash); }
    Ok(final_name)
}

} // verus!
