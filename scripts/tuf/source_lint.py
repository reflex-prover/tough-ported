#!/usr/bin/env python3
"""Verus sees the whole port. It says nothing of code that it is told to skip, so the source has none:

  - each file is one `verus! { .. } // verus!`; before it there are only `use` lines and `mod` lines;
  - the attributes and the macros are the ones listed here. None compiles code only sometimes (`cfg`), and none
    tells Verus to take something on faith.

    source_lint.py [SRC]    SRC: the case's src (the default: this case's)"""
from pathlib import Path
import re
import sys

SRC = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2] / "src"
ATTRIBUTES = {
    "derive(Clone,Copy)", "trigger", "auto", "verifier::spinoff_prover", "verifier::opaque", "verifier::type_invariant",
    "verifier::accept_recursive_types(V)", "verifier::reject_recursive_types(K)",
}
MACROS = {"seq", "set", "decreases_to"}
# The crate's root has no code: attributes of the whole crate, and where the framework is.
ROOT = "tuf_harness.rs"
ROOT_ATTRIBUTES = {"allow(non_snake_case,unused_imports,unused_macros,dead_code)", "verifier::deprecated_postcondition_mut_ref_style(true)"}
FRAMEWORK = re.compile(r'path="\.\./\.\./\.\./\.\./src/protocol/ghost_log_[a-z]+\.rs"')
TOKEN = re.compile(r'''//[^\n]*|/\*|b?"(?:\\.|[^"\\])*"|b?'(?:\\.[^']*|[^\\'])\'|r#*"''', re.S)


def fail(path, text):
    raise SystemExit(f"source_lint: {path.relative_to(SRC)}: {text}")


def bare(path, text):
    """The text without comments, and with nothing in its strings."""
    out, i = [], 0
    for m in TOKEN.finditer(text):
        if m[0] == "/*" or m[0].startswith("r"):
            fail(path, "a block comment or a raw string")
        out.append(text[i:m.start()] + ("" if m[0].startswith("//") else '""'))
        i = m.end()
    return "".join(out) + text[i:]


def attributes(text):
    """What is in the brackets of each `#[..]` and `#![..]`."""
    for m in re.finditer(r"#\s*!?\s*\[", text):
        depth, i = 1, m.end()
        while depth:
            depth += (text[i] == "[") - (text[i] == "]")
            i += 1
        yield re.sub(r"\s+", "", text[m.end():i - 1])


def check(path):
    whole = path.read_text()
    text = bare(path, whole)
    root = path.relative_to(SRC) == Path(ROOT)
    for a in attributes(re.sub(r"//[^\n]*", "", whole)) if root else attributes(text):
        if not (a in ROOT_ATTRIBUTES or FRAMEWORK.fullmatch(a) if root else a in ATTRIBUTES or a.startswith("trigger")):
            fail(path, f"the attribute `{a[:80]}`")
    outside = text
    blocks = [m.end() for m in re.finditer(r"\bverus!\s*\{", text)]
    if blocks:
        if len(blocks) > 1:
            fail(path, "more than one `verus!`")
        depth, i = 1, blocks[0]
        while depth and i < len(text):
            depth += (text[i] == "{") - (text[i] == "}")
            i += 1
        outside = re.sub(r"\bverus!\s*\{$", "", text[:blocks[0]]) + text[i:]
        for name in re.findall(r"\b(\w+)!\s*[(\[{]", text[blocks[0]:i]):
            if name not in MACROS:
                fail(path, f"the macro `{name}!`")
    if root:
        outside = re.sub(r"#!?\[[^\]]*\]", "", outside)
        outside = re.sub(r"\bpub mod \w+\s*\{|\}", "", outside)
    rest = re.sub(r"\b(?:pub\s+)?(?:use\s[^;{}]*(?:\{[^;]*\})?|mod\s+\w+)\s*;", "", outside).strip()
    if rest:
        fail(path, f"`{' '.join(rest.split())[:80]}` is outside of `verus!`")


def main():
    files = sorted(SRC.rglob("*.rs"))
    for path in files:
        check(path)
    print(f"source_lint: {len(files)} files, all code in `verus!`, no attribute or macro that is not listed")


if __name__ == "__main__":
    main()
