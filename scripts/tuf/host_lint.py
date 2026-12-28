#!/usr/bin/env python3
"""The host's contract is written twice, and both say the same functions: `trait Host` in host.rs, which the port is
proved against, and `trait Platform` in contracts.rs, which the claim is about.

Verus checks that what one asks for the other gives, for each function that is in both. A function that is only in `Host`
and has a body of its own would pass: no host has to write it, and nothing in the claim says what it does. So

  - no item of either trait has a body or a value: a host writes every function, and the contract is all that is known of it;
  - both have the same types and the same functions, each with the same signature.

    host_lint.py [SRC]      SRC: the case's src (the default: this case's)"""
from pathlib import Path
import re
import sys

SRC = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2] / "src"
TRAITS = (("Host", SRC / "ports/tuf/host.rs"), ("Platform", SRC / "ports/tuf/contracts.rs"))
# Two names of one type.
SAME = {"Seq<Put>": "Seq<(Place,Option<Bytes>)>"}
OPEN, CLOSE = "([{", ")]}"


def fail(text):
    raise SystemExit(f"host_lint: {text}")


def body(name, path):
    """What is between the braces of `trait <name>`, without comments."""
    text = re.sub(r"//[^\n]*", "", path.read_text())
    if "/*" in text:
        fail(f"{path.name}: a block comment")
    heads = re.findall(rf"\btrait\s+{name}\b[^{{]*{{", text)
    if len(heads) != 1:
        fail(f"{path.name}: {len(heads)} traits {name}")
    start = text.index(heads[0]) + len(heads[0])
    depth, i = 1, start
    while depth:
        depth += (text[i] == "{") - (text[i] == "}")
        i += 1
    return heads[0], text[start:i - 1]


def items(name, text):
    """The items, each up to its `;`. One with a body does not end there: what follows `}` is then no item."""
    depth, start, found = 0, 0, []
    for i, c in enumerate(text):
        depth += (c in OPEN) - (c in CLOSE)
        if c == ";" and depth == 0:
            found.append(text[start:i].strip())
            start = i + 1
    if text[start:].strip():
        fail(f"trait {name}: `{' '.join(text[start:].split())[:80]}` has a body")
    return found


def signature(name, item):
    """(what it is called, its signature without spaces)."""
    if m := re.fullmatch(r"type\s+(\w+)\s*:\s*(.*)", item, re.S):
        bounds, n = m[2], 1
        while n:
            bounds, n = re.subn(r"<[^<>]*>", "", bounds)
        if "=" in bounds:
            fail(f"trait {name}: `type {m[1]}` has a value")
        return "type " + m[1], re.sub(r"\s+", "", m[2])
    m = re.match(r"(spec fn|fn)\s+(\w+)\s*(?=\()", item)
    if not m:
        fail(f"trait {name}: `{' '.join(item.split())[:80]}` is neither a type nor a function with a contract")
    # The contract begins at `requires` or `ensures`, outside of all brackets. A body, a second item or `=` before it is refused.
    rest = re.split(r"\b(?:requires|ensures)\b", item[m.end():], maxsplit=1)
    head, contract = rest[0], rest[1] if len(rest) > 1 else ""
    if re.search(r"[{}]|=(?!=)", head) or re.search(r"\b(?:spec|proof|exec)?\s*fn\s+\w+\s*[(<]", contract):
        fail(f"trait {name}: `{m[2]}` has a body")
    head = re.sub(r"\s+", "", head)
    for a, b in SAME.items():
        head = head.replace(a, b)
    return f"{m[1]} {m[2]}", head


def main():
    found = {}
    for name, path in TRAITS:
        head, text = body(name, path)
        if "".join(head.split()) != f"trait{name}:Sized{{":
            fail(f"`{head}`: a trait of its own")
        signed = [signature(name, x) for x in items(name, text)]
        found[name] = dict(signed)
        if len(found[name]) != len(signed):
            fail(f"trait {name}: one name twice")
    host, platform = found["Host"], found["Platform"]
    for x in sorted(host.keys() | platform.keys()):
        if host.get(x) != platform.get(x):
            fail(f"`{x}`: Host has {host.get(x)}, Platform has {platform.get(x)}")
    kinds = [x.split()[0] for x in host]
    print(f"host_lint: {kinds.count('type')} types, {kinds.count('spec')} spec functions and {kinds.count('fn')} functions, none with a body, the same in both traits")


if __name__ == "__main__":
    main()
