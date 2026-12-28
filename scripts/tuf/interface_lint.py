#!/usr/bin/env python3
"""Everything that a program can call has a contract that the claim's file states.

Verus proves of each function what its own `ensures` says, and accepts a public function that says nothing. So every
executable function that is public, every trait, and every implementation of a trait is listed in
src/ports/tuf/surface/interface.txt, one to a line, and the source has these and no others:

    <file> | <item> | <how>

`how` is, for a function, one of
  a name   the function of contracts.rs that states what this one gives; its body calls it
  contract a function of contracts.rs itself: its `ensures` are what a reader is asked to read
  inner    the port's own. A program has no use for it: not allowed for the types that a program holds (HELD)
and for a trait or an implementation `trait` or `impl`.

    interface_lint.py [SRC]      SRC: the case's src (the default: this case's)
    interface_lint.py --list     print what the source has"""
from pathlib import Path
import re
import sys

import source_lint

LIST = "--list" in sys.argv[1:]
ARGS = [a for a in sys.argv[1:] if a != "--list"]
SRC = Path(ARGS[0]) if ARGS else Path(__file__).resolve().parents[2] / "src"
PORT = "ports/tuf/"
TABLE = PORT + "surface/interface.txt"
CONTRACTS = PORT + "contracts.rs"
# What a program gets from the client, or gives it. (The fields of the documents are pinned in published.rs, and `Session` is claimed whole.)
HELD = {"RepositoryLoader", "Repository", "TargetStream", "TargetName", "Targets", "Root", "Delegations", "PathHashPrefix", "ExpirationEnforcement", "VecMap"}
# host_lint.py compares the functions of these two traits one by one.
COMPARED = {"Host", "Platform"}
GHOST = {"spec", "proof", "axiom"}
BLOCK = re.compile(r"(?:(?<=[;{}\]])|^)\s*((?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(impl|trait)\b[^{};]*)\{")
FN = re.compile(r"(?:(?<=[;{}\]])|^)\s*(pub(?:\([^)]*\))?\s+)?((?:(?:\w+(?:\([^)]*\))?|\"\")\s+)*)fn\s+(\w+)")
VALUE = re.compile(r"\bpub(?:\([^)]*\))?\s+(?:exec\s+)?(?:const|static)\s+(?:mut\s+)?(\w+)\s*:")


def fail(text):
    raise SystemExit(f"interface_lint: {text}")


def closed(text, start):
    """Where the block that opens before `start` ends."""
    depth, i = 1, start
    while depth:
        depth += (text[i] == "{") - (text[i] == "}")
        i += 1
    return i


def bare_type(text):
    n = 1
    while n:
        text, n = re.subn(r"<[^<>]*>", "", text)
    return text.strip().split("::")[-1].split()[0]


def found_in(path):
    """(item, whether it is a function) of a file."""
    name = path.relative_to(SRC).as_posix()
    text = source_lint.bare(path, path.read_text())
    text = re.sub(r"#\s*!?\s*\[(?:[^\[\]]|\[[^\]]*\])*\]", ";", text).replace("->", "  ")
    blocks = []
    for m in BLOCK.finditer(text):
        head = " ".join(m[1].split())
        kind = m[2]
        if kind == "trait":
            owner, trait = re.search(r"\btrait\s+(\w+)", head)[1], True
            yield f"trait {owner}", False
        else:
            rest = head[head.index("impl") + 4:].strip()
            if rest.startswith("<"):
                depth = 0
                for i, c in enumerate(rest):
                    depth += (c == "<") - (c == ">")
                    if not depth:
                        break
                rest = rest[i + 1:]
            whole = re.split(r"\bwhere\b", rest)[0]
            parts = re.split(r"\bfor\b", whole)
            owner, trait = bare_type(parts[-1]), len(parts) > 1
            if trait:
                yield f"impl {' '.join(whole.split())}", False
        blocks.append((m.end(), closed(text, m.end()), owner, kind, trait))
    for m in FN.finditer(text):
        around = [b for b in blocks if b[0] <= m.start(3) < b[1]]
        words = set(re.findall(r"\w+", m[2]))
        if words & GHOST:
            continue
        owner, kind, trait = around[-1][2:] if around else ("", "", False)
        if kind == "impl" and trait or owner in COMPARED and kind == "trait":
            continue  # named by its trait
        if kind == "trait" or m[1]:
            if m[1] and "(" in m[1]:
                fail(f"{name}: `{m[3]}` is public in part of the crate only")
            yield (f"{owner}::" if owner else "") + m[3], True
    for m in VALUE.finditer(text):
        yield f"value {m[1]}", True
    if re.search(r"\bpub(?:\([^)]*\))?\s+use\b", text):
        fail(f"{name}: a `pub use`")


def table():
    rows = {}
    for n, line in enumerate((SRC / TABLE).read_text().splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        cells = [c.strip() for c in line.split("|")]
        if len(cells) != 3 or tuple(cells[:2]) in rows:
            fail(f"interface.txt:{n}: `{line}`")
        rows[tuple(cells[:2])] = cells[2]
    return rows


def contracts():
    """The body of each public function of contracts.rs."""
    path = SRC / CONTRACTS
    text = re.sub(r"//[^\n]*", "", path.read_text())
    bodies = {}
    for m in re.finditer(r"^pub fn (\w+)", text, re.M):
        whole = text[m.start():text.index("\n}\n", m.start())]
        bodies[m[1]] = whole[whole.index("\n{\n"):] if "\n{\n" in whole else ""
    return bodies


def main():
    has = {}
    for path in sorted(SRC.rglob("*.rs")):
        file = path.relative_to(SRC).as_posix()
        for item, is_fn in found_in(path):
            if (file, item) in has:
                fail(f"{file}: `{item}` twice")
            has[file, item] = is_fn
    if LIST:
        for (file, item), is_fn in has.items():
            print(f"{file} | {item} | {'?' if is_fn else item.split()[0]}")
        return
    rows, bodies = table(), contracts()
    for key in has.keys() - rows.keys():
        fail(f"{key[0]}: `{key[1]}` " + ("can be called and is not in interface.txt: nothing in the claim says what it does" if has[key] else "is not in interface.txt"))
    for key in rows.keys() - has.keys():
        fail(f"interface.txt: {key[0]} has no `{key[1]}`")
    stated = 0
    for (file, item), how in rows.items():
        if not has[file, item]:
            if how != item.split()[0]:
                fail(f"interface.txt: `{item}` is {how}")
            continue
        owner, _, name = item.rpartition("::")
        if (how == "contract") != (file == CONTRACTS and not owner):
            fail(f"interface.txt: `{item}` of {file} is {how}")
        if how == "inner" and owner in HELD:
            fail(f"{file}: a program can call `{item}`, and contracts.rs does not state what it does")
        if how in ("contract", "inner"):
            continue
        call = rf"\.{name}\(|\b{owner}::{name}\(" if owner else rf"\b{name}\("
        if not re.search(call, bodies.get(how, "")):
            fail(f"interface.txt: `{how}` of contracts.rs does not call `{item}`")
        stated += 1
    kinds = [h for k, h in rows.items() if has[k]]
    print(f"interface_lint: {len(kinds)} functions can be called: contracts.rs has {kinds.count('contract')} and states {stated}, {kinds.count('inner')} are the port's own; "
          f"{len(rows) - len(kinds)} traits and implementations")


if __name__ == "__main__":
    main()
