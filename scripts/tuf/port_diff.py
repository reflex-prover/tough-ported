#!/usr/bin/env python3
"""Compare the port with the pinned upstream, function by function, and check that every difference is accounted for.

  scripts/tuf/port_diff.py <upstream src> [--show [name]]

Both sides are read as tokens, without comments, attributes and tests. On the port's side what Verus erases is
removed first: contracts, proof blocks, ghost lets and arguments, specification functions, and the calls that record
an action in the journal. What is left must be upstream's function token for token. If it is not:

- the port's function carries a `[port, T<n>]` or `[fix F<n>]` tag for each kind of change, and
- docs/ghost-log/tuf/port-audit.md has a row for the function that names the same tags.

An upstream function with no counterpart needs a `not ported` row, and a port function with no counterpart a row with
its tags. A row for a function that does not differ is an error too.
"""
import difflib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CASE = os.path.join(HERE, "..", "..")
PORT = os.path.join(CASE, "src/ports/tuf")
AUDIT = os.path.join(CASE, "docs/ghost-log/tuf/port-audit.md")
# Upstream's files and the port's, by the name the rows use.
FILES = {
    "lib.rs": (["lib.rs", "cache.rs"], ["load.rs", "repository.rs", "delegations.rs", "cache.rs"]),
    "datastore.rs": (["datastore.rs"], ["datastore.rs"]),
    "io.rs": (["io.rs", "fetch.rs", "transport.rs"], ["io.rs"]),
    "schema.rs": (["schema/mod.rs", "schema/iter.rs", "schema/verify.rs", "schema/de.rs", "target_name.rs"],
                  ["schema/mod.rs", "schema/verify.rs", "schema/de.rs", "target_name.rs"]),
    # stand-ins for libraries: every function is the port's own
    "error.rs": ([], ["error.rs"]),
    "map.rs": ([], ["map.rs"]),
    "text.rs": ([], ["text.rs"]),
}
# Upstream's files with no part in the port, by the row that says why.
NOT_PORTED = ["editor/", "http.rs", "key_source.rs", "schema/decoded.rs", "schema/error.rs", "schema/key.rs", "schema/ser.rs",
              "schema/spki.rs", "sign.rs", "urlpath.rs"]
# not port code: the host contract, the journal, and what the claim is stated with (port-audit.md, "The drivers")
DRIVERS = ["host.rs", "coupling.rs", "given.rs", "client.rs", "exec_bridge.rs", "published.rs", "contracts.rs"]
OWNERS = {("datastore.rs", "Datastore"): "Io", ("io.rs", "DigestAdapter"): "TransportStream", ("transport.rs", "S"): "TransportStream",
          ("schema/mod.rs", "Timestamp"): "TimestampRole"}
TOKEN = re.compile(r"""b?"(?:\\.|[^"\\])*"|b?'(?:\\.[^']*|[^'\\])'|'\w+|\d[\w.]*(?<!\.)|\w+|=>|->|::|==|!=|<=|>=|&&|\|\||\.\.=?|[-+*/%]=|\S""", re.S)
TAG = re.compile(r"\[port, (T\d+)\]|\[fix (F\d+)")


# Upstream's text is read with these applied, everywhere (port-audit.md, "Read as the same").
READINGS = [
    (r"\.await\b", ""),
    (r"\basync fn\b", "fn"),
    (r"\bjiff::Timestamp\b|\bJiffTimestamp\b", "Timestamp"),
]


def strip_comments(text):
    out = []
    for line in text.split("\n"):
        quoted = False
        for i, c in enumerate(line):
            if c == '"' and line[i - 1:i] != "\\" and line[i - 1:i + 2] != "'\"'":
                quoted = not quoted
            if not quoted and line.startswith("//", i):
                line = line[:i]
                break
        out.append(line)
    return "\n".join(out)


def close(tokens, i):
    """The index after the bracket that closes the one at i."""
    depth = 0
    while True:
        depth += (tokens[i] in "([{") - (tokens[i] in ")]}")
        i += 1
        if depth == 0:
            return i


def erase_contracts(text):
    """Drop requires / ensures / invariant / decreases up to the line that opens the body (`{` alone, by the port's
    layout)."""
    out, skipping = [], False
    for line in text.split("\n"):
        if re.match(r"\s*(requires|ensures|invariant|invariant_except_break|decreases)\b", line):
            skipping = True
        if skipping and re.match(r"\s*\{\s*$", line):
            skipping = False
        if not skipping:
            out.append(line)
    return "\n".join(out)


def erase_proofs(text):
    while m := re.search(r"\bproof \{", text):
        i, depth = m.end(), 1
        while depth:
            depth += (text[i] == "{") - (text[i] == "}")
            i += 1
        text = text[:m.start()] + text[i:]
    return text


def erase_ghost(t):
    out, i = [], 0
    while i < len(t):
        if t[i] == "let" and t[i + 1] == "ghost":
            while t[i] != ";":
                i = close(t, i) if t[i] in "([{" else i + 1
            i += 1
        elif t[i] == "Ghost" and t[i + 1] == "(":
            i = close(t, i + 1)
            if i < len(t) and t[i] == ":":  # a parameter: its type goes too
                depth = 0
                while not (depth == 0 and t[i] in ",)"):
                    depth += (t[i] in "<(") - (t[i] in ">)")
                    i += 1
            if out[-1] == ",":
                out.pop()
        elif t[i] == "->" and t[i + 1] == "(" and t[i + 3] == ":":
            end = close(t, i + 1)
            out += ["->"] + t[i + 4:end - 1]
            i = end
        else:
            out.append(t[i])
            i += 1
    return out


def normal(t):
    """Layout only: trailing commas, and the visibility of items."""
    out = []
    for i, x in enumerate(t):
        if x == "," and i + 1 < len(t) and t[i + 1] in ")]}":
            continue
        out.append(x)
    return out


def functions(root, path, port):
    """{(impl type, name): (tokens, tags)} of a file."""
    text = open(os.path.join(root, path)).read()
    if not port:
        text = re.split(r"\n#\[cfg\(test\)\]\nmod \w+ \{", text)[0]
    text = re.sub(r"#\[(?:tokio::)?test\]\n(?:async )?fn .*?\n\}\n", "", text, flags=re.S) if not port else text
    lines, found = text.split("\n"), {}
    owner, depth_of_owner = "", 0
    i = 0
    while i < len(lines):
        line = lines[i]
        if port and re.match(r"pub trait \w+ \{", line):
            # a contract with the host: declarations only
            while lines[i] != "}":
                if re.match(r"    \{", lines[i]):
                    sys.exit(f"{path}: a method of a host trait has a body")
                i += 1
            continue
        m = re.match(r"(\s*)(?:unsafe )?(?:impl|trait|pub trait|pub\(crate\) trait)(?:<[^{]*?>)?\s+(.*?)\s*(?:where.*)?\{?\s*$", line)
        if m and re.match(r"\s*(impl|trait|pub)", line) and " fn " not in line:
            owner = re.sub(r"^.* for ", "", m[2])
            owner = re.sub(r"&?'\w+ ?|<.*>|:.*", "", owner).strip()
            owner = OWNERS.get((path, owner), owner)
        if re.match(r"\}", line):
            owner = ""
        m = re.match(r"(\s*)(?:pub(?:\(\w+\))? )?(?:async )?((?:open |closed |uninterp |broadcast )*(?:spec|proof) )?fn (\w+)", line)
        if m:
            # up to the `}` at the function's own indentation, or a one-line body
            j = i
            while not (re.match(re.escape(m[1]) + r"\}", lines[j]) or (j == i and re.search(r"[;}]\s*$", line)) or re.match(re.escape(m[1]) + r"(\) .*|.*);\s*$", lines[j]) and "{" not in "".join(lines[i:j + 1])):
                j += 1
            head = i
            while head > 0 and re.match(r"\s*(//|#\[)", lines[head - 1]):
                head -= 1
            body = "\n".join(lines[i:j + 1])
            if not m[2]:
                tags = {a or b for a, b in TAG.findall("\n".join(lines[head:j + 1]))}
                code = strip_comments(body)
                if port:
                    code = re.sub(r"\bhide\(\w+\);", "", erase_contracts(erase_proofs(code)))
                else:
                    for a, b in READINGS:
                        code = re.sub(a, b, code, flags=re.S)
                name = f"{path}: {m[3]}"
                tokens = TOKEN.findall(re.sub(r"#\[[^\n]*\]", "", code))
                if port:
                    try:
                        tokens = erase_ghost(tokens)
                    except IndexError:
                        sys.exit(f"{name}: unbalanced\n{code}")
                if tokens[0] == "pub":
                    tokens = tokens[close(tokens, 1) if tokens[1] == "(" else 1:]
                found[(owner, m[3])] = (normal(tokens), tags)
            i = j
        i += 1
    return found


def audited():
    """{function: tags, or None when it is not ported} from the tables of port-audit.md."""
    rows = {}
    for line in open(AUDIT):
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or not cells[0].startswith("`"):
            continue
        for name in re.findall(r"`([^`]+)`", cells[0]):
            rows[name] = None if cells[1] == "not ported" else set(re.findall(r"[TF]\d+", cells[1]))
    return rows


def main():
    up_dir = sys.argv[1]
    show = "--show" in sys.argv
    only = sys.argv[-1] if show and sys.argv[-1] != "--show" else None
    rows, used, errors = audited(), set(), []
    verbatim = changed = missing = own = 0
    listed = {x for _, ours in FILES.values() for x in ours} | set(DRIVERS)
    for d, _, names in os.walk(PORT):
        for x in names:
            x = os.path.relpath(os.path.join(d, x), PORT)
            if x.endswith(".rs") and x not in listed and any(v for v in functions(PORT, x, True)):
                errors.append(f"{x}: a file of the port that is not compared")
    for f, (theirs, ours) in FILES.items():
        up, port = {}, {}
        for x in theirs:
            up.update(functions(up_dir, x, False))
        for x in ours:
            port.update(functions(PORT, x, True))
        if not theirs:
            own += len(port)
            used.add(f)
            head = open(os.path.join(PORT, f)).read()
            tags = {a or b for a, b in TAG.findall(head)}
            if not tags or rows.get(f) != tags:
                errors.append(f"{f}: tags {sorted(tags)}, audited as {sorted(rows.get(f) or [])}")
            continue
        for key in sorted(set(up) | set(port)):
            name = f"{f}: {key[0]}::{key[1]}" if key[0] else f"{f}: {key[1]}"
            a, (b, tags) = up.get(key, (None, None))[0], port.get(key, (None, set()))
            if a == b:
                verbatim += 1
                if name in rows:
                    errors.append(f"{name}: has a row and does not differ")
                continue
            used.add(name)
            if show and (only is None or only in name):
                print(f"--- {name}  tags {sorted(tags)}")
                if a and b:
                    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=a, b=b, autojunk=False).get_opcodes():
                        if tag != "equal":
                            print(f"    - {' '.join(a[i1:i2])}\n    + {' '.join(b[j1:j2])}")
                else:
                    print("    upstream only" if a else "    port only")
            if b is None:
                missing += 1
                if name not in rows or rows[name] is not None:
                    errors.append(f"{name}: not in the port, and no `not ported` row")
                continue
            changed += a is not None
            own += a is None
            if not tags:
                errors.append(f"{name}: differs and carries no tag")
            elif rows.get(name) != tags:
                errors.append(f"{name}: tags {sorted(tags)}, audited as {sorted(rows[name]) if rows.get(name) else rows.get(name, 'no row')}")
    known = {x for theirs, _ in FILES.values() for x in theirs} | {"error.rs"}
    for d, _, names in os.walk(up_dir):
        for x in names:
            x = os.path.relpath(os.path.join(d, x), up_dir)
            row = next((r for r in NOT_PORTED if x == r or r.endswith("/") and x.startswith(r)), None)
            if x.endswith(".rs") and x not in known and row is None:
                errors.append(f"{x}: a file of upstream that no row speaks of")
            if row:
                used.add(row)
                if row not in rows or rows[row] is not None:
                    errors.append(f"{row}: no `not ported` row")
    for name in sorted(set(rows) - used):
        errors.append(f"{name}: a row for no difference")
    print(f"{verbatim} functions as upstream, {changed} changed, {own} only in the port, {missing} not ported")
    if not show:
        print("\n".join(errors))
    if errors and not show:
        sys.exit(1)
    if verbatim + changed == 0:
        sys.exit("nothing compared")


main()
