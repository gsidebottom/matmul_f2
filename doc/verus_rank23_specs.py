#!/usr/bin/env python3
"""The Verus definitions that a statement uses, and their size (doc/verus_rank23.tex, Section 2.3).

Verus proves that the code meets a statement.  A person must read the definitions that the statement uses, to check
that it says what we mean.  This script lists them: it starts from the named spec functions, and it adds every spec
function whose name occurs in the body of one that is already in the list.  It counts the lines of each definition,
from "spec fn" to its closing brace, without blank lines and comments, as the paper counts lines of code.

A call x.f(..) or T::f(..) is taken to be a method, defined inside an impl block (an indented definition); any other
call f(..) is taken to be a free function (a definition at the start of a line).  The script does not resolve the
type of x: when two impl blocks define methods with the same name, it counts both and prints a note.  The definitions
of the structs are not counted.

usage: python3 doc/verus_rank23_specs.py [--rev REV] [NAME ...]
  NAME   the spec functions to start from; without names, the two statements of the paper (rank_ge_23 and
         ip_proved), each on its own
  REV    read the crate at this git revision, not in the working tree; the paper gives the numbers at 21d4e2f
Run it at the top of the repository.
"""
import os
import re
import subprocess
import sys

SRC = "matmul/r22/tomar_port_2026-12-08/verus_ckern/src"
SPEC_FN = re.compile(r"(\s*)(?:pub(?:\([^)]*\))?\s+)?(?:open\s+|closed\s+)?spec\s+fn\s+(\w+)")
CALL = re.compile(r"(\.|\b(?:Self|[A-Z]\w*)::)?\b([a-z_]\w*)\s*\(")


def git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout


def sources(rev):
    """The text of each .rs file of the crate, from the working tree or from a git revision."""
    if rev is None:
        return {f: open(os.path.join(SRC, f)).read() for f in sorted(os.listdir(SRC)) if f.endswith(".rs")}
    paths = [p for p in git("ls-tree", "--name-only", rev, SRC + "/").split() if p.endswith(".rs")]
    return {os.path.basename(p): git("show", rev + ":" + p) for p in paths}


def definitions(files):
    """Each spec function: (name, method or not) -> [(file, line, the lines from "spec fn" to the closing brace)]."""
    defs = {}
    for f, text in files.items():
        lines = text.split("\n")
        i = 0
        while i < len(lines):
            m = SPEC_FN.match(lines[i])
            if not m:
                i += 1
                continue
            depth, opened, j = 0, False, i
            while True:
                depth += lines[j].count("{") - lines[j].count("}")
                opened = opened or "{" in lines[j]
                if opened and depth <= 0:
                    break
                j += 1
            defs.setdefault((m.group(2), m.group(1) != ""), []).append((f, i + 1, lines[i:j + 1]))
            i = j + 1
    return defs


def closure(defs, roots):
    """The spec functions that the roots use, all the way down, in the order found."""
    found, todo = [], list(roots)
    while todo:
        key = todo.pop(0)
        if key in found:
            continue
        found.append(key)
        for _, _, body in defs[key]:
            code = " ".join(line.split("//")[0] for line in body[1:])
            todo += [k for k in ((m.group(2), m.group(1) is not None) for m in CALL.finditer(code)) if k in defs]
    return found


def code_lines(body):
    return sum(1 for line in body if line.strip() and not line.strip().startswith("//"))


def main():
    args = sys.argv[1:]
    rev = None
    if args[:1] == ["--rev"]:
        rev, args = args[1], args[2:]
    defs = definitions(sources(rev))
    for names in [args] if args else [["rank_ge_23"], ["ip_proved"]]:
        roots = [(n, False) for n in names]
        missing = [n for n, k in roots if (n, k) not in defs]
        if missing:
            sys.exit("no free spec fn named " + ", ".join(missing))
        found = closure(defs, roots)
        total, count = 0, 0
        print("== %s%s" % (" ".join(names), "" if rev is None else " at " + rev))
        for key in found:
            if len(defs[key]) > 1:
                print("note: %d methods named %s, all counted" % (len(defs[key]), key[0]))
            for f, line, body in defs[key]:
                total, count = total + code_lines(body), count + 1
                print("%-16s %-14s line %5d %4d lines" % (key[0] + ("()" if key[1] else ""), f, line, code_lines(body)))
        print("%d definitions in %d lines\n" % (count, total))


if __name__ == "__main__":
    main()
