#!/usr/bin/env python3
"""Fail if a Lean source file outside .lake uses a construct that could bypass the kernel.
Comments and string literals are removed first, so that words such as "partial map" in prose pass."""
import pathlib, re, sys

FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|ofReduceBool|"
                       r"skipKernelTC|opaque|partial)\b|set_option\s+debug")

def code(text):
    """`text` with comments (block comments nest) and string literals blanked; line numbers are kept"""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-": depth += 1; i += 2
        elif depth and two == "-/": depth -= 1; i += 2
        elif depth: out.append("\n" if text[i] == "\n" else " "); i += 1
        elif two == "--":
            j = text.find("\n", i); i = len(text) if j < 0 else j
        elif (m := re.match(r"'(\\.|[^\\'\n])'", text[i:])) and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'")):
            out.append(" "); i += m.end()
        elif (m := re.match(r'"(\\.|[^"\\])*"', text[i:])):
            out.append('""' + "\n" * m.group(0).count("\n")); i += m.end()
        else: out.append(text[i]); i += 1
    return "".join(out)

root = pathlib.Path(__file__).resolve().parents[1] / "lean"
files = [f for f in sorted(root.rglob("*.lean")) if ".lake" not in f.parts]
bad = [(f, n, line.strip()) for f in files
       for n, line in enumerate(code(f.read_text()).split("\n"), 1) if FORBIDDEN.search(line)]
for f, n, line in bad: print(f"{f.relative_to(root.parent)}:{n}: {line}")
print(f"{len(files)} Lean files, {len(bad)} forbidden constructs")
sys.exit(1 if bad or not files else 0)
