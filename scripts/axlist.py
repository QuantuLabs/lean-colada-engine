"""Prints a Lean file that imports the given modules and runs `#print axioms` on every theorem
they declare. usage: axlist.py <module|plain> <Module.Name>...
A `module` file can only import `module` files, so the two kinds are listed apart."""
import re, sys

kind, mods = sys.argv[1], sys.argv[2:]
out = (["module"] if kind == "module" else []) + [f"import {m}" for m in mods]
for m in mods:
    ns = []
    for line in open(m.replace(".", "/") + ".lean"):
        x = re.match(r'^namespace\s+(\S+)', line)
        if x:
            ns.append(x.group(1)); continue
        x = re.match(r'^end\s+(\S+)', line)
        if x and ns and ns[-1] == x.group(1):
            ns.pop(); continue
        x = re.match(r'^(?:@\[[^\]]*\]\s*)?theorem\s+(\S+)', line)
        if x:
            out.append("#print axioms " + ".".join(ns + [x.group(1)]))
print("\n".join(out))
