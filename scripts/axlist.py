"""The axiom listing of the public theorems.
usage: axlist.py <module|plain> <Module.Name>...
  Prints a Lean file that imports the given modules and runs `#print axioms` on every theorem
  they declare. A `module` file can only import `module` files, so the two kinds are listed apart.
usage: axlist.py names <Module.Name>...
  Prints `<module> <theorem>` for every theorem the listing reaches (the form of
  scripts/expected/theorems.txt).
usage: axlist.py report <log> <expected> <selection> <listing.lean>...
  Parses Lean's messages for the listings (one message per line): each `'<name>' depends on axioms:
  [...]` list is split into names, and any name other than propext, Classical.choice and
  Quot.sound is refused; a theorem of <expected> (restricted to the modules of <selection>, one
  per line) with no report, a report of a theorem not in <expected>, a directive with no report and
  an error are refused, and so are listings whose imports are not exactly the selection, an empty
  selection and a selection whose listings hold no directive. The last line is the summary."""
import re, sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^(?:\S+:\d+:\d+: \w+: )?'(.+)' (?:depends on axioms: \[(.*)\]"
                    r"|(does not depend on any axioms))\s*$")


def code_lines(path):
    """The lines of a Lean file with its comments and docstrings blanked (newlines kept)."""
    t = open(path, encoding="utf-8").read()
    out, i, depth, n = [], 0, 0, len(t)
    while i < n:
        if t.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and t.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if t[i] == "\n" else " "); i += 1; continue
        if t.startswith("--", i):
            j = t.find("\n", i); i = n if j < 0 else j; continue
        if t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == "\\" else 1
            out.append(t[i:j + 1]); i = j + 1; continue
        out.append(t[i]); i += 1
    return "".join(out).split("\n")


def theorems(m):
    ns, out = [], []
    for line in code_lines(m.replace(".", "/") + ".lean"):
        x = re.match(r'^namespace\s+(\S+)', line)
        if x:
            ns.append(x.group(1)); continue
        x = re.match(r'^end\s+(\S+)', line)
        if x and ns and ns[-1] == x.group(1):
            ns.pop(); continue
        x = re.match(r'^(?:@\[[^\]]*\]\s*)?theorem\s+(\S+)', line)
        if x:
            out.append(".".join(ns + [x.group(1)]))
    return out


def report(log, expected, selection, listings):
    sel = [x.strip() for x in open(selection, encoding="utf-8") if x.strip()]
    mods, directives = set(), []
    for p in listings:
        for line in open(p, encoding="utf-8"):
            if line.startswith("import "):
                mods.add(line.split()[1])
            elif line.startswith("#print axioms "):
                directives.append(line[len("#print axioms "):].strip())
    exp = set()
    for line in open(expected, encoding="utf-8"):
        x = line.split()
        if len(x) == 2 and x[0] in set(sel):
            exp.add(x[1])
    cover = 0
    if not sel or not directives or mods != set(sel):
        cover = 1
        print(f"refused: the listings do not cover the selection: selection={len(sel)} "
              f"imported={len(mods)} directives={len(directives)} "
              f"absent={sorted(set(sel) - mods)[:5]} extra={sorted(mods - set(sel))[:5]}")
    seen, bad, errors = set(), 0, 0
    for line in open(log, encoding="utf-8"):
        line = line.rstrip("\n")
        if re.search(r":\d+:\d+: error", line):
            errors += 1
            print("refused: error:", line[:200])
            continue
        x = REPORT.match(line)
        if not x:
            continue
        name = x.group(1)
        seen.add(name)
        axioms = [] if x.group(3) else [a.strip() for a in x.group(2).split(",") if a.strip()]
        other = [a for a in axioms if a not in STANDARD]
        if other:
            bad += 1
            print(f"refused: {name} depends on {', '.join(other)}")
    missing = sorted(exp - seen)
    unexpected = sorted(seen - exp)
    unreported = sorted(set(directives) - seen)
    for n in missing[:20]:
        print("refused: no report for", n, "(scripts/expected/theorems.txt)")
    for n in unexpected[:20]:
        print("refused: a report for", n, "which scripts/expected/theorems.txt does not list")
    for n in unreported[:20]:
        print("refused: no report for the directive", n)
    print(f"printed={len(seen)} nonstandard={bad} errors={errors} expected={len(exp)} "
          f"missing={len(missing)} unexpected={len(unexpected)} unreported={len(unreported)}")
    return 1 if cover or bad or errors or missing or unexpected or unreported else 0


if __name__ == "__main__":
    kind, args = sys.argv[1], sys.argv[2:]
    if kind == "report":
        sys.exit(report(args[0], args[1], args[2], args[3:]))
    if kind == "names":
        print("\n".join(f"{m} {t}" for m in args for t in theorems(m)))
        sys.exit(0)
    out = (["module"] if kind == "module" else []) + [f"import {m}" for m in args]
    for m in args:
        out += ["#print axioms " + t for t in theorems(m)]
    print("\n".join(out))
