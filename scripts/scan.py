"""Reads the public Lean files with comments and string literals left out, and the module lists.
usage: scan.py --lists <list>... --roots <root>... -- <file>...
Refuses, one line each:
- a marker: `sorry`, `admit`, an `axiom` declaration (with any modifier), `native_decide` or
  `decide +native`, `unsafe`, `implemented_by`, `extern`, `debug.skipKernelTC`, `ofReduceBool`;
- an import whose root is not in the allowlist: the roots of this repository, `Aeneas`, `Mathlib`
  and Lean's own `Init`, `Lean`, `Std`;
- a `theorem` or `lemma` declaration that scripts/axlist.py does not list (its `#print axioms`
  would not run);
- a public file in no list, a listed module with no file;
- a difference between the lists and scripts/expected/modules.txt (`<list> <module>` per line).
The last line is the summary: files, modules and the count of each kind of refusal."""
import os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from axlist import code_lines  # noqa: E402

ROOTS = {"ColadaEngine", "Spec", "Props", "Interface", "Headline", "Shared",
         "Aeneas", "Mathlib", "Init", "Lean", "Std"}
MARKERS = [
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("axiom", r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|public|noncomputable"
              r"|unsafe|partial|nonrec)[ \t]+)*axiom\b"),
    ("native_decide", r"\bnative_decide\b|\+native\b|\bnative\s*:=\s*true\b"),
    ("unsafe", r"\bunsafe\b"),
    ("implemented_by", r"\bimplemented_by\b"),
    ("extern", r"@\[\s*extern\b"),
    ("skipKernelTC", r"\bskipKernelTC\b"),
    ("ofReduceBool", r"\bofReduce(?:Bool|Nat)\b"),
]
DECL = re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|public|noncomputable"
                  r"|nonrec)[ \t]+)*(?:theorem|lemma)[ \t]+(\S+)")
LISTED = re.compile(r"^(?:@\[[^\]]*\]\s*)?theorem\s+(\S+)")  # scripts/axlist.py, on its code lines
IMPORT = re.compile(r"(?m)^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?(\S+)")


def strip(text):
    """The text with comments (nested block comments included) and string literals blanked;
    line breaks are kept, so line numbers stay."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        c = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1; out.append("  "); i += 2
            elif text.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; out.append("  "); i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i)); i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            seg = text[i:j + 1]
            out.append("".join("\n" if x == "\n" else " " for x in seg)); i = j + 1
        else:
            out.append(c); i += 1
    return "".join(out)


def main(argv):
    lists, roots, files, mode = [], [], [], None
    for a in argv:
        if a in ("--lists", "--roots", "--"):
            mode = a
        elif mode == "--lists":
            lists.append(a)
        elif mode == "--roots":
            roots.append(a)
        else:
            files.append(a)
    pairs = []
    for l in lists:
        for line in open(l):
            m = line.strip()
            if m and not m.startswith("#"):
                pairs.append((l, m))
    mods = {m for _, m in pairs}
    count = {"markers": 0, "imports": 0, "unlisted_theorems": 0, "missing": 0, "inventory": 0}

    def refuse(kind, msg):
        count[kind] += 1
        print("refused:", msg)

    for f in files:
        raw = open(f, encoding="utf-8").read()
        text = strip(raw)
        for name, pat in MARKERS:
            for m in re.finditer(pat, text):
                refuse("markers", f"{f}:{text.count(chr(10), 0, m.start()) + 1}: {name}")
        for m in IMPORT.finditer(text):
            if m.group(1).split(".")[0] not in ROOTS:
                refuse("imports", f"{f}:{text.count(chr(10), 0, m.start()) + 1}: import {m.group(1)}")
        declared = [m.group(1) for m in DECL.finditer(text)]
        listed = [m.group(1) for m in map(LISTED.match, code_lines(f)) if m]
        if sorted(declared) != sorted(listed):
            extra = sorted(set(declared) - set(listed)) or ["(count differs)"]
            refuse("unlisted_theorems", f"{f}: not reached by the axiom listing: {', '.join(extra[:5])}")
        mod = f[:-len(".lean")].replace("/", ".")
        if mod not in mods:
            refuse("missing", f"{f}: in no module list")
    for _, m in pairs:
        if not os.path.isfile(m.replace(".", "/") + ".lean"):
            refuse("missing", f"{m}: listed, no file")
    exp_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "expected", "modules.txt")
    expected = set()
    for line in open(exp_path):
        x = line.split()
        if len(x) == 2 and x[0] in lists:
            expected.add((x[0], x[1]))
    have = set(pairs)
    for l, m in sorted(expected - have):
        refuse("inventory", f"{m}: in scripts/expected/modules.txt for {l}, not in the list")
    for l, m in sorted(have - expected):
        refuse("inventory", f"{m}: in {l}, not in scripts/expected/modules.txt")
    print(f"files={len(files)} modules={len(pairs)} " + " ".join(f"{k}={v}" for k, v in count.items()))
    return 1 if any(count.values()) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
