"""A lexical scan of the public Lean files and of the module lists: the files are read with
comments and string literals left out (the terms of an interpolated string `{…}` are kept).
usage: scan.py --lists <list>... --roots <root>... [--runners <file>...]
Every `.lean` file under the roots (a root `.` is the whole repository, `.lake`, `.git` and
`vendor` left out) and every runner is read. Refuses, one line each:
- a marker: `sorry`, `admit`, an `axiom` declaration (with any modifier), `native_decide` or
  `decide +native`, `unsafe`, `implemented_by`, `extern` (alone or inside an attribute list),
  `debug.skipKernelTC`, `ofReduceBool`;
- an import whose root is not in the allowlist: the roots of this repository, `Aeneas`, `Mathlib`
  and Lean's own `Init`, `Lean`, `Std`;
- a `theorem` or `lemma` declaration that scripts/axlist.py does not list (its `#print axioms`
  would not run);
- a Lean file that is in no list and is not a runner, a listed module with no file, a runner with
  no file, a missing root, a missing or empty list, no file at all;
- a module in two lists or twice in one;
- a difference between each list and its entries in scripts/expected/modules.txt, compared in
  order (`<list> <module>` per line).
This scan reads text; the kernel-level check that backs it is the axiom report of
scripts/axioms.sh (a `sorry` or a declared axiom shows up there as an axiom).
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
    ("extern", r"@\[[^\]]*\bextern\b"),
    ("skipKernelTC", r"\bskipKernelTC\b"),
    ("ofReduceBool", r"\bofReduce(?:Bool|Nat)\b"),
]
DECL = re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|public|noncomputable"
                  r"|nonrec)[ \t]+)*(?:theorem|lemma)[ \t]+(\S+)")
LISTED = re.compile(r"^(?:@\[[^\]]*\]\s*)?theorem\s+(\S+)")  # scripts/axlist.py, on its code lines
IMPORT = re.compile(r"(?m)^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?(\S+)")


def strip(text):
    """The text with comments (nested block comments included) and string literals blanked, the
    terms `{…}` of an interpolated string (`s!"…"`, `m!"…"`, …) kept; line breaks are kept, so
    line numbers stay."""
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
            j, brace, interp = i + 1, 0, i > 0 and text[i - 1] == "!"
            seg = [" "]
            while j < n and (brace or text[j] != '"'):
                x = text[j]
                if brace and x == '"':
                    k = j + 1
                    while k < n and text[k] != '"':
                        k += 2 if text[k] == "\\" else 1
                    seg.append("".join("\n" if y == "\n" else " " for y in text[j:k + 1]))
                    j = k + 1
                    continue
                if not brace and x == "\\":
                    seg.append(" \n" if text[j + 1:j + 2] == "\n" else "  "); j += 2
                    continue
                if interp and x == "{":
                    brace += 1
                    seg.append(" " if brace == 1 else x)
                elif brace and x == "}":
                    brace -= 1
                    seg.append(" " if brace == 0 else x)
                else:
                    seg.append(x if brace or x == "\n" else " ")
                j += 1
            seg.append(" ")
            out.append("".join(seg)); i = j + 1
        else:
            out.append(c); i += 1
    return "".join(out)


SKIP = {".lake", ".git", "vendor"}


def lean_files(root):
    """The `.lean` files under root, sorted; `.lake`, `.git` and `vendor` left out."""
    out = []
    for d, dirs, names in os.walk(root, onerror=lambda e: (_ for _ in ()).throw(e)):
        dirs[:] = sorted(x for x in dirs if x not in SKIP)
        out += [os.path.normpath(os.path.join(d, x)) for x in names if x.endswith(".lean")]
    return sorted(out)


def main(argv):
    lists, roots, runners, mode = [], [], [], None
    for a in argv:
        if a in ("--lists", "--roots", "--runners"):
            mode = a
        elif mode == "--lists":
            lists.append(a)
        elif mode == "--roots":
            roots.append(a)
        elif mode == "--runners":
            runners.append(a)
        else:
            print("usage: scan.py --lists <list>... --roots <root>... [--runners <file>...]")
            return 2
    count = {"markers": 0, "imports": 0, "unlisted_theorems": 0, "missing": 0, "inventory": 0}

    def refuse(kind, msg):
        count[kind] += 1
        print("refused:", msg)

    if not lists or not roots:
        refuse("missing", "no list or no root given")
    pairs = []
    for l in lists:
        if not os.path.isfile(l):
            refuse("missing", f"{l}: list missing")
            continue
        got = [(l, m) for m in (x.strip() for x in open(l, encoding="utf-8"))
               if m and not m.startswith("#")]
        if not got:
            refuse("missing", f"{l}: list empty")
        pairs += got
    seen = {}
    for l, m in pairs:
        if m in seen:
            refuse("inventory", f"{m}: in {seen[m]} and in {l}")
        seen.setdefault(m, l)
    mods = set(seen)
    files = []
    for r in roots:
        if not os.path.isdir(r):
            refuse("missing", f"{r}: root missing")
            continue
        files += lean_files(r)
    for f in runners:
        if not os.path.isfile(f):
            refuse("missing", f"{f}: runner, no file")
    files = sorted(set(files) | {f for f in runners if os.path.isfile(f)})
    if not files:
        refuse("missing", "no Lean file under the roots")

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
        mod = f[:-len(".lean")].replace(os.sep, ".")
        if mod not in mods and f not in runners:
            refuse("missing", f"{f}: in no module list and not a runner")
    for _, m in pairs:
        if not os.path.isfile(m.replace(".", "/") + ".lean"):
            refuse("missing", f"{m}: listed, no file")
    exp_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "expected", "modules.txt")
    expected = {l: [] for l in lists}
    for line in open(exp_path, encoding="utf-8"):
        x = line.split()
        if len(x) == 2 and x[0] in expected:
            expected[x[0]].append(x[1])
    for l in lists:
        have = [m for k, m in pairs if k == l]
        want = expected[l]
        if have != want:
            i = next((k for k, (a, b) in enumerate(zip(have, want)) if a != b), min(len(have), len(want)))
            refuse("inventory", f"{l}: differs from scripts/expected/modules.txt at entry {i + 1}: "
                   f"{have[i] if i < len(have) else '(end)'} for {want[i] if i < len(want) else '(end)'}")
    print(f"files={len(files)} modules={len(pairs)} " + " ".join(f"{k}={v}" for k, v in count.items()))
    return 1 if any(count.values()) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
