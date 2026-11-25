"""Rust item inventory versus Lean citations. Standard library only; run with python3 -I."""
import os
import re
import sys

RUST_FILES = [
    "src/math.rs",
    "src/funding.rs",
    "src/margin.rs",
    "src/solvency.rs",
    "src/discovery.rs",
    "percolator/src/colada.rs",
    "percolator/src/i128.rs",
]
DRIFT = 3
NAME_DRIFT = 25

# ---------------------------------------------------------------- cfg evaluation


def cfg_true(expr):
    """Production build: no test, no kani, no feature enabled."""
    expr = expr.strip()
    m = re.fullmatch(r"(any|all|not)\((.*)\)", expr, re.S)
    if m:
        op, inner = m.group(1), m.group(2)
        parts, depth, cur = [], 0, ""
        for ch in inner:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            if ch == "," and depth == 0:
                parts.append(cur)
                cur = ""
            else:
                cur += ch
        if cur.strip():
            parts.append(cur)
        vals = [cfg_true(p) for p in parts]
        if op == "any":
            return any(vals)
        if op == "all":
            return all(vals)
        return not vals[0]
    return False  # test, kani, feature = "..."


# ---------------------------------------------------------------- Rust scanner


def strip_code(lines):
    """Remove comments, string and char literal contents; keep line structure."""
    out, in_block = [], 0
    for line in lines:
        res, i, n = [], 0, len(line)
        while i < n:
            if in_block:
                if line.startswith("*/", i):
                    in_block -= 1
                    i += 2
                elif line.startswith("/*", i):
                    in_block += 1
                    i += 2
                else:
                    i += 1
                continue
            c = line[i]
            if line.startswith("//", i):
                break
            if line.startswith("/*", i):
                in_block += 1
                i += 2
                continue
            if c == '"':
                j = i + 1
                while j < n and line[j] != '"':
                    j += 2 if line[j] == "\\" else 1
                res.append('""')
                i = j + 1
                continue
            if c == "'":
                m = re.match(r"'(\\.|[^\\'])'", line[i:])
                if m:
                    res.append("' '")
                    i += m.end()
                    continue
            res.append(c)
            i += 1
        out.append("".join(res))
    return out


VIS = r"(?:pub(?:\s*\([^)]*\))?\s+)?"
RE_FN = re.compile(r"^\s*" + VIS + r"(?:default\s+)?(?:const\s+)?(?:async\s+)?(?:unsafe\s+)?(?:extern\s+\"[^\"]*\"\s+)?fn\s+(\w+)")
RE_CONST = re.compile(r"^\s*" + VIS + r"const\s+(\w+)\s*:")
RE_STATIC = re.compile(r"^\s*" + VIS + r"static\s+(?:mut\s+)?(\w+)\s*:")
RE_TYPE = re.compile(r"^\s*" + VIS + r"type\s+(\w+)")
RE_STRUCT = re.compile(r"^\s*" + VIS + r"struct\s+(\w+)")
RE_ENUM = re.compile(r"^\s*" + VIS + r"enum\s+(\w+)")
RE_TRAIT = re.compile(r"^\s*" + VIS + r"(?:unsafe\s+)?trait\s+(\w+)")
RE_IMPL = re.compile(r"^\s*(?:unsafe\s+)?impl\b\s*(?:<[^{]*?>)?\s*(.*?)\s*(?:where\b.*)?\{?\s*$")
RE_MOD = re.compile(r"^\s*" + VIS + r"mod\s+(\w+)\s*\{")
RE_MACRO = re.compile(r"^\s*macro_rules!\s*(\w+)")
RE_FIELD = re.compile(r"^\s*" + VIS + r"(\w+)\s*:")
RE_VARIANT = re.compile(r"^\s*(\w+)\s*(?:\{|\(|=|,|$)")


class Item:
    def __init__(self, file, line, kind, name, owner, trait, excluded, head):
        self.file, self.line, self.kind, self.name = file, line, kind, name
        self.owner, self.trait, self.excluded, self.head = owner, trait, excluded, head
        self.end = line
        self.lean = []  # (decl, how)
        self.fields_of = None

    @property
    def qual(self):
        q = f"{self.owner}::{self.name}" if self.owner else self.name
        if self.trait:
            q += f" [impl {self.trait}]"
        return q

    @property
    def short(self):
        return os.path.basename(self.file)


def impl_target(text):
    text = re.sub(r"\s+", " ", text.strip().rstrip("{").strip())
    m = re.match(r"(.*?)\s+for\s+(.*)$", text)
    if m:
        trait, typ = m.group(1), m.group(2)
    else:
        trait, typ = None, text
    typ = re.sub(r"<.*>", "", typ).strip().split("::")[-1]
    if trait:
        trait = trait.strip()
    return typ, trait


def scan_rust(path, rel):
    raw = open(path, encoding="utf-8").read().split("\n")
    code = strip_code(raw)
    items = []
    depth = 0
    stack = []  # (kind, name, trait, depth_opened, excluded, item)
    awaiting = None  # (kind, name, trait, excluded, item)
    pending_excl = False
    head = None
    for idx, line in enumerate(code):
        ln = idx + 1
        rline = raw[idx].strip()
        top = stack[-1] if stack else None
        in_body = top is not None and top[0] in ("fn", "field-skip")
        cur_excl = any(s[4] for s in stack)
        if not in_body and awaiting is None:
            s = line.strip()
            if rline.startswith("///") or rline.startswith("//!") or rline.startswith("#[") or rline.startswith("#!["):
                if head is None:
                    head = ln
            m = re.match(r"^\s*#\[cfg\((.*)\)\]\s*$", line)
            if m and not cfg_true(m.group(1)):
                pending_excl = True
            if s and not s.startswith("#") and not rline.startswith("//"):
                excl = cur_excl or pending_excl
                owner_ctx = top
                kind = None
                if owner_ctx and owner_ctx[0] == "struct":
                    fm = RE_FIELD.match(line)
                    if fm and depth == owner_ctx[3]:
                        it = Item(rel, ln, "field", fm.group(1), owner_ctx[1], None, excl, head or ln)
                        items.append(it)
                elif owner_ctx and owner_ctx[0] == "enum":
                    vm = RE_VARIANT.match(line)
                    if vm and depth == owner_ctx[3] and vm.group(1) not in ("pub",):
                        it = Item(rel, ln, "variant", vm.group(1), owner_ctx[1], None, excl, head or ln)
                        items.append(it)
                        if line.rstrip().endswith("{") or "(" in line and ")" not in line:
                            pass
                else:
                    owner = owner_ctx[1] if owner_ctx and owner_ctx[0] in ("impl", "trait") else None
                    trait = owner_ctx[2] if owner_ctx and owner_ctx[0] == "impl" else None
                    if owner_ctx and owner_ctx[0] == "trait":
                        owner, trait = owner_ctx[1], None
                    m_fn = RE_FN.match(line)
                    if m_fn:
                        k = "fn"
                        if owner_ctx and owner_ctx[0] == "impl":
                            k = "trait-impl-fn" if trait else "method"
                        elif owner_ctx and owner_ctx[0] == "trait":
                            k = "trait-fn"
                        it = Item(rel, ln, k, m_fn.group(1), owner, trait, excl, head or ln)
                        items.append(it)
                        awaiting = ("fn", m_fn.group(1), None, excl, it)
                    elif RE_CONST.match(line):
                        it = Item(rel, ln, "const", RE_CONST.match(line).group(1), owner, trait, excl, head or ln)
                        items.append(it)
                    elif RE_STATIC.match(line):
                        it = Item(rel, ln, "static", RE_STATIC.match(line).group(1), owner, trait, excl, head or ln)
                        items.append(it)
                    elif RE_TYPE.match(line):
                        it = Item(rel, ln, "type", RE_TYPE.match(line).group(1), owner, trait, excl, head or ln)
                        items.append(it)
                    elif RE_STRUCT.match(line):
                        name = RE_STRUCT.match(line).group(1)
                        it = Item(rel, ln, "struct", name, None, None, excl, head or ln)
                        items.append(it)
                        rest = line[RE_STRUCT.match(line).end():]
                        if "(" in rest.split("{")[0] or rest.strip().endswith(";"):
                            awaiting = None if ";" in rest else ("field-skip", name, None, excl, it)
                        else:
                            awaiting = ("struct", name, None, excl, it)
                    elif RE_ENUM.match(line):
                        name = RE_ENUM.match(line).group(1)
                        it = Item(rel, ln, "enum", name, None, None, excl, head or ln)
                        items.append(it)
                        awaiting = ("enum", name, None, excl, it)
                    elif RE_TRAIT.match(line):
                        name = RE_TRAIT.match(line).group(1)
                        it = Item(rel, ln, "trait", name, None, None, excl, head or ln)
                        items.append(it)
                        awaiting = ("trait", name, None, excl, it)
                    elif RE_MACRO.match(line):
                        it = Item(rel, ln, "macro", RE_MACRO.match(line).group(1), None, None, excl, head or ln)
                        items.append(it)
                        awaiting = ("fn", it.name, None, excl, it)
                    elif re.match(r"^\s*(?:unsafe\s+)?impl\b", line):
                        typ, tr = impl_target(RE_IMPL.match(line).group(1) if RE_IMPL.match(line) else line)
                        awaiting = ("impl", typ, tr, excl, None)
                    elif RE_MOD.match(line):
                        awaiting = ("mod", RE_MOD.match(line).group(1), None, excl, None)
                pending_excl = False
                head = None
        # brace / semicolon scan
        for ch in line:
            if ch == "{":
                depth += 1
                if awaiting is not None:
                    k, name, tr, excl, it = awaiting
                    stack.append((k, name, tr, depth, excl, it))
                    awaiting = None
            elif ch == "}":
                if stack and stack[-1][3] == depth:
                    k, name, tr, d, excl, it = stack.pop()
                    if it is not None:
                        it.end = ln
                depth -= 1
            elif ch == ";" and awaiting is not None and depth == (stack[-1][3] if stack else 0):
                if awaiting[0] in ("fn", "field-skip"):
                    if awaiting[4] is not None:
                        awaiting[4].end = ln
                    awaiting = None
            elif ch == "(" and awaiting is not None and awaiting[0] == "struct":
                awaiting = ("field-skip",) + awaiting[1:]
        if top is not None and top[0] in ("struct", "enum"):
            pass
    return items, len(raw)


# ---------------------------------------------------------------- Lean scanner

RE_DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|scoped|local)\s+)*"
    r"(def|theorem|lemma|abbrev|structure|inductive|instance|class|example)\b\s*([^\s:({\[]*)"
)
RE_CITE = re.compile(r"(?:[\w./-]*/)?(math|funding|margin|solvency|discovery|colada|i128)\.rs:(\d+)(?:\s*[-–]\s*(\d+))?")
FILE_OF = {
    "math": "src/math.rs",
    "funding": "src/funding.rs",
    "margin": "src/margin.rs",
    "solvency": "src/solvency.rs",
    "discovery": "src/discovery.rs",
    "colada": "percolator/src/colada.rs",
    "i128": "percolator/src/i128.rs",
}


class Decl:
    def __init__(self, path, line, kind, name, ns, doc, opens):
        self.path, self.line, self.kind, self.name, self.ns = path, line, kind, name, ns
        self.doc, self.opens = doc, opens
        self.text = ""
        self.members = []  # structure fields / inductive constructors

    @property
    def full(self):
        if self.name.startswith("_root_."):
            return self.name[7:]
        return f"{self.ns}.{self.name}" if self.ns else self.name

    @property
    def is_spec(self):
        return self.kind not in ("theorem", "lemma", "example")

    @property
    def is_limb(self):
        return "Limb" in self.path


def scan_lean(root):
    decls = []
    for dirpath, _, files in os.walk(root):
        for f in sorted(files):
            if not f.endswith(".lean"):
                continue
            path = os.path.join(dirpath, f)
            rel = os.path.relpath(path, os.path.dirname(root.rstrip("/")))
            lines = open(path, encoding="utf-8").read().split("\n")
            nss, opens = [], set()
            doc, doc_open, doc_buf, last_doc_end = None, False, [], -10
            pend_sec = ""
            cur = None
            body = []
            for i, line in enumerate(lines):
                s = line.strip()
                if doc_open:
                    doc_buf.append(line)
                    if "-/" in line:
                        doc_open = False
                        doc = "\n".join(doc_buf)
                        last_doc_end = i
                    continue
                if s.startswith("/-!"):
                    j = i
                    while j < len(lines) and "-/" not in lines[j][(3 if j == i else 0):]:
                        j += 1
                    sec = "\n".join(lines[i:j + 1])
                    k = j + 1
                    while k < len(lines) and not lines[k].strip():
                        k += 1
                    ranged = any(m.group(3) for m in RE_CITE.finditer(sec))
                    if k < len(lines) and lines[k].strip().startswith("/--") and not ranged:
                        pend_sec = sec
                if s.startswith("/--"):
                    doc_buf = [line]
                    if "-/" in s[3:]:
                        doc = line
                        last_doc_end = i
                    else:
                        doc_open = True
                    continue
                m = re.match(r"^namespace\s+(\S+)", s)
                if m:
                    nss.append(m.group(1))
                    continue
                m = re.match(r"^end\s+(\S+)\s*$", s)
                if m and nss and nss[-1] == m.group(1):
                    nss.pop()
                    continue
                m = re.match(r"^open\s+(.*)$", s)
                if m:
                    for o in m.group(1).split():
                        if o[:1].isupper():
                            opens.add(o)
                dm = RE_DECL.match(line)
                if dm:
                    if cur is not None:
                        cur.text = "\n".join(body)
                    gap_ok = all(re.match(r"^\s*(@\[.*\])?\s*$", lines[j]) for j in range(last_doc_end + 1, i))
                    dd = doc if gap_ok and doc else ""
                    if dd and pend_sec:
                        dd = dd + "\n" + pend_sec
                    pend_sec = ""
                    d = Decl(rel, i + 1, dm.group(1), dm.group(2), ".".join(nss), dd, set(opens))
                    decls.append(d)
                    cur, body = d, [line]
                    doc = None
                    continue
                if cur is not None:
                    body.append(line)
                    if cur.kind == "structure":
                        fm = re.match(r"^\s+(\w+)\s*:", line)
                        if fm:
                            cur.members.append(fm.group(1))
                        fm = re.match(r"^\s+\(([\w\s]+)\s*:", line)
                        if fm:
                            cur.members.extend(fm.group(1).split())
                    elif cur.kind == "inductive":
                        for cm in re.finditer(r"\|\s*(\w+)", line):
                            cur.members.append(cm.group(1))
            if cur is not None:
                cur.text = "\n".join(body)
    return decls


# ---------------------------------------------------------------- matching


def norm(s):
    return s.replace("_", "").lower()


def backticked(doc):
    names = set()
    for m in re.finditer(r"`([^`]+)`", doc):
        for tok in re.findall(r"[A-Za-z_][\w:]*", m.group(1)):
            names.add(tok)
            names.add(tok.split("::")[-1])
    return names


def leading_names(doc):
    """The run of backticked names a docstring opens with (cites removed), e.g. `A` / `B`, `C`."""
    body = re.sub(r"^\s*/--\s*", "", doc)
    body = RE_CITE.sub("", body)
    body = re.sub(r"``|\(\s*(,\s*)*\)", " ", body)
    body = re.sub(r"^[\s,]*", "", body)
    names = []
    while True:
        m = re.match(r"`([^`]*)`", body)
        if not m:
            break
        tok = re.sub(r"^(struct|enum|const|fn|impl)\s+", "", m.group(1).strip())
        tok = re.sub(r"[<(\[].*", "", tok).strip()
        if re.fullmatch(r"[A-Za-z_][\w:]*", tok):
            names.append(tok)
        body = body[m.end():]
        sep = re.match(r"\s*(?:/|,|;|or\b|and\b|also\b|=)?\s*(?=`)", body)
        if not sep:
            break
        body = body[sep.end():]
    return names


def name_hits(it, names):
    return it.name in names or f"{it.owner}::{it.name}" in names


def match(items_by_file, decls, lens, raw_lines):
    orphans, inner, drift = [], [], []
    allitems = [it for f in items_by_file for it in items_by_file[f]]
    for d in decls:
        if not d.doc:
            continue
        if not d.is_spec:
            for m in RE_CITE.finditer(d.doc):
                f, line = FILE_OF[m.group(1)], int(m.group(2))
                for it in items_by_file.get(f, []):
                    if it.name == "_" and it.kind == "const" and abs(it.line - line) <= DRIFT and not it.lean:
                        it.lean.append((d, "assert"))
            continue
        names = backticked(d.doc)
        lead = leading_names(d.doc)
        seen, cites = set(), []
        for m in RE_CITE.finditer(d.doc):
            if (m.group(1), m.group(2)) not in seen:
                seen.add((m.group(1), m.group(2)))
                cites.append(m)
        for m in cites:
            f, line = FILE_OF[m.group(1)], int(m.group(2))
            cands = [it for it in items_by_file.get(f, [])]
            if line > lens.get(f, 0):
                orphans.append((d, f, line, "line past end of file"))
                continue
            if "erive" in d.doc and re.match(r"\s*#\[derive", raw_lines[f][line - 1]):
                continue
            near = [it for it in cands if it.head - DRIFT <= line <= it.line + DRIFT]
            pick = None
            named_near = [it for it in near if name_hits(it, names)]
            if "assert" in d.doc:
                named_near += [it for it in near if it.name == "_"]
            lead_far = [it for it in cands if abs(it.line - line) <= NAME_DRIFT and name_hits(it, lead)]
            if lead_far and not any(name_hits(it, lead) for it in named_near):
                pick = min(lead_far, key=lambda it: abs(it.line - line))
            elif named_near:
                pick = min(named_near, key=lambda it: abs(it.line - line))
            elif near:
                pick = min(near, key=lambda it: (abs(it.line - line), 1 if it.lean else 0, it.line < line))
            if pick is None:
                span = [it for it in cands if it.line <= line <= it.end and it.kind not in ("field", "variant")]
                if span:
                    inner.append((d, f, line, min(span, key=lambda it: it.end - it.line)))
                else:
                    orphans.append((d, f, line, "no Rust item at or near this line"))
                continue
            how = "cite"
            if not (pick.head - DRIFT <= line <= pick.line + DRIFT):
                if pick.line <= line <= pick.end:
                    inner.append((d, f, line, pick))
                    how = "inner"
                else:
                    drift.append((d, f, line, pick))
            if all(x is not d for x, _ in pick.lean):
                pick.lean.append((d, how))
            for ch in cands:
                if ch.owner == pick.name and ch.kind not in ("field", "variant") and ch.name in names and not ch.lean:
                    ch.lean.append((d, "child"))
        if not cites:
            for nm in lead:
                hits = [it for it in allitems if (f"{it.owner}::{it.name}" == nm) or (it.name == nm and "::" not in nm)]
                if len({(it.file, it.line) for it in hits}) == 1 or (hits and "::" in nm):
                    for it in hits:
                        if all(x is not d for x, _ in it.lean):
                            it.lean.append((d, "name"))
    # fields and variants by member name in the owner's Lean structure / inductive
    for f, items in items_by_file.items():
        owners = {it.name: it for it in items if it.kind in ("struct", "enum")}
        for it in items:
            if it.kind not in ("field", "variant") or it.lean:
                continue
            own = owners.get(it.owner)
            if own is None:
                continue
            for d, _ in own.lean:
                if any(norm(mb) == norm(it.name) for mb in d.members):
                    it.lean.append((d, "member"))
                    break
    return orphans, inner, drift


def theorem_count(decl, theorems):
    full = decl.full
    parts = full.split(".")
    quals = [".".join(parts[i:]) for i in range(len(parts) - 1)]
    bare = parts[-1]
    pat_q = [re.compile(r"(?<![\w'.])" + re.escape(q) + r"(?![\w'])") for q in quals]
    pat_b = re.compile(r"(?<![\w'.])" + re.escape(bare) + r"(?![\w'])")
    nsd = ".".join(parts[:-1])
    n = 0
    for t in theorems:
        if any(p.search(t.text) for p in pat_q):
            n += 1
            continue
        if not pat_b.search(t.text):
            continue
        if not nsd or t.ns == nsd or t.ns.startswith(nsd + ".") or any(nsd == o or nsd.endswith("." + o) or o.endswith(nsd) for o in t.opens):
            n += 1
    return n


# ---------------------------------------------------------------- report


def main():
    rust_root, lean_root, out = sys.argv[1], sys.argv[2], sys.argv[3]
    items_by_file, lens = {}, {}
    for rel in RUST_FILES:
        its, n = scan_rust(os.path.join(rust_root, rel), rel)
        items_by_file[rel], lens[rel] = its, n
    decls = scan_lean(lean_root)
    raw_lines = {rel: open(os.path.join(rust_root, rel), encoding="utf-8").read().split("\n") for rel in RUST_FILES}
    orphans, inner, drift = match(items_by_file, decls, lens, raw_lines)
    theorems = [d for d in decls if not d.is_spec]
    tcount = {}

    def tc(d):
        if d.full not in tcount:
            tcount[d.full] = theorem_count(d, theorems)
        return tcount[d.full]

    o = []
    o.append("# Coverage: Rust items of colada-engine and their Lean counterparts\n")
    o.append("Generated by `scripts/coverage.sh`. Do not edit by hand.\n")
    o.append("An item is covered when a Lean specification (not a theorem) carries the Rust `file.rs:line` "
             f"in its docstring (±{DRIFT} lines, or up to ±{NAME_DRIFT} when the docstring also names the item in "
             "backticks; a line inside the item's doc-comment/attribute header counts). A struct field or enum "
             "variant is also covered when the Lean structure/inductive citing its owner has a member of the same "
             "name (case and `_` ignored). Items under a `#[cfg]` false in the production build (`test`, `kani`, "
             "the `test` feature) are excluded. `limb` = a declaration under a `Limbs` file cites the item too. "
             "`thms` = number of theorems whose statement or proof names the Lean declaration.\n")
    allitems = [it for rel in RUST_FILES for it in items_by_file[rel] if not it.excluded]
    missing = [it for it in allitems if not it.lean]
    o.append("## Totals\n")
    o.append("| file | items | covered | missing |")
    o.append("|---|---:|---:|---:|")
    for rel in RUST_FILES:
        its = [it for it in items_by_file[rel] if not it.excluded]
        cov = sum(1 for it in its if it.lean)
        o.append(f"| `{rel}` | {len(its)} | {cov} | {len(its) - cov} |")
    cov = len(allitems) - len(missing)
    o.append(f"| **total** | {len(allitems)} | {cov} | {len(missing)} |\n")
    o.append(f"Orphans: {len(orphans)}. Excluded by `cfg`: {sum(1 for rel in RUST_FILES for it in items_by_file[rel] if it.excluded)}.\n")
    for rel in RUST_FILES:
        o.append(f"## `{rel}`\n")
        o.append("| Rust item | kind | line | Lean declaration | Lean file | limb | thms |")
        o.append("|---|---|---:|---|---|---|---:|")
        for it in items_by_file[rel]:
            if it.excluded:
                continue
            specs = [d for d, _ in it.lean if not d.is_limb]
            limbs = [d for d, _ in it.lean if d.is_limb]
            show = specs or limbs
            names = "<br>".join(f"`{d.full}`" + ({"member": " (member)", "name": " (name)", "child": " (named in owner's spec)", "assert": " (theorem)", "inner": " (part)"}.get(how, "")) for d, how in it.lean if d in show) or "**MISSING**"
            files = "<br>".join(sorted({d.path for d in show})) or ""
            thms = sum(tc(d) for d in show) if show else 0
            o.append(f"| `{it.qual}` | {it.kind} | {it.line} | {names} | {files} | {'yes' if limbs else ''} | {thms} |")
        o.append("")
    o.append("## MISSING\n")
    for rel in RUST_FILES:
        ms = [it for it in missing if it.file == rel]
        if not ms:
            continue
        o.append(f"### `{rel}` ({len(ms)})\n")
        for it in ms:
            o.append(f"- `{it.short}:{it.line}` {it.kind} `{it.qual}`")
        o.append("")
    o.append("## ORPHAN\n")
    o.append("Lean specifications whose docstring cites a Rust location where no item exists.\n")
    for d, f, line, why in orphans:
        o.append(f"- `{d.full}` ({d.path}:{d.line}) cites `{os.path.basename(f)}:{line}`: {why}")
    if not orphans:
        o.append("(none)")
    o.append("\n## Duplicate specifications\n")
    o.append("Rust items specified by more than one Lean definition (line citations only, limb mirrors excluded): "
             "each copy is a separate formula, and only one can be the one the differential test runs.\n")
    ndup = 0
    for rel in RUST_FILES:
        for it in items_by_file[rel]:
            ds = [d for d, how in it.lean if how == "cite" and not d.is_limb and it.kind not in ("field", "variant")]
            if len(ds) > 1:
                ndup += 1
                o.append(f"- `{it.short}:{it.line}` `{it.qual}`: " + ", ".join(f"`{d.full}` ({d.path}:{d.line})" for d in ds))
    if not ndup:
        o.append("(none)")
    o.append("\n## Stale line citations\n")
    o.append("The docstring names the item but its line is off by more than the tolerance; the citation should be corrected.\n")
    for d, f, line, it in drift:
        o.append(f"- `{d.full}` ({d.path}:{d.line}) cites `{os.path.basename(f)}:{line}`; `{it.qual}` is at {it.line} ({line - it.line:+d})")
    if not drift:
        o.append("(none)")
    o.append("\n## Citations inside an item body\n")
    o.append("A specification cites a line inside an item's body: a sub-computation. Counted as coverage only when the docstring also names the item.\n")
    for d, f, line, it in inner:
        o.append(f"- `{d.full}` ({d.path}:{d.line}) cites `{os.path.basename(f)}:{line}` inside `{it.qual}` ({it.line}–{it.end})")
    if not inner:
        o.append("(none)")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w", encoding="utf-8") as fh:
        fh.write("\n".join(o) + "\n")
    per = []
    for rel in RUST_FILES:
        its = [it for it in items_by_file[rel] if not it.excluded]
        per.append(f"{os.path.basename(rel)[:-3]} {sum(1 for it in its if it.lean)}/{len(its)}")
    print(f"rust_items={len(allitems)} covered={cov} missing={len(missing)} orphans={len(orphans)} inner={len(inner)} stale={len(drift)} duplicates={ndup}")
    print("per_file=" + ", ".join(per))
    sys.exit(1 if missing else 0)


if __name__ == "__main__":
    main()
