#!/bin/sh
# Checks the file conventions of the repository on every `.lean` file of the libraries, the module
# lists, `lakefile.toml` and `scripts/`. Prints one line per violation, then the count of each check;
# exits 1 when a count is not 0. POSIX shell and awk only.
#
#   header       the first five lines are the copyright, license and authors block
#   description  the first line after the imports opens the module description `/-! # Title`
#   option       a `set_option` that is not scoped with `in`
#   long         a line over 100 characters (a line with a URL excepted, and a line in the body of
#                a custom macro the module description names: the macro records its layout)
#   construct    in code: axiom, sorry, admit, native_decide, opaque, partial, unsafe,
#                noncomputable, implemented_by, grind, aesop, a custom macro, notation or syntax
#                (a custom one whose quoted name the module description names in backquotes passes)
#   lambda       `λ` in code (write `fun`)
#   dollar       `$` as application in code (write `<|` or `|>`)
#   todo         TODO or FIXME anywhere
#   internal     a worker or lot name, a machine path, a tool or assistant name, a private branch
#                name, in comments, the module lists, `lakefile.toml` and `scripts/`
#   prose        "we", "simply", "clearly", "obviously", "trivially" in comments and docstrings
cd "$(dirname "$0")/.." || exit 2
out=$(mktemp) || exit 2

files=$(find ColadaEngine Spec Props Interface Headline Shared -name '*.lean' 2>/dev/null | sort)
others="modules.txt $(ls modules/*.txt 2>/dev/null) lakefile.toml $(ls scripts/* | sort)"

# shellcheck disable=SC2086
LC_ALL=C awk '
BEGIN { for (i = 128; i < 192; i++) cb = cb sprintf("%c", i); cont = "[" cb "]" }
# The length of a line in characters: its bytes less the UTF-8 continuation bytes.
function chars(s,    t) { t = s; gsub(cont, "", t); return length(t) }
function report(check, line, text) {
  printf "%s\t%s:%d: %s\n", check, (rfile != "" ? rfile : FILENAME), line, substr(text, 1, 140)
  count[check]++
}
# A custom syntax line is accepted when the module description names it in backquotes.
function stated(c,    q, rest, name) {
  q = index(c, "\""); if (q == 0) return 0
  rest = substr(c, q + 1); name = substr(rest, 1, index(rest, "\"") - 1)
  return name != "" && index(desc, "`" name "`") > 0
}
# Splits a line into its code part (`code`, string contents left out) and its comment part
# (`comm`), carrying the depth of nested block comments and the string state across lines.
function split_line(s,    i, n, c, d) {
  code = ""; comm = ""; n = length(s); i = 1
  while (i <= n) {
    c = substr(s, i, 1); d = substr(s, i, 2)
    if (depth > 0) {
      if (d == "/-") { depth++; comm = comm d; i += 2; continue }
      if (d == "-/") { depth--; comm = comm d; i += 2; continue }
      comm = comm c; i++; continue
    }
    if (instr) {
      if (c == "\\") { i += 2; continue }
      if (c == "\"") { instr = 0; code = code c }
      i++; continue
    }
    if (d == "--") { comm = comm substr(s, i); break }
    if (d == "/-") { depth = 1; comm = comm d; i += 2; continue }
    if (c == "\"") { instr = 1 }
    code = code c; i++
  }
}
function finish_file() {
  if (fname == "") return
  rfile = fname
  if (hdr != 5) report("header", 1, "missing or wrong copyright block")
  if (!descok) report("description", lastimport + 1, "no module description `/-! # Title` right after the imports")
  rfile = ""
}
FNR == 1 { finish_file(); fname = FILENAME; depth = 0; instr = 0; hdr = 0; lastimport = 0
           state = "head"; descok = 0; indesc = 0; desc = ""; inmacro = 0 }
{
  line = $0
  if (FNR == 1 && line == "/-") hdr++
  if (FNR == 2 && line == "Copyright (c) 2026 QuantuLabs. All rights reserved.") hdr++
  if (FNR == 3 && line == "Released under Apache 2.0 license as described in the file LICENSE.") hdr++
  if (FNR == 4 && line == "Authors: Lean Colada Engine Contributors") hdr++
  if (FNR == 5 && line == "-/") hdr++
  wasdepth = depth
  split_line(line)
  # description: the first non-blank line after the header, `module` and the imports
  if (state == "head" && wasdepth == 0 && FNR > 5) {
    if (line ~ /^(public[ \t]+)?(meta[ \t]+)?import[ \t]/) lastimport = FNR
    else if (line ~ /^module[ \t]*$/ || line ~ /^[ \t]*$/) { }
    else {
      state = "body"
      if (line ~ /^\/-!/) { indesc = 1; desc = "" }
      if (line ~ /^\/-![ \t]*$/) state = "title"
      else if (line ~ /^\/-![ \t]*# /) descok = 1
    }
  } else if (state == "title") {
    state = "body"; if (line ~ /^# /) descok = 1
  }
  if (indesc) { desc = desc " " line; if (depth == 0) indesc = 0 }
  if (line ~ /^[ \t]*$/) inmacro = 0
  if (code ~ /^[ \t]*((local|scoped)[ \t]+)?macro[ \t]/ && stated(line)) inmacro = 1
  if (chars(line) > 100 && line !~ /https?:\/\// && !inmacro) report("long", FNR, line)
  if (line ~ /TODO|FIXME/) report("todo", FNR, line)
  if (code ~ /^[ \t]*set_option[ \t]/ && code !~ /[ \t]in[ \t]*$/) report("option", FNR, line)
  pad = " " code " "
  if (pad ~ /[^A-Za-z0-9_.\047](sorry|admit|native_decide|implemented_by|grind|aesop)[^A-Za-z0-9_\047]/ ||
      code ~ /^[ \t]*(@\[[^]]*\][ \t]*)?((private|protected|public)[ \t]+)*(axiom|opaque|partial|unsafe|noncomputable)[ \t]/ ||
      (code ~ /^[ \t]*(@\[[^]]*\][ \t]*)?((local|scoped)[ \t]+)?(macro|macro_rules|notation|syntax|elab|elab_rules|infix|infixl|infixr|prefix|postfix)[ \t]/ &&
       !stated(line)))
    report("construct", FNR, line)
  if (code ~ /λ/) report("lambda", FNR, line)
  if (pad ~ /[ (]\$[ \n]/ || code ~ /[ (]\$$/) report("dollar", FNR, line)
  if (comm != "") {
    lc = tolower(comm)
    if (lc ~ /(^|[^a-z])(we|simply|clearly|obviously|trivially)([^a-z]|$)/) report("prose", FNR, line)
    if (comm ~ /LEAN-[A-Z0-9]|[Ll](ane|ot)[- \t]+(p[0-9]+|pl|cp|rx[a-e]|int[0-9]|e[0-9]|fin[0-9]+|hyg)([^a-z0-9]|$)|SPEC-[A-Z]|[A-Z]+-[A-Z]+\.md|[Oo]rchestrator|[Cc]odex|[Cc]laude|[Oo]pus|[Gg]emini|GPT-|[Aa]ssistant|\/Volumes\/|\/Users\/|\/private\/|\/tmp\/|(^|[^a-z])(wt|par|int)\/[a-z0-9]|wt-(par|fin|int)/)
      report("internal", FNR, line)
  }
}
END {
  finish_file()
  n = split("header description option long construct lambda dollar todo internal prose", k, " ")
  for (i = 1; i <= n; i++) { printf "count\t%s=%d\n", k[i], count[k[i]] + 0; total += count[k[i]] }
  printf "count\tfailures=%d\n", total
}' $files > "$out" 2>&1

# The module lists, the lakefile and the scripts (this file aside): internal names anywhere in the
# text.
p1='LEAN-[A-Z0-9]'
p2='[Ll](ane|ot)[ 	]+(p[0-9]+|pl|cp|rx[a-e]|int[0-9]|e[0-9]|fin[0-9]+|hyg)([^a-z0-9]|$)'
p3='[Oo]rchestrator|[Cc]odex|[Cc]laude|[Oo]pus|[Gg]emini|GPT-|[Aa]ssistant'
p4='/Volumes/|/Users/|/private/|/tmp/|(^|[^a-z])(wt|par|int)/[a-z0-9]|wt-(par|fin|int)'
# shellcheck disable=SC2086
other=$(grep -nE "$p1|$p2|$p3|$p4" $others 2>/dev/null | grep -v '^scripts/lint.sh:')
nother=0
if [ -n "$other" ]; then
  nother=$(printf '%s\n' "$other" | wc -l | tr -d ' ')
  printf '%s\n' "$other" | sed 's/^/internal	/' | cut -c1-160
fi
grep -v '^count	' "$out"
sed -n 's/^count	//p' "$out" | grep -v '^failures=' | sed "s/^internal=\([0-9]*\)/internal=\1 (lists and scripts: $nother more)/"
fail=$(sed -n 's/^count	failures=//p' "$out")
fail=$((fail + nother))
rm -f "$out"
echo "lint failures=$fail files=$(echo "$files" | wc -l | tr -d ' ')"
[ "$fail" -eq 0 ]
