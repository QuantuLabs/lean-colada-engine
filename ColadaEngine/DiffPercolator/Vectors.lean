/-
  Per-function vector files `percolator.<Type>.<function>.jsonl` (`docs/TRACES.md`).

  `I128.*` / `U128.*`: each vector is checked twice, against the meaning (`Percolator/I128.lean`,
  over `Int` / `Nat`) and against the deployed representation (`Percolator/I128Limbs.lean`,
  `I128Bpf` / `U128Bpf`, two `u64` halves).
-/
import ColadaEngine.DiffPercolator.Codec
import ColadaEngine.Percolator.I128Limbs

namespace ColadaEngine.DiffPercolator

open Lean ColadaEngine.Percolator

def ordJ : Ordering → Json
  | .lt => .str "Less"
  | .eq => .str "Equal"
  | .gt => .str "Greater"

def optJ {α : Type} (f : α → Json) : Option α → Json
  | some a => f a
  | none => .null

def bvI (x : Int) : BitVec 128 := BitVec.ofInt 128 x
def bvN (x : Nat) : BitVec 128 := BitVec.ofNat 128 x
def bI (x : Int) : I128Bpf := I128Bpf.new (bvI x)
def bU (x : Nat) : U128Bpf := U128Bpf.new (bvN x)
def jI (x : I128Bpf) : Json := jsInt x.toInt
def jU (x : U128Bpf) : Json := jsNat x.toNat

def okO (v : Json) : Outcome := .ok v
def panicOr {α : Type} (f : α → Json) : Except RustPanic α → Outcome
  | .ok a => .ok (f a)
  | .error _ => .panic

/-- `I128.<fn>`: (meaning, deployed representation), or `none` if unknown. -/
def evalI128 (fn : String) (j : Json) : D (Option (Outcome × Outcome)) := do
  let s : D Int := fint j "self"
  let r : D Int := fint j "rhs"
  let v : D Int := fint j "val"
  let bin (m : Int → Int → Json) (l : I128Bpf → BitVec 128 → Json) : D (Option (Outcome × Outcome)) := do
    let a ← s; let b ← r; pure (some (okO (m a b), okO (l (bI a) (bvI b))))
  let un (m : Int → Json) (l : I128Bpf → Json) : D (Option (Outcome × Outcome)) := do
    let a ← s; pure (some (okO (m a), okO (l (bI a))))
  match fn with
  | "abs" => un (jsInt ∘ I128.abs) (jI ∘ I128Bpf.abs)
  | "add_assign_i128" => bin (fun a b => jsInt (I128.addAssign a b)) (fun x y => jI (x.addAssign y))
  | "add_i128" => bin (fun a b => jsInt (I128.add a b)) (fun x y => jI (x.add y))
  | "sub_assign_i128" => bin (fun a b => jsInt (I128.subAssign a b)) (fun x y => jI (x.subAssign y))
  | "sub_i128" => bin (fun a b => jsInt (I128.sub a b)) (fun x y => jI (x.sub y))
  | "mul_i128" => bin (fun a b => jsInt (I128.mul a b)) (fun x y => jI (x.mul y))
  | "checked_add" => bin (fun a b => optJ jsInt (I128.checkedAdd a b)) (fun x y => optJ jI (x.checkedAdd y))
  | "checked_sub" => bin (fun a b => optJ jsInt (I128.checkedSub a b)) (fun x y => optJ jI (x.checkedSub y))
  | "checked_mul" => bin (fun a b => optJ jsInt (I128.checkedMul a b)) (fun x y => optJ jI (x.checkedMul y))
  | "checked_div" => bin (fun a b => optJ jsInt (I128.checkedDiv a b)) (fun x y => optJ jI (x.checkedDiv y))
  | "saturating_add" => bin (fun a b => jsInt (I128.saturatingAdd a b)) (fun x y => jI (x.saturatingAdd y))
  | "saturating_sub" => bin (fun a b => jsInt (I128.saturatingSub a b)) (fun x y => jI (x.saturatingSub y))
  | "saturating_add_i128" =>
    bin (fun a b => jsInt (I128.saturatingAddI128 a b)) (fun x y => jI (x.saturatingAddI128 (I128Bpf.new y)))
  | "saturating_sub_i128" =>
    bin (fun a b => jsInt (I128.saturatingSubI128 a b)) (fun x y => jI (x.saturatingSubI128 (I128Bpf.new y)))
  | "wrapping_add" => bin (fun a b => jsInt (I128.wrappingAdd a b)) (fun x y => jI (x.wrappingAdd y))
  | "cmp" => bin (fun a b => ordJ (I128.cmp a b)) (fun x y => ordJ (x.cmp (I128Bpf.new y)))
  | "partial_cmp" =>
    bin (fun a b => optJ ordJ (I128.partialCmp a b)) (fun x y => optJ ordJ (x.partialCmp (I128Bpf.new y)))
  | "eq" => bin (fun a b => .bool (I128.eq a b)) (fun x y => .bool (x.eq (I128Bpf.new y)))
  | "consts" =>
    pure (some (okO (Json.mkObj [("ZERO", jsInt I128.ZERO), ("MIN", jsInt I128.MIN), ("MAX", jsInt I128.MAX)]),
      okO (Json.mkObj [("ZERO", jI I128Bpf.ZERO), ("MIN", jI I128Bpf.MIN), ("MAX", jI I128Bpf.MAX)])))
  | "default" => pure (some (okO (jsInt I128.default), okO (jI I128Bpf.default)))
  | "fmt_debug" => un (fun a => .str (I128.debugFmt a)) (fun x => .str x.debugFmt)
  | "fmt_display" => un (fun a => .str (I128.displayFmt a)) (fun x => .str x.displayFmt)
  | "from_i128" => do let a ← v; pure (some (okO (jsInt (I128.fromI128 a)), okO (jI (I128Bpf.fromI128 (bvI a)))))
  | "from_i64" => do
    let a ← v; pure (some (okO (jsInt (I128.fromI64 a)), okO (jI (I128Bpf.fromI64 (BitVec.ofInt 64 a)))))
  | "new" => do let a ← v; pure (some (okO (jsInt (I128.new a)), okO (jI (I128Bpf.new (bvI a)))))
  | "set" => do
    let a ← s; let b ← v; pure (some (okO (jsInt (I128.set a b)), okO (jI ((bI a).set (bvI b)))))
  | "get" => un (jsInt ∘ I128.get) (fun x => jsInt x.get.toInt)
  | "into_i128" => un (jsInt ∘ I128.intoI128) (fun x => jsInt x.intoI128.toInt)
  | "is_negative" => un (.bool ∘ I128.isNegative) (.bool ∘ I128Bpf.isNegative)
  | "is_positive" => un (.bool ∘ I128.isPositive) (.bool ∘ I128Bpf.isPositive)
  | "is_zero" => un (.bool ∘ I128.isZero) (.bool ∘ I128Bpf.isZero)
  | "neg" => un (jsInt ∘ I128.neg) (jI ∘ I128Bpf.neg)
  | "unsigned_abs" => un (jsNat ∘ I128.unsignedAbs) (fun x => jsNat x.unsignedAbs.toNat)
  | _ => pure none

/-- `U128.<fn>`: (meaning, deployed representation), or `none` if unknown. -/
def evalU128 (fn : String) (j : Json) : D (Option (Outcome × Outcome)) := do
  let s : D Nat := fnat j "self"
  let r : D Nat := fnat j "rhs"
  let v : D Nat := fnat j "val"
  let binO (m : Nat → Nat → Outcome) (l : U128Bpf → BitVec 128 → Outcome) : D (Option (Outcome × Outcome)) := do
    let a ← s; let b ← r; pure (some (m a b, l (bU a) (bvN b)))
  let bin (m : Nat → Nat → Json) (l : U128Bpf → BitVec 128 → Json) :=
    binO (fun a b => okO (m a b)) (fun x y => okO (l x y))
  let un (m : Nat → Json) (l : U128Bpf → Json) : D (Option (Outcome × Outcome)) := do
    let a ← s; pure (some (okO (m a), okO (l (bU a))))
  match fn with
  | "add_assign_u128" => bin (fun a b => jsNat (U128.addAssign a b)) (fun x y => jU (x.addAssign y))
  | "add_u128" => bin (fun a b => jsNat (U128.add a b)) (fun x y => jU (x.add y))
  | "sub_assign_u128" => bin (fun a b => jsNat (U128.subAssign a b)) (fun x y => jU (x.subAssign y))
  | "sub_u128" => bin (fun a b => jsNat (U128.sub a b)) (fun x y => jU (x.sub y))
  | "mul_u128" => bin (fun a b => jsNat (U128.mul a b)) (fun x y => jU (x.mul y))
  | "div_u128" => binO (fun a b => panicOr jsNat (U128.div a b)) (fun x y => panicOr jU (x.div y))
  | "div_U128" => binO (fun a b => panicOr jsNat (U128.divU128 a b)) (fun x y => panicOr jU (x.divU128 (U128Bpf.new y)))
  | "checked_add" => bin (fun a b => optJ jsNat (U128.checkedAdd a b)) (fun x y => optJ jU (x.checkedAdd y))
  | "checked_sub" => bin (fun a b => optJ jsNat (U128.checkedSub a b)) (fun x y => optJ jU (x.checkedSub y))
  | "checked_mul" => bin (fun a b => optJ jsNat (U128.checkedMul a b)) (fun x y => optJ jU (x.checkedMul y))
  | "checked_div" => bin (fun a b => optJ jsNat (U128.checkedDiv a b)) (fun x y => optJ jU (x.checkedDiv y))
  | "saturating_add" => bin (fun a b => jsNat (U128.saturatingAdd a b)) (fun x y => jU (x.saturatingAdd y))
  | "saturating_sub" => bin (fun a b => jsNat (U128.saturatingSub a b)) (fun x y => jU (x.saturatingSub y))
  | "saturating_mul" => bin (fun a b => jsNat (U128.saturatingMul a b)) (fun x y => jU (x.saturatingMul y))
  | "saturating_add_u128" =>
    bin (fun a b => jsNat (U128.saturatingAddU128 a b)) (fun x y => jU (x.saturatingAddU128 (U128Bpf.new y)))
  | "saturating_sub_u128" =>
    bin (fun a b => jsNat (U128.saturatingSubU128 a b)) (fun x y => jU (x.saturatingSubU128 (U128Bpf.new y)))
  | "wrapping_add" => bin (fun a b => jsNat (U128.wrappingAdd a b)) (fun x y => jU (x.wrappingAdd y))
  | "max" => bin (fun a b => jsNat (U128.max a b)) (fun x y => jU (x.max (U128Bpf.new y)))
  | "min" => bin (fun a b => jsNat (U128.min a b)) (fun x y => jU (x.min (U128Bpf.new y)))
  | "cmp" => bin (fun a b => ordJ (U128.cmp a b)) (fun x y => ordJ (x.cmp (U128Bpf.new y)))
  | "partial_cmp" =>
    bin (fun a b => optJ ordJ (U128.partialCmp a b)) (fun x y => optJ ordJ (x.partialCmp (U128Bpf.new y)))
  | "eq" => bin (fun a b => .bool (U128.eq a b)) (fun x y => .bool (x.eq (U128Bpf.new y)))
  | "consts" =>
    pure (some (okO (Json.mkObj [("ZERO", jsNat U128.ZERO), ("MAX", jsNat U128.MAX)]),
      okO (Json.mkObj [("ZERO", jU U128Bpf.ZERO), ("MAX", jU U128Bpf.MAX)])))
  | "default" => pure (some (okO (jsNat U128.default), okO (jU U128Bpf.default)))
  | "fmt_debug" => un (fun a => .str (U128.debugFmt a)) (fun x => .str x.debugFmt)
  | "fmt_display" => un (fun a => .str (U128.displayFmt a)) (fun x => .str x.displayFmt)
  | "from_u128" => do let a ← v; pure (some (okO (jsNat (U128.fromU128 a)), okO (jU (U128Bpf.fromU128 (bvN a)))))
  | "from_u64" => do
    let a ← v; pure (some (okO (jsNat (U128.fromU64 a)), okO (jU (U128Bpf.fromU64 (BitVec.ofNat 64 a)))))
  | "new" => do let a ← v; pure (some (okO (jsNat (U128.new a)), okO (jU (U128Bpf.new (bvN a)))))
  | "set" => do
    let a ← s; let b ← v; pure (some (okO (jsNat (U128.set a b)), okO (jU ((bU a).set (bvN b)))))
  | "get" => un (jsNat ∘ U128.get) (fun x => jsNat x.get.toNat)
  | "into_u128" => un (jsNat ∘ U128.intoU128) (fun x => jsNat x.intoU128.toNat)
  | "is_zero" => un (.bool ∘ U128.isZero) (.bool ∘ U128Bpf.isZero)
  | _ => pure none

/-- The evaluator for a vector file name, if wired. -/
def evaluator (name : String) : Option (Json → D (Option (Outcome × Outcome))) :=
  let fn (pre : String) : String := ((name.drop pre.length).dropRight ".jsonl".length).toString
  if name.startsWith "percolator.I128." then
    let f := fn "percolator.I128."
    match evalI128 f .null with
    | .ok none => none
    | _ => some (evalI128 f)
  else if name.startsWith "percolator.U128." then
    let f := fn "percolator.U128."
    match evalU128 f .null with
    | .ok none => none
    | _ => some (evalU128 f)
  else none

/-- Check one vector file: `some (count, mismatches, first mismatch)` or `none` if the
    function is not wired. `MAX_ACCOUNTS` is read from the file's header (64 if absent). A vector mismatches if the meaning OR the representation differs
    (for the engine readers both members of the pair are the model). -/
def checkVectorFile (evaluatorFor : Nat → String → Option (Json → D (Option (Outcome × Outcome))))
    (path : System.FilePath) : IO (Option (Nat × Nat × String)) := do
  let name := path.fileName.getD ""
  let h ← IO.FS.Handle.mk path .read
  let header ← h.getLine
  let M : Nat := match (Json.parse header >>= fun j => fnat j "max_accounts") with
    | .ok m => m
    | .error _ => MAX_ACCOUNTS_TEST
  let some ev := evaluatorFor M name | pure none
  let mut cnt := 0
  let mut bad := 0
  let mut first := ""
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    cnt := cnt + 1
    let res : D (String × Bool) := do
      let j ← Json.parse line
      let inp ← jget j "in"
      let out ← decodeOutcome (← jget j "out")
      match ← ev inp with
      | none => throw "not wired"
      | some (m, l) =>
        let ok := m.same out && l.same out
        pure (s!"in {inp.compress} rust {out.render} meaning {m.render} limbs {l.render}", ok)
    match res with
    | .ok (_, true) => pure ()
    | .ok (msg, false) =>
      bad := bad + 1
      if first.isEmpty then first := msg
    | .error e =>
      bad := bad + 1
      if first.isEmpty then first := s!"decode error {e}: {line.trimAsciiEnd}"
  pure (some (cnt, bad, first))

end ColadaEngine.DiffPercolator
