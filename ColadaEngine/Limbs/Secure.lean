/-
  The secure fill of `math.rs:582-627` written call for call on the limb mirror `Limbs.U256`.
  Rust types: `x`, `p` and the result are `u64` (`UInt64`); `ref_q32` is a `u128`, a `Nat`
  below `2 ^ 128` as in `Limbs.U256.fromU128`; `u128::from(p) << 32` is `p.toNat <<< 32`
  (below `2 ^ 96`, so the Rust shift never drops a bit).
  `ColadaEngine.Proofs.SecureRefines` proves both equal to `Spec/Secure.lean`.
-/
import ColadaEngine.Limbs.U256

namespace ColadaEngine.Limbs

open U256

/-- `U256::MAX`. -/
def U256MAX : U256 :=
  ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩

/-- `SECURE_ONE_Q32`. -/
def SECURE_ONE_Q32 : Nat := 2 ^ 32

/-- `Result::unwrap_or`. -/
def unwrapOr {α : Type} (r : Except MathError α) (d : α) : α :=
  match r with
  | .ok a => a
  | .error _ => d

/-- `math.rs:612` `checked_secure_fill`: the fill price of matcher price `x` quoted at oracle
price `p`, moved to the worse of the oracle and the reference `ref_q32`. -/
def checkedSecureFill (x p : UInt64) (refQ32 : Nat) (buy : Bool) : Except MathError UInt64 := do
  let pq := p.toNat <<< 32
  let s := fromU128 (if buy then max pq refQ32 else min pq refQ32)
  let pd := fromU64 (max p 1)
  let one := fromU128 SECURE_ONE_Q32
  let prod ← s.checkedMulU64 x
  if buy then
    let q ← prod.divCeilBounded pd
    let xq := if U256.compare q s == .gt then q else s
    let v ← xq.divCeilBounded one
    v.tryU64
  else
    let qr ← prod.divRemBounded pd
    let q := qr.1
    let xq := if U256.compare q s == .lt then q else s
    let vr ← xq.divRemBounded one
    let v ← vr.1.tryU64
    pure (max v 1)

/-- `math.rs:582` `secure_fill`: the same fill with every failure saturated. -/
def secureFill (x p : UInt64) (refQ32 : Nat) (buy : Bool) : UInt64 :=
  let pq := p.toNat <<< 32
  let s := fromU128 (if buy then max pq refQ32 else min pq refQ32)
  let pd := fromU64 (max p 1)
  let one := fromU128 SECURE_ONE_Q32
  match s.checkedMulU64 x with
  | .error _ => if buy then 0xFFFFFFFFFFFFFFFF else 1
  | .ok prod =>
    if buy then
      let q := unwrapOr (prod.divCeilBounded pd) U256MAX
      let xq := if U256.compare q s == .gt then q else s
      unwrapOr ((xq.divCeilBounded one).bind tryU64) 0xFFFFFFFFFFFFFFFF
    else
      let q := match prod.divRemBounded pd with
        | .ok (q, _) => q
        | .error _ => s
      let xq := if U256.compare q s == .lt then q else s
      let v := match xq.divRemBounded one with
        | .ok (q, _) => q.tryU64
        | .error _ => .ok 1
      max (unwrapOr v 0xFFFFFFFFFFFFFFFF) 1

end ColadaEngine.Limbs
