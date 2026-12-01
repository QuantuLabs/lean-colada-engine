/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Aeneas.Std.Array
public import Spec.SessionM
public import Spec.SessionOrder

/-!
# Interface of the extracted session checks of `session.rs`

Interface of the extracted session checks of `session.rs`, programs/engine at commit 8f7606dd:
the confidence and legitimacy scores, the long-lived limits, the 128-bit counter, the two byte
orders and the lane and market-scope checks.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Session

/-- `ColadaError::Overflow`, read through `EngineError::Custom`. -/
def OVERFLOW : Nat := 12
/-- `ColadaError::TradingSessionScopeExceeded`, read through `EngineError::Custom`. -/
def SCOPE_EXCEEDED : Nat := 63
/-- `ColadaError::TradingSessionLaneTopologyInvalid`, read through `EngineError::Custom`. -/
def LANE_TOPOLOGY_INVALID : Nat := 66
/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The 32 byte values of a key. -/
def bytes (a : Array Std.U8 32#usize) : List Nat := a.val.map (·.val)

/-- Lane `i` of the 4 (zero bytes past the end). -/
def lane (lanes : Array (Array Std.U8 32#usize) 4#usize) (i : Nat) : Array Std.U8 32#usize :=
  lanes.val.getD i (Array.repeat 32#usize 0#u8)

/-- What `validate_lane_address_order` (session.rs:218-236) asks of lane `i`: below the count,
    non-zero and, after the first, strictly above the previous lane; from the count on, zero. -/
def laneCond (lanes : Array (Array Std.U8 32#usize) 4#usize) (count i : Nat) : Bool :=
  if i < count then
    !decide ((lane lanes i).val = List.replicate 32 0#u8) &&
      (i == 0 || RealSpec.SessionOrder.lexLt false
          (bytes (lane lanes (i - 1))) (bytes (lane lanes i)))
  else decide ((lane lanes i).val = List.replicate 32 0#u8)

/-- Every lane from `i` to 3 meets `laneCond`. -/
def lanesFrom (lanes : Array (Array Std.U8 32#usize) 4#usize) (count i : Nat) : Bool :=
  (List.range' i (4 - i)).all (laneCond lanes count)

/-- Market `i` of the 4 (zero bytes past the end). -/
def market (ms : Array (Array Std.U8 32#usize) 4#usize) (i : Nat) : Array Std.U8 32#usize :=
  ms.val.getD i (Array.repeat 32#usize 0#u8)

/-- Incarnation `i` of the 4 (0 past the end). -/
def inc (incs : Array Std.U64 4#usize) (i : Nat) : Std.U64 := incs.val.getD i 0#u64

/-- What `validate_market_scope_entries` (session.rs:115-140) asks of pair `i`: below the count,
    a non-zero market and, after the first, a (market, incarnation) pair strictly above the
    previous one; from the count on, a zero market with incarnation 0. -/
def marketCond (ms : Array (Array Std.U8 32#usize) 4#usize) (incs : Array Std.U64 4#usize)
    (count i : Nat) : Bool :=
  if i < count then
    !decide ((market ms i).val = List.replicate 32 0#u8) &&
      (i == 0 || RealSpec.SessionOrder.lexLt (decide ((inc incs (i - 1)).val < (inc incs i).val))
        (bytes (market ms (i - 1))) (bytes (market ms i)))
  else decide ((market ms i).val = List.replicate 32 0#u8) && decide (inc incs i = 0#u64)

/-- Every pair from `i` to 3 meets `marketCond`. -/
def marketsFrom (ms : Array (Array Std.U8 32#usize) 4#usize) (incs : Array Std.U64 4#usize)
    (count i : Nat) : Bool :=
  (List.range' i (4 - i)).all (marketCond ms incs count)

/-- The extracted functions, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  legit_confidence_bps : Array Std.I64 8#usize → Result (core.result.Result Std.U16 E)
  legit_score_bps : Array Std.I64 8#usize → Result (core.result.Result Std.U16 E)
  zero_pubkey : Result (Array Std.U8 32#usize)
  validate_long_lived_limits : Std.U64 → Std.U32 → Std.U16 → Std.U64 → Std.U64 → Std.U64 →
    Std.U64 → Std.U16 → Result (core.result.Result Unit E)
  add_u128 : Array Std.U8 16#usize → Std.U128 →
    Result ((core.result.Result Unit E) × Array Std.U8 16#usize)
  pubkey_bytes_lt : Array Std.U8 32#usize → Array Std.U8 32#usize → Result Bool
  market_tuple_lt : Array Std.U8 32#usize → Std.U64 → Array Std.U8 32#usize → Std.U64 → Result Bool
  validate_lane_address_order : Array (Array Std.U8 32#usize) 4#usize → Std.U16 →
    Result (core.result.Result Unit E)
  validate_market_scope_entries : Array (Array Std.U8 32#usize) 4#usize → Array Std.U64 4#usize →
    Std.U16 → Result (core.result.Result Unit E)

/-- On every input, each function returns (never panics or fails) what its specification says
    (`Spec/SessionM.lean`, `Spec/SessionOrder.lean` and the readings above). `metrics[k]` is the
    `k`-th `i64` of the 8 metrics; the 16-byte counter of `add_u128` is read little-endian by
    `core.num.U128.from_le_bytes` of the Aeneas library. -/
structure Refines (m : Model) : Prop where
  legit_confidence_bps : ∀ metrics : Array Std.I64 8#usize,
    Interface.Refines m.code (m.legit_confidence_bps metrics) (·.val)
      (if RealSpec.SessionM.underReview (metrics.val[7]!).bv.toNat then .ok 0
       else if (metrics.val[0]!).val < 0 ∨ (metrics.val[1]!).val < 0
           then .error INVALID_ACCOUNT_DATA
       else .ok (RealSpec.SessionM.confidence (metrics.val[0]!).val.toNat
         (metrics.val[1]!).val.toNat))
  legit_score_bps : ∀ metrics : Array Std.I64 8#usize,
    Interface.Refines m.code (m.legit_score_bps metrics) (·.val)
      (if RealSpec.SessionM.underReview (metrics.val[7]!).bv.toNat then .ok 0
       else if (metrics.val[0]!).val < 0 ∨ (metrics.val[1]!).val < 0
           then .error INVALID_ACCOUNT_DATA
       else if (metrics.val[0]!).val = 0 ∨ (metrics.val[1]!).val = 0 then .ok 0
       else if (metrics.val[2]!).val < 0 ∨ (metrics.val[3]!).val < 0 ∨ (metrics.val[5]!).val < 0 ∨
           (metrics.val[6]!).val < 0 then .error INVALID_ACCOUNT_DATA
       else .ok (RealSpec.SessionM.score (metrics.val[1]!).val.toNat (metrics.val[2]!).val.toNat
         (metrics.val[3]!).val.toNat (metrics.val[4]!).val (metrics.val[5]!).val.toNat
         (metrics.val[6]!).val.toNat))
  zero_pubkey : ∃ a, m.zero_pubkey = ok a ∧ a.val = List.replicate 32 0#u8
  validate_long_lived_limits : ∀ (scope : Std.U64) (lev : Std.U32) (orders : Std.U16)
    (posN cumN loss window : Std.U64) (actions : Std.U16),
    Interface.Refines m.code (m.validate_long_lived_limits scope lev orders posN cumN loss window
        actions) (fun _ => ())
      (if RealSpec.SessionM.limitsOk scope.val lev.val orders.val posN.val cumN.val loss.val
          window.val actions.val then .ok () else .error SCOPE_EXCEEDED)
  add_u128 : ∀ (t : Array Std.U8 16#usize) (d : Std.U128),
    ∃ r t', m.add_u128 t d = ok (r, t') ∧
      (if (core.num.U128.from_le_bytes t).val + d.val ≤ U128.max then
        r = .Ok () ∧
          (core.num.U128.from_le_bytes t').val = (core.num.U128.from_le_bytes t).val + d.val
      else (∃ e, r = .Err e ∧ m.code e = OVERFLOW) ∧ t' = t)
  pubkey_bytes_lt : ∀ l r : Array Std.U8 32#usize,
    m.pubkey_bytes_lt l r = ok (RealSpec.SessionOrder.lexLt false (bytes l) (bytes r))
  market_tuple_lt : ∀ (lm : Array Std.U8 32#usize) (li : Std.U64) (rm : Array Std.U8 32#usize)
    (ri : Std.U64),
    m.market_tuple_lt lm li rm ri =
      ok (RealSpec.SessionOrder.lexLt (decide (li.val < ri.val)) (bytes lm) (bytes rm))
  validate_lane_address_order : ∀ (lanes : Array (Array Std.U8 32#usize) 4#usize) (c : Std.U16),
    Interface.Refines m.code (m.validate_lane_address_order lanes c) (fun _ => ())
      (if lanesFrom lanes c.val 0 then .ok () else .error LANE_TOPOLOGY_INVALID)
  validate_market_scope_entries : ∀ (ms : Array (Array Std.U8 32#usize) 4#usize)
    (incs : Array Std.U64 4#usize) (c : Std.U16),
    Interface.Refines m.code (m.validate_market_scope_entries ms incs c) (fun _ => ())
      (if 0 < c.val ∧ c.val ≤ 4 ∧ marketsFrom ms incs c.val 0 = true then .ok ()
       else .error LANE_TOPOLOGY_INVALID)

end Interface.Session
