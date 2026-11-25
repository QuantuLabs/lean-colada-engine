/-
  Occupancy bitmap of the slab (`colada.rs:835–893`).
  Slot `idx` lives in word `idx >> 6`, bit `idx & 63`. Array reads use `getD` (a Rust
  out-of-bounds index would panic; under `RiskEngine.WF` with `idx < MAX_ACCOUNTS` it cannot
  happen) and array writes use `setIfInBounds`.
-/
import ColadaEngine.Percolator.Types

namespace ColadaEngine.Percolator

/-- `colada.rs:835` `is_used`: whether slot `idx` holds an account (`false` beyond the slab). -/
def is_used (M : Nat) (e : RiskEngine) (idx : Nat) : Bool :=
  if idx ≥ M then false
  else
    let w := idx >>> 6
    let b := idx &&& 63
    ((e.used.getD w 0 >>> b) &&& 1) == 1

/-- `colada.rs:844` `set_used`: mark slot `idx` occupied. -/
def set_used (e : RiskEngine) (idx : Nat) : RiskEngine :=
  let w := idx >>> 6
  let b := idx &&& 63
  { e with used := e.used.setIfInBounds w (e.used.getD w 0 ||| u64_bit b) }

/-- `colada.rs:850` `clear_used`: mark slot `idx` free. -/
def clear_used (e : RiskEngine) (idx : Nat) : RiskEngine :=
  let w := idx >>> 6
  let b := idx &&& 63
  { e with used := e.used.setIfInBounds w (e.used.getD w 0 &&& u64_not (u64_bit b)) }

/-- The set bits of one `u64` word, lowest first (the order of the Rust
    `trailing_zeros` / `w &= w - 1` loop). -/
def word_bits (w : Nat) : List Nat := (List.range 64).filter (fun b => (w % 2 ^ 64).testBit b)

/-- The slots visited by `for_each_used` / `for_each_used_mut` (`colada.rs:856`, `:871`), in
    visiting order: words in order, bits lowest first, indices `≥ MAX_ACCOUNTS` skipped. -/
def used_indices (M : Nat) (used : Array Nat) : List Nat :=
  (used.toList.zipIdx).flatMap fun (w, block) =>
    (word_bits w).filterMap fun b => if block * 64 + b < M then some (block * 64 + b) else none

/-- A literal transcription of the Rust word loop (`while w != 0 { bit = w.trailing_zeros();
    …; w &= w - 1 }`) for one word, used only to check `word_bits` on examples. -/
def word_bits_loop (w : Nat) : List Nat :=
  go 64 (w % 2 ^ 64)
where
  go : Nat → Nat → List Nat
    | 0, _ => []
    | fuel + 1, w => if w = 0 then [] else u64_trailing_zeros w :: go fuel (w &&& (w - 1))

example : word_bits 0 = [] := by decide
example : word_bits_loop 0b101100 = word_bits 0b101100 := by decide
example : word_bits_loop (2 ^ 63 + 1) = word_bits (2 ^ 63 + 1) := by decide
example : word_bits (2 ^ 63 + 1) = [0, 63] := by decide

/-- `colada.rs:871` `for_each_used`: fold `f` over the used slots in visiting order. -/
def for_each_used {σ : Type} (M : Nat) (e : RiskEngine) (f : Nat → Account → σ → σ) (s : σ) : σ :=
  (used_indices M e.used).foldl (fun s idx => f idx (e.accounts.getD idx default) s) s

/-- `colada.rs:856` `for_each_used_mut`: visit the used slots in order; `f` may rewrite the
    account and update caller state `σ` (the closure's captured variables). -/
def for_each_used_mut {σ : Type} (M : Nat) (e : RiskEngine)
    (f : Nat → Account → σ → Account × σ) (s : σ) : RiskEngine × σ :=
  (used_indices M e.used).foldl
    (fun (es : RiskEngine × σ) idx =>
      let (a', s') := f idx (es.1.accounts.getD idx default) es.2
      ({ es.1 with accounts := es.1.accounts.setIfInBounds idx a' }, s'))
    (e, s)

/-- `colada.rs:1037` `count_used`: number of used slots (`count += 1` on a `u64`; at most
    `MAX_ACCOUNTS`, so it never overflows). -/
def count_used (M : Nat) (e : RiskEngine) : Nat :=
  for_each_used M e (fun _ _ c => c + 1) 0

/-! ## Bit lemmas -/

theorem is_used_iff (M : Nat) (e : RiskEngine) (idx : Nat) :
    is_used M e idx = true ↔ idx < M ∧ (e.used.getD (idx / 64) 0).testBit (idx % 64) = true := by
  unfold is_used
  have h63 : idx &&& 63 = idx % 64 := Nat.and_two_pow_sub_one_eq_mod idx 6
  have h6 : idx >>> 6 = idx / 64 := Nat.shiftRight_eq_div_pow idx 6
  by_cases h : idx ≥ M
  · simp [h]; omega
  · simp only [h, ite_false, h63, h6]
    have key : ∀ x b : Nat, ((x >>> b) &&& 1 == 1) = x.testBit b := by
      intro x b
      rw [Nat.testBit, Nat.one_and_eq_mod_two, Nat.and_comm, Nat.one_and_eq_mod_two]
      cases Nat.mod_two_eq_zero_or_one (x >>> b) with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
    rw [key]; exact ⟨fun h' => ⟨by omega, h'⟩, fun h' => h'.2⟩

end ColadaEngine.Percolator
