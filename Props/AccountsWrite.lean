/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.AccountsWrite

/-!
# Properties of the specification of the account byte writers and checks

Properties of the specification of the account byte writers and checks
(`Spec/AccountsWrite.lean`): the length and value of `leBytes`, and a list of bytes as the
`leBytes` of its value; a written piece is read back at
its offset and leaves every other byte as it was; a sequence of writes keeps the length of the
output and writes every piece exactly when every piece fits; adjacent pieces are one piece, so
the pieces of `write_u192`, `encode_header` and `encode_prefix` are one piece each when they
fit; `signed` undoes `twos` on the numbers of each width.

Rust source: `state/accounts.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.AccountsWrite` gives it.
-/

@[expose] public section

namespace RealSpec.AccountsWrite

theorem leBytes_length (n x : Nat) : (leBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- The `n` bytes of `x` read little-endian are `x % 256 ^ n`. -/
theorem leValue_leBytes (n x : Nat) : leValue (leBytes n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [leBytes, leValue, Nat.mod_one]
  | succ n ih =>
    simp only [leBytes, leValue, ih]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

/-- Every byte of `leBytes` is below 256. -/
theorem leBytes_lt (n x : Nat) : ∀ b ∈ leBytes n x, b < 256 := by
  induction n generalizing x with
  | zero => simp [leBytes]
  | succ n ih =>
    intro b hb
    simp only [leBytes, List.mem_cons] at hb
    rcases hb with h | h
    · rw [h]; exact Nat.mod_lt _ (by decide)
    · exact ih _ b h

/-- A number below `256 ^ n` is the value of its `n` bytes. -/
theorem leValue_leBytes_of_lt {n x : Nat} (h : x < 256 ^ n) : leValue (leBytes n x) = x := by
  rw [leValue_leBytes, Nat.mod_eq_of_lt h]

/-- A list of bytes is the `leBytes` of its little-endian value. -/
theorem leBytes_leValue (l : List Nat) (h : ∀ b ∈ l, b < 256) :
    leBytes l.length (leValue l) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have hb : b < 256 := h b (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, leBytes, leValue]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hb, Nat.zero_add, ih']

theorem put_length {out w : List Nat} {off : Nat} (h : off + w.length ≤ out.length) :
    (put out off w).length = out.length := by
  simp only [put, List.length_append, List.length_take, List.length_drop]
  omega

/-- The bytes of `put out off w` before `off` are those of `out`. -/
theorem put_take {out w : List Nat} {off : Nat} (h : off + w.length ≤ out.length) :
    (put out off w).take off = out.take off := by
  have hl : (out.take off).length = off := by simp; omega
  simp only [put, List.append_assoc]
  rw [List.take_left' hl]

/-- The `w.length` bytes of `put out off w` at `off` are `w`. -/
theorem put_read {out w : List Nat} {off : Nat} (h : off + w.length ≤ out.length) :
    ((put out off w).drop off).take w.length = w := by
  have hl : (out.take off).length = off := by simp; omega
  simp only [put, List.append_assoc]
  rw [List.drop_left' hl, List.take_left' rfl]

/-- The bytes of `put out off w` after the piece are those of `out`. -/
theorem put_drop {out w : List Nat} {off : Nat} (h : off + w.length ≤ out.length) :
    (put out off w).drop (off + w.length) = out.drop (off + w.length) := by
  have hl : (out.take off ++ w).length = off + w.length := by simp; omega
  simp only [put]
  rw [List.drop_left' hl]

/-- A byte outside the piece is the byte of `out`. -/
theorem put_get_outside {out w : List Nat} {off : Nat} (h : off + w.length ≤ out.length)
    (i : Nat) (hi : i < off ∨ off + w.length ≤ i) : (put out off w)[i]? = out[i]? := by
  rcases hi with hi | hi
  · have h1 := congrArg (fun l => l[i]?) (put_take h)
    simp only [List.getElem?_take, hi, ↓reduceIte] at h1
    exact h1
  · have h1 := congrArg (fun l => l[i - (off + w.length)]?) (put_drop h)
    simp only [List.getElem?_drop] at h1
    rwa [Nat.add_sub_cancel' hi] at h1

/-- A sequence of writes keeps the length of the output. -/
theorem putAll_length (ps : List (Nat × List Nat)) (out : List Nat) :
    (putAll ps out).2.length = out.length := by
  induction ps generalizing out with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨o, w⟩ := p
    simp only [putAll]
    split
    · rename_i h; rw [ih, put_length h]
    · rfl

/-- A sequence of writes writes every piece exactly when every piece fits inside the output. -/
theorem putAll_ok_iff (ps : List (Nat × List Nat)) (out : List Nat) :
    (putAll ps out).1 = true ↔ ∀ p ∈ ps, p.1 + p.2.length ≤ out.length := by
  induction ps generalizing out with
  | nil => simp [putAll]
  | cons p ps ih =>
    obtain ⟨o, w⟩ := p
    simp only [putAll, List.mem_cons, forall_eq_or_imp]
    split
    · rename_i h; rw [ih, put_length h]; simp [h]
    · rename_i h; simp [h]

/-- One piece: written when it fits, else nothing is written. -/
theorem putAll_one (o : Nat) (w out : List Nat) :
    putAll [(o, w)] out = if o + w.length ≤ out.length
        then (true, put out o w) else (false, out) := by
  simp only [putAll]

/-- `signed` undoes `twos` on the numbers of 16 bits, and `twos` is below `2 ^ 16`. -/
theorem signed_twos16 (x : Int) (h0 : -2 ^ 15 ≤ x) (h1 : x < 2 ^ 15) :
    signed 16 (twos 16 x) = x ∧ twos 16 x < 2 ^ 16 := by
  have e1 : (2 : Int) ^ 15 = 32768 := by decide
  have e2 : (2 : Int) ^ 16 = 65536 := by decide
  have e3 : (2 : Nat) ^ 16 = 65536 := by decide
  unfold signed twos
  simp only [e1, e2, e3] at *
  constructor
  · split <;> omega
  · omega

/-- `signed` undoes `twos` on the numbers of 64 bits, and `twos` is below `2 ^ 64`. -/
theorem signed_twos64 (x : Int) (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) :
    signed 64 (twos 64 x) = x ∧ twos 64 x < 2 ^ 64 := by
  have e1 : (2 : Int) ^ 63 = 9223372036854775808 := by decide
  have e2 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  have e3 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  unfold signed twos
  simp only [e1, e2, e3] at *
  constructor
  · split <;> omega
  · omega

/-- `signed` undoes `twos` on the numbers of 128 bits, and `twos` is below `2 ^ 128`. -/
theorem signed_twos128 (x : Int) (h0 : -2 ^ 127 ≤ x) (h1 : x < 2 ^ 127) :
    signed 128 (twos 128 x) = x ∧ twos 128 x < 2 ^ 128 := by
  have e1 : (2 : Int) ^ 127 = 170141183460469231731687303715884105728 := by decide
  have e2 : (2 : Int) ^ 128 = 340282366920938463463374607431768211456 := by decide
  have e3 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := by decide
  unfold signed twos
  simp only [e1, e2, e3] at *
  constructor
  · split <;> omega
  · omega

/-- A piece written right after another one is the two pieces written as one. -/
theorem put_put_adj {X A B : List Nat} {o : Nat} (h : o + A.length + B.length ≤ X.length) :
    put (put X o A) (o + A.length) B = put X o (A ++ B) := by
  have hP : (X.take o ++ A).length = o + A.length := by simp; omega
  have hd : (X.take o ++ A ++ X.drop (o + A.length)).drop (o + A.length + B.length) =
      X.drop (o + A.length + B.length) := by
    rw [← hP, List.drop_length_add_append, hP, List.drop_drop]
  unfold put
  rw [List.take_left' hP, hd, List.length_append, List.append_assoc (X.take o) A B, Nat.add_assoc]

/-- Writing `A` at `o` and then `B` right after it writes `A ++ B` at `o`, when both fit. -/
theorem putAll_adj {o o' : Nat} {A B : List Nat} {ps : List (Nat × List Nat)} {X : List Nat}
    (ho : o' = o + A.length) (h : o + A.length + B.length ≤ X.length) :
    putAll ((o, A) :: (o', B) :: ps) X = putAll ((o, A ++ B) :: ps) X := by
  subst ho
  have h1 : o + A.length ≤ X.length := by omega
  have h2 : o + A.length + B.length ≤ (put X o A).length := by rw [put_length h1]; exact h
  have h3 : o + (A ++ B).length ≤ X.length := by rw [List.length_append]; omega
  simp only [putAll, h1, h2, h3, ↓reduceIte, put_put_adj h]

/-- On an output of at least 11 bytes, the pieces of `encode_header` all fit and put the magic, 1,
    the domain and the bump as one piece at 0. -/
theorem putAll_header {magic : List Nat} {d b : Nat} {X : List Nat} (hm : magic.length = 8)
    (h : 11 ≤ X.length) :
    putAll (headerPieces magic d b) X = (true, put X 0 (magic ++ [1] ++ [d] ++ [b])) := by
  have e1 : (8 : Nat) = 0 + magic.length := by omega
  have h1 : 0 + magic.length + [1].length ≤ X.length := by simp [hm]; omega
  have e2 : (9 : Nat) = 0 + (magic ++ [1]).length := by simp [hm]
  have h2 : 0 + (magic ++ [1]).length + [d].length ≤ X.length := by simp [hm]; omega
  have e3 : (10 : Nat) = 0 + (magic ++ [1] ++ [d]).length := by simp [hm]
  have h3 : 0 + (magic ++ [1] ++ [d]).length + [b].length ≤ X.length := by simp [hm]; omega
  have h4 : 0 + (magic ++ [1] ++ [d] ++ [b]).length ≤ X.length := by simp [hm]; omega
  unfold headerPieces
  rw [putAll_adj e1 h1, putAll_adj e2 h2, putAll_adj e3 h3, putAll_one, ite_eq_left h4]

/-- On an output of at least 120 bytes, the pieces of `encode_prefix` all fit and put the market,
    the 8 bytes of the incarnation, the descriptor and its hash as one piece at 16. -/
theorem putAll_prefix {market desc hash : List Nat} {inc : Nat} {X : List Nat}
    (h1 : market.length = 32) (h2 : desc.length = 32) (h3 : hash.length = 32)
    (h : 120 ≤ X.length) :
    putAll (prefixPieces market inc desc hash) X =
      (true, put X 16 (market ++ leBytes 8 inc ++ desc ++ hash)) := by
  have hl := leBytes_length 8 inc
  have e1 : (48 : Nat) = 16 + market.length := by omega
  have g1 : 16 + market.length + (leBytes 8 inc).length ≤ X.length := by omega
  have e2 : (56 : Nat) = 16 + (market ++ leBytes 8 inc).length := by simp [h1, hl]
  have g2 : 16 + (market ++ leBytes 8 inc).length + desc.length ≤ X.length := by
    simp [h1, h2, hl]; omega
  have e3 : (88 : Nat) = 16 + (market ++ leBytes 8 inc ++ desc).length := by simp [h1, h2, hl]
  have g3 : 16 + (market ++ leBytes 8 inc ++ desc).length + hash.length ≤ X.length := by
    simp [h1, h2, h3, hl]; omega
  have g4 : 16 + (market ++ leBytes 8 inc ++ desc ++ hash).length ≤ X.length := by
    simp [h1, h2, h3, hl]; omega
  unfold prefixPieces
  rw [putAll_adj e1 g1, putAll_adj e2 g2, putAll_adj e3 g3, putAll_one, ite_eq_left g4]

/-- When the 24 bytes at `off` are inside the output, the pieces of `write_u192` all fit and put
    the 8 bytes of each of the three limbs as one piece at `off`. -/
theorem putAll_limbs {a b c off : Nat} {X : List Nat} (h : off + 24 ≤ X.length) :
    putAll (limbPieces off [a, b, c]) X =
      (true, put X off (leBytes 8 a ++ leBytes 8 b ++ leBytes 8 c)) := by
  have la := leBytes_length 8 a
  have lb := leBytes_length 8 b
  have lc := leBytes_length 8 c
  have e : limbPieces off [a, b, c] =
      [(off, leBytes 8 a), (off + 8, leBytes 8 b), (off + 16, leBytes 8 c)] := by
    simp [limbPieces]
  have e1 : off + 8 = off + (leBytes 8 a).length := by omega
  have g1 : off + (leBytes 8 a).length + (leBytes 8 b).length ≤ X.length := by omega
  have e2 : off + 16 = off + (leBytes 8 a ++ leBytes 8 b).length := by simp [la, lb]
  have g2 : off + (leBytes 8 a ++ leBytes 8 b).length + (leBytes 8 c).length ≤ X.length := by
    simp [la, lb, lc]; omega
  have g3 : off + (leBytes 8 a ++ leBytes 8 b ++ leBytes 8 c).length ≤ X.length := by
    simp [la, lb, lc]; omega
  rw [e, putAll_adj e1 g1, putAll_adj e2 g2, putAll_one, ite_eq_left g3]

/-- The bytes `o + a` to `o + b` of `put out o w` are the bytes `a` to `b` of `w`. -/
theorem put_slice {out w : List Nat} {o a b : Nat} (h : o + w.length ≤ out.length) (hab : a ≤ b)
    (hb : b ≤ w.length) :
    ((put out o w).drop (o + a)).take (b - a) = (w.drop a).take (b - a) := by
  have hl : (out.take o).length = o := by simp; omega
  have e0 : (out.take o).drop (o + a) = [] := List.drop_of_length_le (by rw [hl]; omega)
  have e : (out.take o ++ w).drop (o + a) = w.drop a := by
    rw [List.drop_append, e0, List.nil_append, hl, Nat.add_sub_cancel_left]
  have h1 : o + a ≤ (out.take o ++ w).length := by simp; omega
  have h2 : b - a ≤ (w.drop a).length := by simp; omega
  unfold put
  rw [List.drop_append_of_le_length h1, e, List.take_append_of_le_length h2]

end RealSpec.AccountsWrite
