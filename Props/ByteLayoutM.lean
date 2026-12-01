/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.ByteLayoutM

/-!
# Properties of the byte lists of `Spec/ByteLayoutM.lean`

Properties of the byte lists of `Spec/ByteLayoutM.lean`: the little-endian bytes of a number read
back as the number, a list of byte values written back from its value, the ranges of a
concatenation, and the write of a range in place. Plain Lean, no extracted code.

Rust source: `state/accounts.rs` under `programs/engine/src`, as `Spec.ByteLayoutM` gives it.
-/

@[expose] public section

namespace Props.ByteLayoutM
open Spec.ByteLayoutM

@[simp] theorem le_length (n v : Nat) : (le n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [le, ih]

theorem le_bytes (n v : Nat) : Bytes (le n v) := by
  induction n generalizing v with
  | zero => intro x hx; simp [le] at hx
  | succ n ih =>
    intro x hx
    simp only [le, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ x hx

theorem leValue_le (n v : Nat) (h : v < 256 ^ n) : leValue (le n v) = v := by
  induction n generalizing v with
  | zero => simp [le, leValue] at *; omega
  | succ n ih =>
    simp only [le, leValue]
    have h1 : v / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at h; exact h
    rw [ih (v / 256) h1]
    omega

theorem leValue_lt (l : List Nat) (h : Bytes l) : leValue l < 256 ^ l.length := by
  induction l with
  | nil => simp [leValue]
  | cons b bs ih =>
    have hb : b < 256 := h b (List.mem_cons_self ..)
    have hv := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [leValue, List.length_cons, Nat.pow_succ]
    have : 256 * leValue bs + 256 ≤ 256 * 256 ^ bs.length := by
      have := Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt hv); simpa [Nat.mul_succ] using this
    rw [Nat.mul_comm (256 ^ bs.length)]; omega

theorem le_leValue (l : List Nat) (h : Bytes l) : le l.length (leValue l) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have hb : b < 256 := h b (List.mem_cons_self ..)
    have hbs : Bytes bs := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, le, leValue]
    have h1 : (b + 256 * leValue bs) % 256 = b := by omega
    have h2 : (b + 256 * leValue bs) / 256 = leValue bs := by omega
    rw [h1, h2, ih hbs]

/-- Two numbers below `256^n` with the same `n` little-endian bytes are equal. -/
theorem le_inj (n a b : Nat) (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) :
    a = b := by
  rw [← leValue_le n a ha, ← leValue_le n b hb, h]

theorem i64Of_lt (v : Nat) (h : v < 2 ^ 64) : -2 ^ 63 ≤ i64Of v ∧ i64Of v < 2 ^ 63 := by
  unfold i64Of; split <;> omega

theorem i64Bits_lt (x : Int) : i64Bits x < 2 ^ 64 := by
  unfold i64Bits; omega

theorem i64Of_bits (x : Int) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) : i64Of (i64Bits x) = x := by
  unfold i64Of i64Bits; split <;> omega

theorem i64Bits_of (v : Nat) (h : v < 2 ^ 64) : i64Bits (i64Of v) = v := by
  unfold i64Of i64Bits; split <;> omega

/-! ## Ranges -/

theorem bytes_length (b : List Nat) (i j : Nat) (h : j ≤ b.length) :
    (bytes b i j).length = j - i := by
  unfold bytes; simp; omega

theorem bytes_append_left (A R : List Nat) (i j : Nat) (h : j ≤ A.length) :
    bytes (A ++ R) i j = bytes A i j := by
  unfold bytes
  rcases Nat.lt_or_ge j i with hij | hij
  · rw [show j - i = 0 by omega]; simp
  · rw [List.drop_append_of_le_length (by omega)]
    rw [List.take_append_of_le_length (by simp; omega)]

theorem bytes_append_right (A R : List Nat) (i j : Nat) (h : A.length ≤ i) :
    bytes (A ++ R) i j = bytes R (i - A.length) (j - A.length) := by
  unfold bytes
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  rw [show j - A.length - (i - A.length) = j - i by omega]

theorem bytes_prefix (A R : List Nat) (n : Nat) (h : A.length = n) : bytes (A ++ R) 0 n = A := by
  unfold bytes; subst h; simp

theorem bytes_all (b : List Nat) : bytes b 0 b.length = b := by
  unfold bytes; simp

theorem bytes_append_bytes (b : List Nat) (i j k : Nat) (h1 : i ≤ j) (h2 : j ≤ k) :
    bytes b i j ++ bytes b j k = bytes b i k := by
  unfold bytes
  have : k - i = (j - i) + (k - j) := by omega
  rw [this, List.take_add, List.drop_drop]
  congr 3; omega

theorem bytes_single (b : List Nat) (i : Nat) (h : i < b.length) : bytes b i
    (i + 1) = [byte b i] := by
  unfold bytes byte
  rw [show i + 1 - i = 1 by omega, List.getD_eq_getElem?_getD, List.take_one, List.head?_drop,
    List.getElem?_eq_getElem h]
  rfl

theorem byte_append_left (A R : List Nat) (i : Nat) (h : i < A.length) :
    byte (A ++ R) i = byte A i := by
  unfold byte
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem byte_append_right (A R : List Nat) (i : Nat) (h : A.length ≤ i) :
    byte (A ++ R) i = byte R (i - A.length) := by
  unfold byte
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem bytes_bytes (b : List Nat) (i j : Nat) (h : Bytes b) : Bytes (bytes b i j) := by
  intro x hx
  unfold bytes at hx
  exact h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem byte_lt (b : List Nat) (i : Nat) (h : Bytes b) : byte b i < 256 := by
  unfold byte
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i b.length with hi | hi
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none hi]; decide

theorem Bytes_nil : Bytes [] := fun _ h => by cases h

theorem Bytes_cons {a : Nat} {l : List Nat} (ha : a < 256) (hl : Bytes l) : Bytes (a :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · rw [h]; exact ha
  · exact hl x h

theorem Bytes_append {A B : List Nat} (ha : Bytes A) (hb : Bytes B) : Bytes (A ++ B) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

/-! ## Writes in place -/

theorem bytes_self (A : List Nat) (n : Nat) (h : A.length = n) : bytes A 0 n = A := by
  subst h; exact bytes_all A

theorem p64 : (2 : Nat) ^ 64 = 256 ^ 8 := by decide
theorem p32 : (2 : Nat) ^ 32 = 256 ^ 4 := by decide
theorem p16 : (2 : Nat) ^ 16 = 256 ^ 2 := by decide

/-- A range of `n` byte values is the little-endian bytes of its value. -/
theorem le_leValue_bytes (b : List Nat) (i j n : Nat) (h : j ≤ b.length) (hn : j - i = n)
    (hb : Bytes b) : le n (leValue (bytes b i j)) = bytes b i j := by
  have hl : (bytes b i j).length = n := by rw [bytes_length b i j h, hn]
  have e := le_leValue _ (bytes_bytes b i j hb)
  rw [hl] at e
  exact e

theorem leValue_bytes_lt (b : List Nat) (i j n : Nat) (h : j ≤ b.length) (hn : j - i = n)
    (hb : Bytes b) : leValue (bytes b i j) < 256 ^ n := by
  have hl : (bytes b i j).length = n := by rw [bytes_length b i j h, hn]
  rw [← hl]; exact leValue_lt _ (bytes_bytes b i j hb)

/-- A list of `n` zeros. -/
theorem eq_zeros (l : List Nat) (n : Nat) (hl : l.length = n) (hz : ∀ x ∈ l, x = 0) :
    l = List.replicate n 0 := by
  subst hl; exact List.eq_replicate_iff.mpr ⟨rfl, hz⟩

theorem write_append_right (A R V : List Nat) (i : Nat) (h : A.length ≤ i) :
    write (A ++ R) i V = A ++ write R (i - A.length) V := by
  unfold write
  rw [List.take_append, List.take_of_length_le (by omega), List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append,
    show i + V.length - A.length = i - A.length + V.length by omega]
  simp [List.append_assoc]

theorem write_append_left (A R V : List Nat) (i : Nat) (h : i + V.length ≤ A.length) :
    write (A ++ R) i V = write A i V ++ R := by
  unfold write
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  simp [List.append_assoc]

theorem write_head (X Q V : List Nat) (h : X.length = V.length) : write (X ++ Q) 0 V = V ++ Q := by
  unfold write
  rw [Nat.zero_add, ← h, List.drop_left]
  simp

theorem write_length (b : List Nat) (i : Nat) (v : List Nat) (h : i + v.length ≤ b.length) :
    (write b i v).length = b.length := by
  unfold write; simp; omega

/-- A write of `v` at `i` changes the bytes `i..i+|v|` to `v`. -/
theorem bytes_write_same (b : List Nat) (i : Nat) (v : List Nat) (h : i + v.length ≤ b.length) :
    bytes (write b i v) i (i + v.length) = v := by
  unfold write
  rw [List.append_assoc, bytes_append_right _ _ _ _ (by simp; omega)]
  have : (b.take i).length = i := by simp; omega
  rw [this, Nat.sub_self, show i + v.length - i = v.length by omega]
  exact bytes_prefix _ _ _ rfl

/-- A write of `v` at `i` keeps the bytes of a range before `i`. -/
theorem bytes_write_before (b : List Nat) (i : Nat) (v : List Nat) (j k : Nat) (hk : k ≤ i)
    (h : i + v.length ≤ b.length) : bytes (write b i v) j k = bytes b j k := by
  unfold write
  rw [List.append_assoc, bytes_append_left _ _ _ _ (by simp; omega)]
  unfold bytes
  rw [List.drop_take, List.take_take]
  congr 1; omega

/-- A write of `v` at `i` keeps the bytes of a range after `i + |v|`. -/
theorem bytes_write_after (b : List Nat) (i : Nat) (v : List Nat) (j k : Nat)
    (hj : i + v.length ≤ j) (h : i + v.length ≤ b.length) :
    bytes (write b i v) j k = bytes b j k := by
  unfold write
  have h1 : (b.take i ++ v).length = i + v.length := by simp; omega
  rw [bytes_append_right _ _ _ _ (by omega), h1]
  unfold bytes
  rw [List.drop_drop, show i + v.length + (j - (i + v.length)) = j by omega,
    show k - (i + v.length) - (j - (i + v.length)) = k - j by omega]

theorem byte_write_before (b : List Nat) (i : Nat) (v : List Nat) (j : Nat) (hj : j < i)
    (h : i + v.length ≤ b.length) : byte (write b i v) j = byte b j := by
  unfold write
  rw [List.append_assoc, byte_append_left _ _ _ (by simp; omega)]
  unfold byte
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj]

theorem byte_write_after (b : List Nat) (i : Nat) (v : List Nat) (j : Nat) (hj : i + v.length ≤ j)
    (h : i + v.length ≤ b.length) : byte (write b i v) j = byte b j := by
  unfold write
  have h1 : (b.take i ++ v).length = i + v.length := by simp; omega
  rw [byte_append_right _ _ _ (by omega), h1]
  unfold byte
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show i + v.length + (j - (i + v.length)) = j by omega]

theorem write_bytes (b : List Nat) (i : Nat) (v : List Nat) (hb : Bytes b) (hv : Bytes v) :
    Bytes (write b i v) := by
  intro x hx
  unfold write at hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact hb x (List.mem_of_mem_take hx)
  · exact hv x hx
  · exact hb x (List.mem_of_mem_drop hx)

end Props.ByteLayoutM
