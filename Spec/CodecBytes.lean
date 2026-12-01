/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of the bytes of the account records, for their codecs

Bytes of the engine's account records, for the specifications of their codecs (`Spec/*Codec.lean`):
a byte is a natural number below 256; `le n v` is the `n` little-endian bytes of `v`, first byte
least significant; `leValue` is the value of a byte list read that way; `seg b off n` is the `n`
bytes of `b` from offset `off`; `zeros n` is `n` zero bytes. Plain Lean; nothing here is extracted.

A hand-written model: `Interface.CodecVals` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace Spec.CodecBytes

/-- The little-endian value of a byte list: the first byte is the least significant. -/
def leValue : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-- The `n` little-endian bytes of `v` (of `v % 256 ^ n`). -/
def le : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: le n (v / 256)

/-- The `n` bytes of `b` from offset `off` (fewer when `b` ends before). -/
def seg (b : List Nat) (off n : Nat) : List Nat := (b.drop off).take n

/-- `n` zero bytes. -/
def zeros (n : Nat) : List Nat := List.replicate n 0

/-- Every element of `l` is a byte. -/
def Bytes (l : List Nat) : Prop := ∀ x ∈ l, x < 256

/-- `k` is a 32-byte key: 32 bytes. -/
def Key (k : List Nat) : Prop := k.length = 32 ∧ Bytes k

theorem le_length : ∀ n v, (le n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [le, le_length n]

theorem le_bytes : ∀ n v, Bytes (le n v)
  | 0, _ => by simp [Bytes, le]
  | n + 1, v => by
    intro x hx
    simp only [le, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by decide)
    · exact le_bytes n _ x hx

/-- The value of the `n` little-endian bytes of `v < 256 ^ n` is `v`. -/
theorem leValue_le : ∀ n v, v < 256 ^ n → leValue (le n v) = v
  | 0, v, h => by simp at h; simp [le, leValue, h]
  | n + 1, v, h => by
    have hd : v / 256 < 256 ^ n := by
      rw [Nat.pow_succ] at h
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 h
    simp only [le, leValue, leValue_le n _ hd]
    omega

/-- The `n` little-endian bytes of the value of `n` bytes are these bytes. -/
theorem le_leValue : ∀ l : List Nat, Bytes l → le l.length (leValue l) = l
  | [], _ => rfl
  | b :: bs, h => by
    have hb : b < 256 := h b (by simp)
    have hbs : Bytes bs := fun x hx => h x (by simp [hx])
    simp only [List.length_cons, le, leValue]
    have h1 : (b + 256 * leValue bs) % 256 = b := by omega
    have h2 : (b + 256 * leValue bs) / 256 = leValue bs := by omega
    rw [h1, h2, le_leValue bs hbs]

theorem leValue_lt : ∀ l : List Nat, Bytes l → leValue l < 256 ^ l.length
  | [], _ => by simp [leValue]
  | b :: bs, h => by
    have hb : b < 256 := h b (by simp)
    have ih := leValue_lt bs (fun x hx => h x (by simp [hx]))
    simp only [leValue, List.length_cons, Nat.pow_succ]
    have : leValue bs + 1 ≤ 256 ^ bs.length := ih
    omega

theorem zeros_length (n : Nat) : (zeros n).length = n := by simp [zeros]

theorem zeros_bytes (n : Nat) : Bytes (zeros n) := by
  intro x hx
  simp only [zeros, List.mem_replicate] at hx
  omega

theorem seg_length (b : List Nat) (off n : Nat) (h : off + n ≤ b.length) :
    (seg b off n).length = n := by
  simp [seg]; omega

theorem seg_bytes (b : List Nat) (off n : Nat) (h : Bytes b) : Bytes (seg b off n) :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-- Two consecutive segments make one. -/
theorem seg_append_seg (b : List Nat) (a n c m : Nat) (hc : c = a + n) :
    seg b a n ++ seg b c m = seg b a (n + m) := by
  subst hc
  simp only [seg, List.take_add, List.drop_drop]

/-- Two consecutive segments make one, in front of a list. -/
theorem seg_append_seg' (b : List Nat) (a n c m : Nat) (l : List Nat) (hc : c = a + n) :
    seg b a n ++ (seg b c m ++ l) = seg b a (n + m) ++ l := by
  rw [← List.append_assoc, seg_append_seg b a n c m hc]

theorem seg_all (b : List Nat) (n : Nat) (h : b.length = n) : seg b 0 n = b := by
  subst h; simp [seg]

/-- A segment inside the first part of a concatenation. -/
theorem seg_append_left (a b : List Nat) (off n : Nat) (h : off + n ≤ a.length) :
    seg (a ++ b) off n = seg a off n := by
  simp only [seg, List.drop_append]
  rw [List.take_append_of_le_length (by simp; omega)]

/-- A segment inside the second part of a concatenation. -/
theorem seg_append_right (a b : List Nat) (off n : Nat) (h : a.length ≤ off) :
    seg (a ++ b) off n = seg b (off - a.length) n := by
  simp only [seg, List.drop_append, List.drop_eq_nil_of_le (show a.length ≤ off by omega),
    List.nil_append]

/-- The whole of a list from offset 0. -/
theorem seg_self (a : List Nat) (n : Nat) (h : a.length = n) : seg a 0 n = a := seg_all a n h

/-- The two bytes at `a`. -/
theorem seg_two (b : List Nat) (a : Nat) (h : a + 2 ≤ b.length) :
    seg b a 2 = [b.getD a 0, b.getD (a + 1) 0] := by
  apply List.ext_getElem
  · simp [seg]; omega
  · intro i h1 h2
    have hi : i < 2 := by simp [seg] at h1; omega
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp [seg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < b.length by omega)]
    · simp [seg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (show a + 1 < b.length by omega)]

end Spec.CodecBytes
