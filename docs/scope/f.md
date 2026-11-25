# Scope F: `percolator/src/i128.rs` (BPF-safe 128-bit integers)

Rust: `percolator/src/i128.rs` (928 lines) at colada-engine 5a45cbd. Lean:

* `ColadaEngine/Percolator/I128.lean`: the meaning of every item over `Int` / `Nat`
  (namespaces `I128`, `U128`): exact result, then checked (`none` out of range), clamped
  (saturating) or reduced modulo `2^128` (wrapping); `/` by zero is `RustPanic.divideByZero`.
* `ColadaEngine/Percolator/I128Limbs.lean`: both Rust representations, executable, method by
  method. `I128Bpf` / `U128Bpf` = `#[cfg(not(kani))]` `[u64; 2]` (`lo` = `self.0[0]`,
  `hi` = `self.0[1]`); `I128Kani` / `U128Kani` = `#[cfg(kani)]` newtypes. A primitive
  `i128` / `u128` is a `BitVec 128`; the primitive methods the wrappers call are in `Prim`,
  written as `core::num` implements or documents them (case splits, not clamps).
* `ColadaEngine/Percolator/Proofs/I128.lean`: for every method, deployed limbs = meaning,
  Kani newtype = meaning, deployed = Kani (`toKani`), plus the corollaries below.

Reading the table: "Lean" gives the meaning definition and the variant definition; every
row is executable. `X_spec` = the variant equals the meaning on every input; `agree_X` = the
deployed and Kani variants return the same value. Domain of the meaning: `I128` inputs in
`[I128.MIN, I128.MAX]`, `U128` inputs at most `U128.MAX` (the Rust types allow nothing else;
the limb and Kani theorems carry no hypothesis at all because they quantify over the bit
representations).

## Coverage (generated from `grep -nE "fn |const |struct |enum |trait "` over i128.rs)

147 items: 4 structs, 10 associated constants, 133 functions. No enum or trait is declared
in the file (it implements core traits only). Nothing skipped; no `#[cfg(test)]` code.

| Rust line | cfg | Rust item | Lean | theorems | status |
|---|---|---|---|---|---|
| 23 | kani | pub struct I128(i128); | `I128Kani` (structure) | `toKani_injective` (link to the deployed type) | proven |
| 27 | kani | `I128::ZERO` | `I128.ZERO`, `I128Kani.ZERO` | `I128Kani.toInt_consts`, `I128Bpf.agree_misc` | proven |
| 28 | kani | `I128::MIN` | `I128.MIN`, `I128Kani.MIN` | `I128Kani.toInt_consts`, `I128Bpf.agree_misc` | proven |
| 29 | kani | `I128::MAX` | `I128.MAX`, `I128Kani.MAX` | `I128Kani.toInt_consts`, `I128Bpf.agree_misc` | proven |
| 32 | kani | `I128::new` | `I128.new`, `I128Kani.new` | `I128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 37 | kani | `I128::get` | `I128.get`, `I128Kani.get` | `I128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 42 | kani | `I128::set` | `I128.set`, `I128Kani.set` | `I128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 47 | kani | `I128::checked_add` | `I128.checkedAdd`, `I128Kani.checkedAdd` | `I128Kani.checkedAdd_spec` | proven |
| 52 | kani | `I128::checked_sub` | `I128.checkedSub`, `I128Kani.checkedSub` | `I128Kani.checkedSub_spec` | proven |
| 57 | kani | `I128::checked_mul` | `I128.checkedMul`, `I128Kani.checkedMul` | `I128Kani.checkedMul_spec` | proven |
| 62 | kani | `I128::checked_div` | `I128.checkedDiv`, `I128Kani.checkedDiv` | `I128Kani.checkedDiv_spec` | proven |
| 67 | kani | `I128::saturating_add` | `I128.saturatingAdd`, `I128Kani.saturatingAdd` | `I128Kani.saturatingAdd_spec` | proven |
| 72 | kani | `I128::saturating_add_i128` | `I128.saturatingAddI128`, `I128Kani.saturatingAddI128` | `I128Kani.saturatingAddI128_spec` | proven |
| 77 | kani | `I128::saturating_sub` | `I128.saturatingSub`, `I128Kani.saturatingSub` | `I128Kani.saturatingSub_spec` | proven |
| 82 | kani | `I128::saturating_sub_i128` | `I128.saturatingSubI128`, `I128Kani.saturatingSubI128` | `I128Kani.saturatingSubI128_spec` | proven |
| 87 | kani | `I128::wrapping_add` | `I128.wrappingAdd`, `I128Kani.wrappingAdd` | `I128Kani.wrappingAdd_spec` | proven |
| 92 | kani | `I128::abs` | `I128.abs`, `I128Kani.abs` | `I128Kani.abs_spec` | proven |
| 97 | kani | `I128::unsigned_abs` | `I128.unsignedAbs`, `I128Kani.unsignedAbs` | `I128Kani.unsignedAbs_spec` | proven |
| 102 | kani | `I128::is_zero` | `I128.isZero`, `I128Kani.isZero` | `I128Kani.isZero_spec` | proven |
| 107 | kani | `I128::is_negative` | `I128.isNegative`, `I128Kani.isNegative` | `I128Kani.isNegative_spec` | proven |
| 112 | kani | `I128::is_positive` | `I128.isPositive`, `I128Kani.isPositive` | `I128Kani.isPositive_spec` | proven |
| 125 | kani | `Default for I128::default` | `I128.default`, `I128Kani.default` | `I128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 132 | kani | `core::fmt::Debug for I128::fmt` | `I128.debugFmt`, `I128Kani.debugFmt` | `I128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 139 | kani | `core::fmt::Display for I128::fmt` | `I128.displayFmt`, `I128Kani.displayFmt` | `I128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 146 | kani | `From<i128> for I128::from` | `I128.fromI128`, `I128Kani.fromI128` | `I128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 153 | kani | `From<i64> for I128::from` | `I128.fromI64`, `I128Kani.fromI64` | `I128Kani.fromI64_spec` | proven |
| 160 | kani | `From<I128> for i128::from` | `I128.intoI128`, `I128Kani.intoI128` | `I128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 167 | kani | `PartialOrd for I128::partial_cmp` | `I128.partialCmp`, `I128Kani.partialCmp` | `I128Kani.partialCmp_spec` | proven |
| 174 | kani | `Ord for I128::cmp` | `I128.cmp`, `I128Kani.cmp` | `I128Kani.cmp_spec` | proven |
| 182 | kani | `core::ops::Add<i128> for I128::add` | `I128.add`, `I128Kani.add` | `I128Kani.add_spec` | proven |
| 190 | kani | `core::ops::Add<I128> for I128::add` | `I128.addI128`, `I128Kani.addI128` | `I128Kani.addI128_spec` | proven |
| 198 | kani | `core::ops::Sub<i128> for I128::sub` | `I128.sub`, `I128Kani.sub` | `I128Kani.sub_spec` | proven |
| 206 | kani | `core::ops::Sub<I128> for I128::sub` | `I128.subI128`, `I128Kani.subI128` | `I128Kani.subI128_spec` | proven |
| 214 | kani | `core::ops::Neg for I128::neg` | `I128.neg`, `I128Kani.neg` | `I128Kani.neg_spec` | proven |
| 221 | kani | `core::ops::AddAssign<i128> for I128::add_assign` | `I128.addAssign`, `I128Kani.addAssign` | `I128Kani.addAssign_spec` | proven |
| 228 | kani | `core::ops::SubAssign<i128> for I128::sub_assign` | `I128.subAssign`, `I128Kani.subAssign` | `I128Kani.subAssign_spec` | proven |
| 239 | bpf | pub struct I128([u64; 2]); | `I128Bpf` (structure) | `I128Bpf.eq_iff_toInt_eq`, `I128Bpf.get_new`, `I128Bpf.new_get` | proven |
| 243 | bpf | `I128::ZERO` | `I128.ZERO`, `I128Bpf.ZERO` | `I128Bpf.toInt_ZERO` | proven |
| 244 | bpf | `I128::MIN` | `I128.MIN`, `I128Bpf.MIN` | `I128Bpf.toInt_MIN` | proven |
| 245 | bpf | `I128::MAX` | `I128.MAX`, `I128Bpf.MAX` | `I128Bpf.toInt_MAX` | proven |
| 248 | bpf | `I128::new` | `I128.new`, `I128Bpf.new` | `I128Bpf.get_new`, `I128Bpf.new_get`, `I128Bpf.toInt_new`, `I128Bpf.agree_misc` | proven |
| 253 | bpf | `I128::get` | `I128.get`, `I128Bpf.get` | `I128Bpf.get_new`, `I128Bpf.new_get` | proven |
| 259 | bpf | `I128::set` | `I128.set`, `I128Bpf.set` | `I128Bpf.toInt_set`, `I128Bpf.agree_misc` | proven |
| 265 | bpf | `I128::checked_add` | `I128.checkedAdd`, `I128Bpf.checkedAdd` | `I128Bpf.checkedAdd_spec`, `I128Bpf.agree_checkedAdd`, `I128Bpf.checkedAdd_eq_none_iff` | proven |
| 270 | bpf | `I128::checked_sub` | `I128.checkedSub`, `I128Bpf.checkedSub` | `I128Bpf.checkedSub_spec`, `I128Bpf.agree_checkedSub`, `I128Bpf.checkedSub_eq_none_iff` | proven |
| 275 | bpf | `I128::checked_mul` | `I128.checkedMul`, `I128Bpf.checkedMul` | `I128Bpf.checkedMul_spec`, `I128Bpf.agree_checkedMul`, `I128Bpf.checkedMul_eq_none_iff` | proven |
| 280 | bpf | `I128::checked_div` | `I128.checkedDiv`, `I128Bpf.checkedDiv` | `I128Bpf.checkedDiv_spec`, `I128Bpf.agree_checkedDiv`, `I128Bpf.checkedDiv_eq_none_iff` | proven |
| 285 | bpf | `I128::saturating_add` | `I128.saturatingAdd`, `I128Bpf.saturatingAdd` | `I128Bpf.saturatingAdd_spec`, `I128Bpf.agree_saturatingAdd`, `I128Bpf.saturatingAdd_cases` | proven |
| 290 | bpf | `I128::saturating_add_i128` | `I128.saturatingAddI128`, `I128Bpf.saturatingAddI128` | `I128Bpf.saturatingAddI128_spec`, `I128Bpf.agree_saturatingAddI128` | proven |
| 295 | bpf | `I128::saturating_sub` | `I128.saturatingSub`, `I128Bpf.saturatingSub` | `I128Bpf.saturatingSub_spec`, `I128Bpf.agree_saturatingSub`, `I128Bpf.saturatingSub_cases` | proven |
| 300 | bpf | `I128::saturating_sub_i128` | `I128.saturatingSubI128`, `I128Bpf.saturatingSubI128` | `I128Bpf.saturatingSubI128_spec`, `I128Bpf.agree_saturatingSubI128` | proven |
| 305 | bpf | `I128::wrapping_add` | `I128.wrappingAdd`, `I128Bpf.wrappingAdd` | `I128Bpf.wrappingAdd_spec`, `I128Bpf.agree_wrappingAdd` | proven |
| 310 | bpf | `I128::abs` | `I128.abs`, `I128Bpf.abs` | `I128Bpf.abs_spec`, `I128Bpf.agree_abs`, `I128Bpf.abs_MIN` | proven |
| 315 | bpf | `I128::unsigned_abs` | `I128.unsignedAbs`, `I128Bpf.unsignedAbs` | `I128Bpf.unsignedAbs_spec`, `I128Bpf.agree_unsignedAbs`, `I128Bpf.unsignedAbs_MIN` | proven |
| 320 | bpf | `I128::is_zero` | `I128.isZero`, `I128Bpf.isZero` | `I128Bpf.isZero_spec`, `I128Bpf.agree_isZero` | proven |
| 325 | bpf | `I128::is_negative` | `I128.isNegative`, `I128Bpf.isNegative` | `I128Bpf.isNegative_spec`, `I128Bpf.agree_isNegative` | proven |
| 330 | bpf | `I128::is_positive` | `I128.isPositive`, `I128Bpf.isPositive` | `I128Bpf.isPositive_spec`, `I128Bpf.agree_isPositive` | proven |
| 337 | bpf | `Default for I128::default` | `I128.default`, `I128Bpf.default` | `I128Bpf.default_spec`, `I128Bpf.agree_misc` | proven |
| 344 | bpf | `core::fmt::Debug for I128::fmt` | `I128.debugFmt`, `I128Bpf.debugFmt` | `I128Bpf.debugFmt_spec`, `I128Bpf.agree_misc` | proven |
| 351 | bpf | `core::fmt::Display for I128::fmt` | `I128.displayFmt`, `I128Bpf.displayFmt` | `I128Bpf.displayFmt_spec`, `I128Bpf.agree_misc` | proven |
| 358 | bpf | `From<i128> for I128::from` | `I128.fromI128`, `I128Bpf.fromI128` | `I128Bpf.fromI128_spec`, `I128Bpf.agree_misc` | proven |
| 365 | bpf | `From<i64> for I128::from` | `I128.fromI64`, `I128Bpf.fromI64` | `I128Bpf.fromI64_spec`, `I128Bpf.agree_misc` | proven |
| 372 | bpf | `From<I128> for i128::from` | `I128.intoI128`, `I128Bpf.intoI128` | `I128Bpf.intoI128_spec`, `I128Bpf.agree_misc` | proven |
| 379 | bpf | `PartialOrd for I128::partial_cmp` | `I128.partialCmp`, `I128Bpf.partialCmp` | `I128Bpf.partialCmp_spec` | proven |
| 386 | bpf | `Ord for I128::cmp` | `I128.cmp`, `I128Bpf.cmp` | `I128Bpf.cmp_spec`, `I128Bpf.agree_cmp`, `I128Bpf.cmp_eq_lt_iff` | proven |
| 397 | kani | pub struct U128(u128); | `U128Kani` (structure) | `toKani_injective` (link to the deployed type) | proven |
| 401 | kani | `U128::ZERO` | `U128.ZERO`, `U128Kani.ZERO` | `U128Kani.toNat_consts`, `U128Bpf.agree_misc` | proven |
| 402 | kani | `U128::MAX` | `U128.MAX`, `U128Kani.MAX` | `U128Kani.toNat_consts`, `U128Bpf.agree_misc` | proven |
| 405 | kani | `U128::new` | `U128.new`, `U128Kani.new` | `U128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 410 | kani | `U128::get` | `U128.get`, `U128Kani.get` | `U128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 415 | kani | `U128::set` | `U128.set`, `U128Kani.set` | `U128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 420 | kani | `U128::checked_add` | `U128.checkedAdd`, `U128Kani.checkedAdd` | `U128Kani.checkedAdd_spec` | proven |
| 425 | kani | `U128::checked_sub` | `U128.checkedSub`, `U128Kani.checkedSub` | `U128Kani.checkedSub_spec` | proven |
| 430 | kani | `U128::checked_mul` | `U128.checkedMul`, `U128Kani.checkedMul` | `U128Kani.checkedMul_spec` | proven |
| 435 | kani | `U128::checked_div` | `U128.checkedDiv`, `U128Kani.checkedDiv` | `U128Kani.checkedDiv_spec` | proven |
| 440 | kani | `U128::saturating_add` | `U128.saturatingAdd`, `U128Kani.saturatingAdd` | `U128Kani.saturatingAdd_spec` | proven |
| 445 | kani | `U128::saturating_add_u128` | `U128.saturatingAddU128`, `U128Kani.saturatingAddU128` | `U128Kani.saturatingAddU128_spec` | proven |
| 450 | kani | `U128::saturating_sub` | `U128.saturatingSub`, `U128Kani.saturatingSub` | `U128Kani.saturatingSub_spec` | proven |
| 455 | kani | `U128::saturating_sub_u128` | `U128.saturatingSubU128`, `U128Kani.saturatingSubU128` | `U128Kani.saturatingSubU128_spec` | proven |
| 460 | kani | `U128::saturating_mul` | `U128.saturatingMul`, `U128Kani.saturatingMul` | `U128Kani.saturatingMul_spec` | proven |
| 465 | kani | `U128::wrapping_add` | `U128.wrappingAdd`, `U128Kani.wrappingAdd` | `U128Kani.wrappingAdd_spec` | proven |
| 470 | kani | `U128::max` | `U128.max`, `U128Kani.max` | `U128Kani.max_spec` | proven |
| 479 | kani | `U128::min` | `U128.min`, `U128Kani.min` | `U128Kani.min_spec` | proven |
| 488 | kani | `U128::is_zero` | `U128.isZero`, `U128Kani.isZero` | `U128Kani.isZero_spec` | proven |
| 495 | kani | `Default for U128::default` | `U128.default`, `U128Kani.default` | `U128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 502 | kani | `core::fmt::Debug for U128::fmt` | `U128.debugFmt`, `U128Kani.debugFmt` | `U128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 509 | kani | `core::fmt::Display for U128::fmt` | `U128.displayFmt`, `U128Kani.displayFmt` | `U128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 516 | kani | `From<u128> for U128::from` | `U128.fromU128`, `U128Kani.fromU128` | `U128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 523 | kani | `From<u64> for U128::from` | `U128.fromU64`, `U128Kani.fromU64` | `U128Kani.fromU64_spec` | proven |
| 530 | kani | `From<U128> for u128::from` | `U128.intoU128`, `U128Kani.intoU128` | `U128Bpf.agree_misc`, (definitional: identity on the value) | proven |
| 537 | kani | `PartialOrd for U128::partial_cmp` | `U128.partialCmp`, `U128Kani.partialCmp` | `U128Kani.partialCmp_spec` | proven |
| 544 | kani | `Ord for U128::cmp` | `U128.cmp`, `U128Kani.cmp` | `U128Kani.cmp_spec` | proven |
| 552 | kani | `core::ops::Add<u128> for U128::add` | `U128.add`, `U128Kani.add` | `U128Kani.add_spec` | proven |
| 560 | kani | `core::ops::Add<U128> for U128::add` | `U128.addU128`, `U128Kani.addU128` | `U128Kani.addU128_spec` | proven |
| 568 | kani | `core::ops::Sub<u128> for U128::sub` | `U128.sub`, `U128Kani.sub` | `U128Kani.sub_spec` | proven |
| 576 | kani | `core::ops::Sub<U128> for U128::sub` | `U128.subU128`, `U128Kani.subU128` | `U128Kani.subU128_spec` | proven |
| 584 | kani | `core::ops::Mul<u128> for U128::mul` | `U128.mul`, `U128Kani.mul` | `U128Kani.mul_spec` | proven |
| 592 | kani | `core::ops::Mul<U128> for U128::mul` | `U128.mulU128`, `U128Kani.mulU128` | `U128Kani.mulU128_spec` | proven |
| 600 | kani | `core::ops::Div<u128> for U128::div` | `U128.div`, `U128Kani.div` | `U128Kani.div_spec` | proven |
| 608 | kani | `core::ops::Div<U128> for U128::div` | `U128.divU128`, `U128Kani.divU128` | `U128Kani.divU128_spec` | proven |
| 615 | kani | `core::ops::AddAssign<u128> for U128::add_assign` | `U128.addAssign`, `U128Kani.addAssign` | `U128Kani.addAssign_spec` | proven |
| 622 | kani | `core::ops::SubAssign<u128> for U128::sub_assign` | `U128.subAssign`, `U128Kani.subAssign` | `U128Kani.subAssign_spec` | proven |
| 635 | bpf | pub struct U128([u64; 2]); | `U128Bpf` (structure) | `U128Bpf.eq_iff_toNat_eq`, `U128Bpf.get_new`, `U128Bpf.new_get` | proven |
| 639 | bpf | `U128::ZERO` | `U128.ZERO`, `U128Bpf.ZERO` | `U128Bpf.toNat_ZERO` | proven |
| 640 | bpf | `U128::MAX` | `U128.MAX`, `U128Bpf.MAX` | `U128Bpf.toNat_MAX` | proven |
| 643 | bpf | `U128::new` | `U128.new`, `U128Bpf.new` | `U128Bpf.get_new`, `U128Bpf.new_get`, `U128Bpf.toNat_new`, `U128Kani.toNat_consts`, `U128Bpf.agree_misc` | proven |
| 648 | bpf | `U128::get` | `U128.get`, `U128Bpf.get` | `U128Bpf.get_new`, `U128Bpf.new_get` | proven |
| 653 | bpf | `U128::set` | `U128.set`, `U128Bpf.set` | `U128Bpf.toNat_set`, `U128Kani.toNat_consts`, `U128Bpf.agree_misc` | proven |
| 659 | bpf | `U128::checked_add` | `U128.checkedAdd`, `U128Bpf.checkedAdd` | `U128Bpf.checkedAdd_spec`, `U128Bpf.agree_checkedAdd`, `U128Bpf.checkedAdd_eq_none_iff` | proven |
| 664 | bpf | `U128::checked_sub` | `U128.checkedSub`, `U128Bpf.checkedSub` | `U128Bpf.checkedSub_spec`, `U128Bpf.agree_checkedSub`, `U128Bpf.checkedSub_eq_none_iff` | proven |
| 669 | bpf | `U128::checked_mul` | `U128.checkedMul`, `U128Bpf.checkedMul` | `U128Bpf.checkedMul_spec`, `U128Bpf.agree_checkedMul`, `U128Bpf.checkedMul_eq_none_iff` | proven |
| 674 | bpf | `U128::checked_div` | `U128.checkedDiv`, `U128Bpf.checkedDiv` | `U128Bpf.checkedDiv_spec`, `U128Bpf.agree_checkedDiv`, `U128Bpf.checkedDiv_eq_none_iff` | proven |
| 679 | bpf | `U128::saturating_add` | `U128.saturatingAdd`, `U128Bpf.saturatingAdd` | `U128Bpf.saturatingAdd_spec`, `U128Bpf.agree_saturatingAdd`, `U128Bpf.saturating_monotone` | proven |
| 684 | bpf | `U128::saturating_add_u128` | `U128.saturatingAddU128`, `U128Bpf.saturatingAddU128` | `U128Bpf.saturatingAddU128_spec`, `U128Bpf.agree_saturatingAddU128` | proven |
| 689 | bpf | `U128::saturating_sub` | `U128.saturatingSub`, `U128Bpf.saturatingSub` | `U128Bpf.saturatingSub_spec`, `U128Bpf.agree_saturatingSub`, `U128Bpf.saturating_monotone` | proven |
| 694 | bpf | `U128::saturating_sub_u128` | `U128.saturatingSubU128`, `U128Bpf.saturatingSubU128` | `U128Bpf.saturatingSubU128_spec`, `U128Bpf.agree_saturatingSubU128` | proven |
| 699 | bpf | `U128::saturating_mul` | `U128.saturatingMul`, `U128Bpf.saturatingMul` | `U128Bpf.saturatingMul_spec`, `U128Bpf.agree_saturatingMul` | proven |
| 704 | bpf | `U128::wrapping_add` | `U128.wrappingAdd`, `U128Bpf.wrappingAdd` | `U128Bpf.wrappingAdd_spec`, `U128Bpf.agree_wrappingAdd` | proven |
| 709 | bpf | `U128::max` | `U128.max`, `U128Bpf.max` | `U128Bpf.max_spec`, `U128Bpf.agree_max` | proven |
| 718 | bpf | `U128::min` | `U128.min`, `U128Bpf.min` | `U128Bpf.min_spec`, `U128Bpf.agree_min` | proven |
| 727 | bpf | `U128::is_zero` | `U128.isZero`, `U128Bpf.isZero` | `U128Bpf.isZero_spec`, `U128Bpf.agree_isZero` | proven |
| 734 | bpf | `Default for U128::default` | `U128.default`, `U128Bpf.default` | `U128Bpf.default_spec`, `U128Kani.toNat_consts`, `U128Bpf.agree_misc` | proven |
| 741 | bpf | `core::fmt::Debug for U128::fmt` | `U128.debugFmt`, `U128Bpf.debugFmt` | `U128Bpf.debugFmt_spec`, `U128Kani.toNat_consts`, `U128Bpf.agree_misc` | proven |
| 748 | bpf | `core::fmt::Display for U128::fmt` | `U128.displayFmt`, `U128Bpf.displayFmt` | `U128Bpf.displayFmt_spec`, `U128Kani.toNat_consts`, `U128Bpf.agree_misc` | proven |
| 755 | bpf | `From<u128> for U128::from` | `U128.fromU128`, `U128Bpf.fromU128` | `U128Bpf.fromU128_spec`, `U128Kani.toNat_consts`, `U128Bpf.agree_misc` | proven |
| 762 | bpf | `From<u64> for U128::from` | `U128.fromU64`, `U128Bpf.fromU64` | `U128Bpf.fromU64_spec`, `U128Kani.toNat_consts`, `U128Bpf.agree_misc` | proven |
| 769 | bpf | `From<U128> for u128::from` | `U128.intoU128`, `U128Bpf.intoU128` | `U128Bpf.intoU128_spec`, `U128Kani.toNat_consts`, `U128Bpf.agree_misc` | proven |
| 776 | bpf | `PartialOrd for U128::partial_cmp` | `U128.partialCmp`, `U128Bpf.partialCmp` | `U128Bpf.partialCmp_spec` | proven |
| 783 | bpf | `Ord for U128::cmp` | `U128.cmp`, `U128Bpf.cmp` | `U128Bpf.cmp_spec`, `U128Bpf.agree_cmp`, `U128Bpf.cmp_eq_lt_iff` | proven |
| 792 | bpf | `core::ops::Add<u128> for U128::add` | `U128.add`, `U128Bpf.add` | `U128Bpf.add_spec`, `U128Bpf.agree_add`, `U128Bpf.add_of_gt` | proven |
| 800 | bpf | `core::ops::Add<U128> for U128::add` | `U128.addU128`, `U128Bpf.addU128` | `U128Bpf.addU128_spec`, `U128Bpf.agree_addU128` | proven |
| 808 | bpf | `core::ops::Sub<u128> for U128::sub` | `U128.sub`, `U128Bpf.sub` | `U128Bpf.sub_spec`, `U128Bpf.agree_sub`, `U128Bpf.sub_of_lt` | proven |
| 816 | bpf | `core::ops::Sub<U128> for U128::sub` | `U128.subU128`, `U128Bpf.subU128` | `U128Bpf.subU128_spec`, `U128Bpf.agree_subU128` | proven |
| 824 | bpf | `core::ops::Mul<u128> for U128::mul` | `U128.mul`, `U128Bpf.mul` | `U128Bpf.mul_spec`, `U128Bpf.agree_mul` | proven |
| 832 | bpf | `core::ops::Mul<U128> for U128::mul` | `U128.mulU128`, `U128Bpf.mulU128` | `U128Bpf.mulU128_spec`, `U128Bpf.agree_mulU128` | proven |
| 840 | bpf | `core::ops::Div<u128> for U128::div` | `U128.div`, `U128Bpf.div` | `U128Bpf.div_spec`, `U128Bpf.agree_div`, `U128Bpf.div_panics_iff` | proven |
| 848 | bpf | `core::ops::Div<U128> for U128::div` | `U128.divU128`, `U128Bpf.divU128` | `U128Bpf.divU128_spec`, `U128Bpf.agree_divU128` | proven |
| 855 | bpf | `core::ops::AddAssign<u128> for U128::add_assign` | `U128.addAssign`, `U128Bpf.addAssign` | `U128Bpf.addAssign_spec`, `U128Bpf.agree_addAssign` | proven |
| 862 | bpf | `core::ops::SubAssign<u128> for U128::sub_assign` | `U128.subAssign`, `U128Bpf.subAssign` | `U128Bpf.subAssign_spec`, `U128Bpf.agree_subAssign` | proven |
| 871 | bpf | `core::ops::Add<i128> for I128::add` | `I128.add`, `I128Bpf.add` | `I128Bpf.add_spec`, `I128Bpf.agree_add` | proven |
| 879 | bpf | `core::ops::Add<I128> for I128::add` | `I128.addI128`, `I128Bpf.addI128` | `I128Bpf.addI128_spec`, `I128Bpf.agree_addI128` | proven |
| 887 | bpf | `core::ops::Sub<i128> for I128::sub` | `I128.sub`, `I128Bpf.sub` | `I128Bpf.sub_spec`, `I128Bpf.agree_sub` | proven |
| 895 | bpf | `core::ops::Sub<I128> for I128::sub` | `I128.subI128`, `I128Bpf.subI128` | `I128Bpf.subI128_spec`, `I128Bpf.agree_subI128` | proven |
| 903 | bpf | `core::ops::Mul<i128> for I128::mul` | `I128.mul`, `I128Bpf.mul` | `I128Bpf.mul_spec`, `I128Bpf.mul_cases` | proven |
| 911 | bpf | `core::ops::Neg for I128::neg` | `I128.neg`, `I128Bpf.neg` | `I128Bpf.neg_spec`, `I128Bpf.agree_neg`, `I128Bpf.neg_MIN`, `I128Bpf.neg_exact` | proven |
| 918 | bpf | `core::ops::AddAssign<i128> for I128::add_assign` | `I128.addAssign`, `I128Bpf.addAssign` | `I128Bpf.addAssign_spec`, `I128Bpf.agree_addAssign` | proven |
| 925 | bpf | `core::ops::SubAssign<i128> for I128::sub_assign` | `I128.subAssign`, `I128Bpf.subAssign` | `I128Bpf.subAssign_spec`, `I128Bpf.agree_subAssign` | proven |

Derived impls (`#[derive(Clone, Copy, PartialEq, Eq)]`, lines 22, 238, 396, 634):
| Rust | Lean | theorems |
|---|---|---|
| `PartialEq` (all four structs) | `I128Bpf.eq`, `U128Bpf.eq` (half by half), `I128Kani.eq`, `U128Kani.eq`; `DecidableEq` derived on each structure is the same comparison | `*.eq_spec`, `*.agree_eq`, `I128Bpf.eq_iff_toInt_eq`, `U128Bpf.eq_iff_toNat_eq` |
| `Eq` | marker trait, no method: nothing to model | - |
| `Clone`, `Copy` | Lean values are immutable and passed by value: `clone` is the identity | - |

Mutating methods (`set`, `AddAssign`, `SubAssign`) are modelled as functions returning the
new value. None of them can fail, so none mutates before a later error. Nothing in the file
swallows an error (`let _`, `.ok()`, `unwrap_or`) except the documented saturations:
`saturating_*`, and every operator `+ - *` on both types and unary `-` on `I128`, which
saturate instead of failing; `/` on `U128` panics.

## Corollaries (money terms)

| theorem | statement |
|---|---|
| `I128Bpf.checkedAdd_eq_none_iff` / `Sub` / `Mul` | deployed `checked_*` returns `None` exactly when the true result is not an `i128` |
| `I128Bpf.checkedDiv_eq_none_iff` | `None` exactly for `rhs = 0` or `MIN / -1`; any other quotient fits |
| `I128Bpf.saturatingAdd_cases` / `saturatingSub_cases` / `mul_cases` | result is the true value if it fits, else exactly `MAX` above / `MIN` below |
| `I128Bpf.neg_MIN`, `I128Bpf.abs_MIN` | `-MIN = MAX` and `abs(MIN) = MAX` (one unit short) |
| `I128Bpf.neg_exact` | unary `-` is exact for every value other than `MIN` |
| `I128Bpf.unsignedAbs_MIN` | `unsigned_abs(MIN) = 2^127` exactly |
| `I128Bpf.cmp_eq_lt_iff`, `U128Bpf.cmp_eq_lt_iff` | `Ord` on the halves is the order of the amounts |
| `I128Bpf.eq_iff_toInt_eq`, `U128Bpf.eq_iff_toNat_eq` | derived `PartialEq` on the halves = equality of amounts (consistent with `Ord`) |
| `U128Bpf.checkedAdd_eq_none_iff` / `Sub` / `Mul` / `Div` | `None` exactly on overflow / when more is taken than held / on a zero divisor |
| `U128Bpf.div_panics_iff` | `/` panics exactly on a zero divisor |
| `U128Bpf.sub_of_lt`, `U128Bpf.add_of_gt` | `-` silently floors at 0, `+` silently caps at `u128::MAX` |
| `U128Bpf.saturating_monotone` | wrapper version of Kani harness `saturating_arithmetic_prevents_overflow` |
| `I128.clamp_cases`, `I128.wrap_inRange`, `I128.wrap_of_inRange` | meaning-level: what a saturated / wrapped value can be |

## Kani harnesses this settles

`tests/kani.rs` is `#![cfg(kani)]` (line 24): all 147 harnesses run on the transparent
newtypes, so no Kani harness ever executes the deployed `[u64; 2]` code (`new`, `get`,
`set`, `is_zero`, `is_negative`, `is_positive`, the limb-wise `PartialEq`, `MIN`/`MAX`
literals). The `agree_*` theorems close that gap for every method: what a harness proves
about a field read or written through `I128` / `U128` holds for the deployed layout.
`saturating_arithmetic_prevents_overflow` (`tests/kani.rs:979`) is stated on the primitive
`u128`; `U128Bpf.saturating_monotone` states the same property for the deployed wrapper. No harness in
`formal-kani2` / `formal-kani3` targets `i128.rs`.

## Open

None of the refinement or corollary statements is open. Out of the model: memory layout
(size, alignment, padding) of the two variants. Lean has no Rust layout semantics, so the
alignment difference between the variants (see differences, below) is reported, not proved.

## Axioms

No `bv_decide`, no SAT-backed tactic. `#print axioms` (via `Lean.collectAxioms`) over every
theorem of `Proofs/I128.lean`: every set is a subset of `propext`, `Classical.choice`,
`Quot.sound`; none uses `Lean.ofReduceBool`, `Lean.trustCompiler` or `sorryAx`.

- `[propext, Classical.choice, Quot.sound]` (133): `I128.wrap_inRange`, `I128Bpf.abs_MIN`, `I128Bpf.abs_spec`, `I128Bpf.addAssign_spec`, `I128Bpf.addI128_spec`, `I128Bpf.add_spec`, `I128Bpf.agree_abs`, `I128Bpf.agree_add`, `I128Bpf.agree_addAssign`, `I128Bpf.agree_addI128`, `I128Bpf.agree_checkedAdd`, `I128Bpf.agree_checkedDiv`, `I128Bpf.agree_checkedMul`, `I128Bpf.agree_checkedSub`, `I128Bpf.agree_cmp`, `I128Bpf.agree_eq`, `I128Bpf.agree_isNegative`, `I128Bpf.agree_isPositive`, `I128Bpf.agree_isZero`, `I128Bpf.agree_misc`, `I128Bpf.agree_neg`, `I128Bpf.agree_saturatingAdd`, `I128Bpf.agree_saturatingAddI128`, `I128Bpf.agree_saturatingSub`, `I128Bpf.agree_saturatingSubI128`, `I128Bpf.agree_sub`, `I128Bpf.agree_subAssign`, `I128Bpf.agree_subI128`, `I128Bpf.agree_wrappingAdd`, `I128Bpf.checkedAdd_eq_none_iff`, `I128Bpf.checkedAdd_spec`, `I128Bpf.checkedDiv_eq_none_iff`, `I128Bpf.checkedDiv_spec`, `I128Bpf.checkedMul_eq_none_iff`, `I128Bpf.checkedMul_spec`, `I128Bpf.checkedSub_eq_none_iff`, `I128Bpf.checkedSub_spec`, `I128Bpf.cmp_eq_lt_iff`, `I128Bpf.cmp_spec`, `I128Bpf.eq_iff_toInt_eq`, `I128Bpf.eq_spec`, `I128Bpf.fromI128_spec`, `I128Bpf.fromI64_spec`, `I128Bpf.get_new`, `I128Bpf.isNegative_spec`, `I128Bpf.isPositive_spec`, `I128Bpf.isZero_spec`, `I128Bpf.mul_cases`, `I128Bpf.mul_spec`, `I128Bpf.neg_MIN`, `I128Bpf.neg_exact`, `I128Bpf.neg_spec`, `I128Bpf.new_get`, `I128Bpf.partialCmp_spec`, `I128Bpf.saturatingAddI128_spec`, `I128Bpf.saturatingAdd_cases`, `I128Bpf.saturatingAdd_spec`, `I128Bpf.saturatingSubI128_spec`, `I128Bpf.saturatingSub_cases`, `I128Bpf.saturatingSub_spec`, `I128Bpf.subAssign_spec`, `I128Bpf.subI128_spec`, `I128Bpf.sub_spec`, `I128Bpf.toInt_inRange`, `I128Bpf.toInt_new`, `I128Bpf.toInt_set`, `I128Bpf.toKani_injective`, `I128Bpf.toKani_new`, `I128Bpf.wrappingAdd_spec`, `I128Kani.abs_spec`, `I128Kani.addAssign_spec`, `I128Kani.addI128_spec`, `I128Kani.add_spec`, `I128Kani.checkedAdd_spec`, `I128Kani.checkedDiv_spec`, `I128Kani.checkedMul_spec`, `I128Kani.checkedSub_spec`, `I128Kani.cmp_spec`, `I128Kani.eq_spec`, `I128Kani.fromI64_spec`, `I128Kani.isZero_spec`, `I128Kani.neg_spec`, `I128Kani.partialCmp_spec`, `I128Kani.saturatingAddI128_spec`, `I128Kani.saturatingAdd_spec`, `I128Kani.saturatingSubI128_spec`, `I128Kani.saturatingSub_spec`, `I128Kani.subAssign_spec`, `I128Kani.subI128_spec`, `I128Kani.sub_spec`, `U128Bpf.agree_checkedDiv`, `U128Bpf.agree_cmp`, `U128Bpf.agree_div`, `U128Bpf.agree_divU128`, `U128Bpf.agree_eq`, `U128Bpf.agree_isZero`, `U128Bpf.checkedDiv_eq_none_iff`, `U128Bpf.checkedDiv_spec`, `U128Bpf.cmp_eq_lt_iff`, `U128Bpf.cmp_spec`, `U128Bpf.divU128_spec`, `U128Bpf.div_panics_iff`, `U128Bpf.div_spec`, `U128Bpf.eq_spec`, `U128Bpf.isZero_spec`, `U128Bpf.partialCmp_spec`, `U128Bpf.saturating_monotone`, `U128Kani.checkedDiv_spec`, `U128Kani.cmp_spec`, `U128Kani.divU128_spec`, `U128Kani.div_spec`, `U128Kani.eq_spec`, `U128Kani.isZero_spec`, `U128Kani.partialCmp_spec`, `U_prim_checkedDiv`, `U_prim_cmp`, `U_prim_div`, `bv_toInt_inRange`, `map_checked`, `noOverflow`, `overflow`, `prim_checkedAdd`, `prim_checkedDiv`, `prim_checkedMul`, `prim_checkedSub`, `prim_cmp`, `prim_i64`, `prim_saturatingAbs`, `prim_saturatingAdd`, `prim_saturatingMul`, `prim_saturatingNeg`, `prim_saturatingSub`, `tdiv_inRange`
- `[propext, Quot.sound]` (108): `I128.clamp_cases`, `I128.clamp_of_gt`, `I128.clamp_of_inRange`, `I128.clamp_of_lt`, `I128.wrap_of_inRange`, `I128Bpf.agree_unsignedAbs`, `I128Bpf.debugFmt_spec`, `I128Bpf.default_spec`, `I128Bpf.displayFmt_spec`, `I128Bpf.intoI128_spec`, `I128Bpf.toInt_MAX`, `I128Bpf.toInt_MIN`, `I128Bpf.toInt_ZERO`, `I128Bpf.unsignedAbs_MIN`, `I128Bpf.unsignedAbs_spec`, `I128Kani.toInt_consts`, `I128Kani.unsignedAbs_spec`, `I128Kani.wrappingAdd_spec`, `U128Bpf.addAssign_spec`, `U128Bpf.addU128_spec`, `U128Bpf.add_of_gt`, `U128Bpf.add_spec`, `U128Bpf.agree_add`, `U128Bpf.agree_addAssign`, `U128Bpf.agree_addU128`, `U128Bpf.agree_checkedAdd`, `U128Bpf.agree_checkedMul`, `U128Bpf.agree_checkedSub`, `U128Bpf.agree_max`, `U128Bpf.agree_min`, `U128Bpf.agree_misc`, `U128Bpf.agree_mul`, `U128Bpf.agree_mulU128`, `U128Bpf.agree_saturatingAdd`, `U128Bpf.agree_saturatingAddU128`, `U128Bpf.agree_saturatingMul`, `U128Bpf.agree_saturatingSub`, `U128Bpf.agree_saturatingSubU128`, `U128Bpf.agree_sub`, `U128Bpf.agree_subAssign`, `U128Bpf.agree_subU128`, `U128Bpf.agree_wrappingAdd`, `U128Bpf.checkedAdd_eq_none_iff`, `U128Bpf.checkedAdd_spec`, `U128Bpf.checkedMul_eq_none_iff`, `U128Bpf.checkedMul_spec`, `U128Bpf.checkedSub_eq_none_iff`, `U128Bpf.checkedSub_spec`, `U128Bpf.debugFmt_spec`, `U128Bpf.default_spec`, `U128Bpf.displayFmt_spec`, `U128Bpf.eq_iff_toNat_eq`, `U128Bpf.fromU128_spec`, `U128Bpf.fromU64_spec`, `U128Bpf.get_new`, `U128Bpf.intoU128_spec`, `U128Bpf.max_spec`, `U128Bpf.min_spec`, `U128Bpf.mulU128_spec`, `U128Bpf.mul_spec`, `U128Bpf.new_get`, `U128Bpf.saturatingAddU128_spec`, `U128Bpf.saturatingAdd_spec`, `U128Bpf.saturatingMul_spec`, `U128Bpf.saturatingSubU128_spec`, `U128Bpf.saturatingSub_spec`, `U128Bpf.subAssign_spec`, `U128Bpf.subU128_spec`, `U128Bpf.sub_of_lt`, `U128Bpf.sub_spec`, `U128Bpf.toKani_injective`, `U128Bpf.toKani_new`, `U128Bpf.toNat_MAX`, `U128Bpf.toNat_ZERO`, `U128Bpf.toNat_inRange`, `U128Bpf.toNat_new`, `U128Bpf.toNat_set`, `U128Bpf.wrappingAdd_spec`, `U128Kani.addAssign_spec`, `U128Kani.addU128_spec`, `U128Kani.add_spec`, `U128Kani.checkedAdd_spec`, `U128Kani.checkedMul_spec`, `U128Kani.checkedSub_spec`, `U128Kani.fromU64_spec`, `U128Kani.mulU128_spec`, `U128Kani.mul_spec`, `U128Kani.saturatingAddU128_spec`, `U128Kani.saturatingAdd_spec`, `U128Kani.saturatingMul_spec`, `U128Kani.saturatingSubU128_spec`, `U128Kani.saturatingSub_spec`, `U128Kani.subAssign_spec`, `U128Kani.subU128_spec`, `U128Kani.sub_spec`, `U_map_checked`, `U_prim_checkedAdd`, `U_prim_checkedMul`, `U_prim_checkedSub`, `U_prim_saturatingAdd`, `U_prim_saturatingMul`, `U_prim_saturatingSub`, `U_prim_u64`, `bmod128_of_inRange`, `prim_unsignedAbs`, `prim_wrappingAdd`, `toInt_i128Max`, `toInt_i128Min`
- `[propext]` (5): `U128Kani.max_spec`, `U128Kani.min_spec`, `U128Kani.toNat_consts`, `U128Kani.wrappingAdd_spec`, `U_prim_wrappingAdd`
- `[(none)]` (2): `I128Kani.isNegative_spec`, `I128Kani.isPositive_spec`

## Differences between the Rust and earlier statements

* The earlier draft (`formal-aristotle2/lemmas/Colada.lean`) has no statement about
  `i128.rs`; nothing to reconcile.
* `get` (line 253): `self.0[1] as i128` is a zero extension of the `u64`; the `<< 64` then
  places `hi` in bits 64..127. The model follows the code exactly (`Prim.u64As128`).
* The deployed variant has `impl Mul<i128> for I128` (line 903); the Kani variant has none,
  so `I128Kani` has no `mul`.
* `i128::saturating_add` / `saturating_sub` are compiler intrinsics in `core`; the model uses
  their documented case split, and `prim_saturatingAdd` / `prim_saturatingSub` prove it is
  the clamp.
