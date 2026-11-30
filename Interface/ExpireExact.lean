/-
  The expiry with the conversion it calls, programs/engine at commit d8a4d29f:
  `candidate_expire_settler_rewards` (`accounting/liquidation.rs:444`) calls `atoms_debit_ceil_wide`
  (`convert.rs:142`) on the solvency account's terminal positive quote (a `u64` as a `U256`), the
  collateral's low price of its last joint observation and the collateral decimals. The model is
  that of `Interface/ExpireRewards.lean`. The statements are those of that file, and: the
  conversion returns on every `u64` quote, price and decimals, with the answer that
  `atomsDebitCeilWide` gives (`Spec/ConvertM.lean`), its error read as the code of the
  `EngineError` it converts to (`debitAnswer`). The margin encoder `MarketMarginVNext::encode`
  stays opaque: the statements still assume that it returns on every margin. The statements of
  `Interface/ExpireRewards.lean` that hold for each answer of the conversion are restated with that
  answer in `Headline/ExpireExact.lean`.
-/
module
public import Interface.ExpireRewards
public import Interface.Pnl
public import Spec.ConvertM
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ExpireExact
open ColadaEngineM

/-- The answer of `atoms_debit_ceil_wide` on `quote`, `price` and `decimals` as the expiry reads
    it: the value, or the code of the `EngineError` its `MathError` converts to. -/
def debitAnswer (quote price decimals : Nat) : Except Nat Nat :=
  (atomsDebitCeilWide quote price decimals).mapError Interface.Pnl.mathCode

/-- The statements of `Interface.ExpireRewards`, and: the conversion returns on every `u64` quote
    (as a `U256`), price and decimals, and its answer reads as `debitAnswer` of the quote, the price
    and the decimals. -/
structure Refines (m : Interface.ExpireRewards.Model) : Prop where
  base : Interface.ExpireRewards.Refines m
  debit : ∀ (q : Std.U64) (p : Std.U128) (d : Std.U8), ∃ r,
    m.debit (Interface.ExpireRewards.u256Of q) p d = ok r ∧
      Interface.CloseoutCap.wide m.math r = debitAnswer q.val p.val d.val

end Interface.ExpireExact
