/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SettlerExpiry
public import Interface.Incident

/-!
# Interface of the margin encoder `MarketMarginVNext::encode`

The margin encoder `MarketMarginVNext::encode` (`state/accounts.rs:328`) in the statements of the
reclassification of frozen settler rewards (`Interface/SettlerExpiry.lean`) and of the entry into
a non-oracle incident (`Interface/Incident.lean`), programs/engine at commit d8a4d29f. Those two
files keep the encoder opaque and assume that it returns on every margin. Here each `Refines` is
that of its file together with the statement that the encoder returns on every margin, which
holds on the extraction of the two functions with the encoder translated.
`Headline/MarginEncoder.lean` states their answers and their headline theorems without the
hypothesis.

No extracted body: `SettlerRefines` and `IncidentRefines` state what the extracted functions return;
the extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.MarginEncoder

/-- The statements of `Interface.SettlerExpiry`, and: the margin encoder returns on every margin. -/
structure SettlerRefines (m : Interface.SettlerExpiry.Model) : Prop where
  base : Interface.SettlerExpiry.Refines m
  encode : ∀ x, ∃ r, m.encode x = ok r

/-- The statements of `Interface.Incident`, and: the margin encoder returns on every margin. -/
structure IncidentRefines (m : Interface.Incident.Model) : Prop where
  base : Interface.Incident.Refines m
  encode : ∀ x, ∃ r, m.encode x = ok r

end Interface.MarginEncoder
