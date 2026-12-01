/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Shared.Interface.Basic
public import Shared.Spec.Hashes
public import Aeneas.Std.Array
public import Aeneas.Std.Slice

/-!
# Interface of the extracted `hashes::feed_policy_hash`

Interface of the extracted `hashes::feed_policy_hash` (hashes.rs:4), colada-shared at the program
candidate edba36ea. `solana_sha256_hasher::hashv`, `Hash::to_bytes` and the type `Hash` are
opaque in the extraction: they are fields of the model, and the statement holds whatever they
return.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Shared.Interface.Hashes
open Shared.Spec.Hashes Shared.Interface

/-- The byte values of each part of a slice of byte slices, in order. -/
def parts (s : Slice (Slice Std.U8)) : List (List Nat) := s.val.map (fun p => vals p.val)

/-- The extracted function and the two opaque functions it calls. -/
structure Model where
  Hash : Type
  hashv : Slice (Slice Std.U8) → Result Hash
  to_bytes : Hash → Result (Array Std.U8 32#usize)
  feed_policy_hash : Array Std.U8 32#usize → Array Std.U8 32#usize → Array Std.U8 32#usize →
    Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 32#usize)

/-- `feed_policy_hash` (hashes.rs:4), on every input: its result is `to_bytes` of `hashv` on six
    parts whose bytes are `feedPolicyParts`: the tag, the Mimir program, the registry, the feed,
    the generation and the configuration, in this order. -/
structure Refines (m : Model) : Prop where
  feed_policy_hash : ∀ mimir registry feed generation config, ∃ s,
    parts s = feedPolicyParts (vals mimir.val) (vals registry.val) (vals feed.val)
      (vals generation.val) (vals config.val) ∧
    m.feed_policy_hash mimir registry feed generation config = m.hashv s >>= m.to_bytes

end Shared.Interface.Hashes
