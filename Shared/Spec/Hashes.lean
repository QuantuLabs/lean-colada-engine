/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `hashes::feed_policy_hash`

Hand specification of `hashes::feed_policy_hash` (programs/shared/src/hashes.rs:4), colada-shared
at the program candidate edba36ea, as a Lean `module`: the parts given to `hashv`, in order. The
digest is not specified: `hashv` is an opaque function. Byte lists, nothing extracted.

A hand-written model: `Shared.Interface.Hashes` states the equality of the extracted functions with
it.
-/

@[expose] public section
namespace Shared.Spec.Hashes

/-- The 27 bytes `b"COLADA_MIMIR_V1_FEED_POLICY"`. -/
def feedPolicyTag : List Nat :=
  [67, 79, 76, 65, 68, 65, 95, 77, 73, 77, 73, 82, 95, 86, 49, 95, 70, 69, 69, 68, 95, 80, 79, 76,
    73, 67, 89]

/-- `feed_policy_hash` (hashes.rs:4): the six parts given to `hashv`, in order: the tag, the Mimir
    program, the registry, the feed, the generation and the configuration. -/
def feedPolicyParts (mimir registry feed generation config : List Nat) : List (List Nat) :=
  [feedPolicyTag, mimir, registry, feed, generation, config]

end Shared.Spec.Hashes
