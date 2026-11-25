/-
  Per-function vector files `percolator.<Type>.<function>.jsonl` (`docs/TRACES.md`).
-/
import ColadaEngine.DiffPercolator.Codec

namespace ColadaEngine.DiffPercolator

open Lean

/-- Check one vector file: `some (count, mismatches, first mismatch)` or `none` if the
    function is not wired. -/
def checkVectorFile (_path : System.FilePath) : IO (Option (Nat × Nat × String)) :=
  pure none

end ColadaEngine.DiffPercolator
