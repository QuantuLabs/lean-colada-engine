/-
  `tracecheck DIR`: replay the Percolator traces and check the per-function vectors written by
  `percolator-vectors` (format: `docs/TRACES.md`) against the Lean model. See
  `docs/TRACE_CHECK.md`.
-/
import ColadaEngine.DiffPercolator.Ops
import ColadaEngine.DiffPercolator.Vectors
import ColadaEngine.DiffPercolator.Readers

open ColadaEngine.DiffPercolator

def main (argv : List String) : IO UInt32 := do
  let bad ← runAll dispatchGI (checkVectorFile fun n => (evaluator n).orElse fun _ => readerEvaluator n) (argv.headD "vectors")
  return if bad > 0 then 1 else 0
