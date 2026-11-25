/-
  `tracecheck DIR`: replay the Percolator traces and check the per-function vectors written by
  `percolator-vectors` (format: `docs/TRACES.md`) against the Lean model. See
  `docs/TRACE_CHECK.md`.
-/
import ColadaEngine.DiffPercolator.Ops
import ColadaEngine.DiffPercolator.Vectors
import ColadaEngine.DiffPercolator.Readers
import ColadaEngine.DiffPercolator.OpsH

open ColadaEngine.DiffPercolator

def main (argv : List String) : IO UInt32 := do
  let dir := argv.headD "vectors"
  IO.println "== wt/g + wt/i"
  let bad ← runAll dispatchGI (checkVectorFile fun M n => (evaluator n).orElse fun _ => readerEvaluator M n) dir
  IO.println "== wt/h"
  let badH ← runAll dispatchH (checkVectorFile (readerFileEvaluator evalReaderH)) dir
  return if bad + badH > 0 then 1 else 0
