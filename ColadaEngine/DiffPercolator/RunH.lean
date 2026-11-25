/-
  Replay of the `wt/h` ops, run through the interpreter:
  `lake env lean --run ColadaEngine/DiffPercolator/RunH.lean DIR` (see `scripts/trace-check.sh`).
-/
import ColadaEngine.DiffPercolator.OpsH
import ColadaEngine.DiffPercolator.Vectors

open ColadaEngine.DiffPercolator

def main (argv : List String) : IO UInt32 := do
  let bad ← runAll dispatchH (checkVectorFile (readerFileEvaluator evalReaderH)) (argv.headD "vectors")
  return if bad > 0 then 1 else 0
