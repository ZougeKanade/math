import FixedLayers.Paper
import KTwoArithmetic
import BalancedFromRepository
import PositiveFromRepository
import FixedLayers.RoughTwo
import FinalWitness

/-! Enumerate every environment axiom after importing the final roots.
This is diagnostic output, not part of the proof term. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut ax : Array Name := #[]
  for (n, ci) in env.constants do
    match ci with
    | ConstantInfo.axiomInfo _ => ax := ax.push n
    | _ => pure ()
  logInfo m!"ENV_AXIOM_SCAN_TOTAL {ax.size}"
  for n in ax do logInfo m!"ENV_AXIOM {n}"
