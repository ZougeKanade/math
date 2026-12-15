module

public import FixedLayers.TransferMarginal
public import FixedLayers.Posterior

/-! # Densities of the fixed and free coordinates in a Dirichlet mixture -/

@[expose] public section
noncomputable section
open Finset MeasureTheory
namespace FixedLayers.FiberDir

/-- Change of reference density from all coordinates to free coordinates. -/
def pref (r j : ℕ) (y : Vec r) : ℝ :=
  ((r+(j+1)).factorial : ℝ) / (j+1).factorial * ∏ i, y i

/-- Posterior density in the marked coordinates alone. -/
def markPdf {r : ℕ} (n : ℕ) (q : Counts r) (y : Vec r) : ℝ :=
  Bernstein.dir n (Fin.cons (n - ∑ i, q i) q) (chart y)

/-- Integrate a single posterior on a fiber, removing every small coordinate. -/
def retainedPdf {r j : ℕ} (b : ℝ) (n : ℕ) (k : Counts (r+(j+1))) (y : Vec r) : ℝ :=
  ∫ u in fiberSet (j := j) y,
    (Reconstruction.keep _ b).indicator (Bernstein.dir n k)
      (Fin.append y (freePoint y u))

end FixedLayers.FiberDir
