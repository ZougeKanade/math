module

public import FixedLayers.Domains

/-! # Pointwise marginals of a symmetric layer profile

The marked coordinates are fixed. In each summand the first free coordinate
is determined by the sum constraint. With no independent free coordinates
the integral is over the zero-dimensional product, with its usual mass one.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
namespace FixedLayers

def freePoint {r j : ℕ} (y : Vec r) (u : Vec j) : Vec (j+1) :=
  Fin.cons (1 - (∑ i, y i) - (∑ i, u i)) u

def fiberSet {r j : ℕ} (y : Vec r) : Set (Vec j) :=
  {u | ∀ i, 0 < freePoint y u i}

def fiberTerm (F : Factors) {r : ℕ} (y : Vec r) (j : ℕ) : ℝ :=
  ∫ u in fiberSet (j := j) y,
    F (r + (j+1)) (Fin.append y (freePoint y u)) * density (freePoint y u)
      ∂(volume : Measure (Vec j))

def marginal (K : ℕ) (F : Factors) {r : ℕ} (y : Vec r) : ℝ :=
  ∑ j ∈ range (K-r), fiberTerm F y j

end FixedLayers

