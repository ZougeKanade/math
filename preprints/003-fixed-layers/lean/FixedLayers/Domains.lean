module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The continuum and finite grid problems

The index j is dimension, so the layer has j + 1 coordinates. Projecting to
zero coordinates includes the total-mass equation. The first coordinate is
eliminated in the chart. The integration measure is product Lebesgue measure.
-/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter
namespace FixedLayers

abbrev Vec (j : ℕ) := Fin j → ℝ
abbrev Counts (j : ℕ) := Fin j → ℕ

def chart {j : ℕ} (u : Vec j) : Vec (j+1) :=
  Fin.cons (1 - ∑ i, u i) u

def simplex (m : ℕ) : Set (Vec m) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

def density {m : ℕ} (x : Vec m) : ℝ :=
  1 / ((m.factorial : ℝ) * ∏ i, x i)

def gridPoints (m n : ℕ) : Finset (Counts m) :=
  (Fintype.piFinset fun _ : Fin m => Icc 1 n).filter (fun k => ∑ i, k i = n)

def gridMass {m : ℕ} (n : ℕ) (k : Counts m) : ℝ :=
  (n : ℝ) / ((m.factorial : ℝ) * ∏ i, (k i : ℝ))

def point {m : ℕ} (n : ℕ) (k : Counts m) : Vec m :=
  fun i => (k i : ℝ) / n

def projects {m r : ℕ} (f : Vec r → ℝ) (x : Vec m) : ℝ :=
  ∑ e : Fin r ↪ Fin m, f (x ∘ e)

def TestAt {r : ℕ} (θ : ℝ) (f : Vec r → ℝ) : Prop :=
  (∀ x, |f x| ≤ 1) ∧ ∀ x, θ ≤ ∑ i, x i → f x = 0

abbrev Factors := (m : ℕ) → Vec m → ℝ
abbrev GridWeights := (m : ℕ) → Counts m → ℝ

def continuousRow (K : ℕ) (g : Factors) {r : ℕ} (f : Vec r → ℝ) : ℝ :=
  ∑ j ∈ range K, ∫ u in chart ⁻¹' simplex (j+1),
    g (j+1) (chart u) * density (chart u) * projects f (chart u) ∂(volume : Measure (Vec j))

def ContinuousData (K : ℕ) (η C θ : ℝ) (g : Factors) : Prop :=
  g 1 (fun _ => 1) = -1 ∧
  (∀ m, 1 ≤ m → m ≤ K → Measurable (g m) ∧
    ∀ x ∈ simplex m, (-1 ≤ g m x ∧ g m x ≤ C) ∧
      ((∃ i, x i < η) → g m x = 0) ∧
      (∀ σ : Equiv.Perm (Fin m), g m (x ∘ σ) = g m x)) ∧
  ∀ r < K, ∀ f : Vec r → ℝ, Measurable f → TestAt θ f →
    continuousRow K g f = 0

def Continuum (K : ℕ) (θ : ℝ) : Prop :=
  θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
    ∃ g : Factors, ContinuousData K η C θ g

def gridRow (K n : ℕ) (z : GridWeights) {r : ℕ} (f : Vec r → ℝ) : ℝ :=
  ∑ j ∈ range K, ∑ k ∈ gridPoints (j+1) n,
    z (j+1) k * projects f (point n k)

/-- Here z gives actual signed atom masses. Only values on the finite grids
are used. Testing bounded functions is the dual form of total variation. -/
def GridData (K n : ℕ) (η C θ δ : ℝ) (z : GridWeights) : Prop :=
  z 1 (fun _ => n) = -1 ∧
  (∀ m, 1 ≤ m → m ≤ K → ∀ k ∈ gridPoints m n,
    (-gridMass n k ≤ z m k ∧ z m k ≤ C * gridMass n k) ∧
    ((∃ i, point n k i < η) → z m k = 0) ∧
    (∀ σ : Equiv.Perm (Fin m), z m (k ∘ σ) = z m k)) ∧
  ∀ r < K, ∀ f : Vec r → ℝ, TestAt θ f → |gridRow K n z f| ≤ δ

def Grid (K : ℕ) (θ : ℝ) : Prop :=
  θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ η C : ℚ, 0 < η ∧ 0 < C ∧
    ∃ᶠ n : ℕ in atTop, 0 < n ∧ ∃ z : GridWeights, GridData K n η C θ (1 / (n : ℝ)) z

end FixedLayers
