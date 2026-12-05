module

public import P312.Basic
public import P312.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace P312

/-- The block conditions shared by the one-scale and multiscale arguments. -/
structure BlockData {ι : Type} (E : Finset ι) (n r : ι → ℕ) (θ : ι → ℝ)
    (s : Multiset ℕ) (D : ℝ) : Prop where
  copies : (∑ i ∈ E, Multiset.replicate (r i) (n i)) ≤ s
  pos : ∀ i ∈ E, 0 < n i
  prob : ∀ i ∈ E, 0 ≤ θ i ∧ θ i ≤ 1
  size : ∀ i ∈ E, (r i : ℝ) / n i ≤ 1 / D
  mean : (∑ i ∈ E, θ i * ((r i : ℝ) / n i)) = 2
  spread : 1 / (32 * D) ≤ ∑ i ∈ E, θ i * ((r i : ℝ) / n i) ^ 2

def FourierCriterion : Prop :=
  ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ x D : ℝ, D₀ ≤ D → D ≤ Real.exp x →
    ∀ s : Multiset ℕ, Bad x s →
    ∀ (ι : Type) (E : Finset ι) (n r : ι → ℕ) (θ : ι → ℝ),
      BlockData E n r θ s D →
      1 ≤ ∫ t in D..Real.exp (3*x), ‖∏ i ∈ E, blockChar (θ i) (r i) (t / n i)‖

end P312
