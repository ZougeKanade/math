module

public import P312II.TailEstimate
public import P312II.FixedIteration
public import P312II.Reduction

/-! Unconditional main results of Part II: Theorem 1.1, Corollary 1.2, Theorem 1.3. -/

@[expose] public section
namespace P312II

theorem theorem11 : TailEstimate := tailEstimate

theorem theorem13 (k : ℕ) (hk : 1 ≤ k) : FixedIterationEstimate k :=
  fixedIterationEstimate k hk

/-- Corollary 1.2: the strict-endpoint restricted bound is equivalent to (1.1),
and its failure is equivalent to the escaping sequence statement. -/
theorem corollary12 :
    (P312.Exponential ↔ SharpReduction) ∧ (¬ SharpReduction ↔ SharpEscaping) := by
  exact ⟨exponential_iff_sharpReduction tailEstimate, not_sharpReduction_iff_sharpEscaping⟩

theorem not_exponential_iff_sharpEscaping :
    ¬ P312.Exponential ↔ SharpEscaping := by
  rw [exponential_iff_sharpReduction tailEstimate]
  exact not_sharpReduction_iff_sharpEscaping

end P312II
