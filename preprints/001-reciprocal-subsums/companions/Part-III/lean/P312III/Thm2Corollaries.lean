import P312III.Consequences
import P312III.Thm2Main

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- Unconditional greedy-separation corollary of Theorem 2. -/
theorem thm2Greedy (a : ℝ) : Thm2Greedy a :=
  thm2Greedy_of_thm2 (thm2 a)

/-- Unconditional explicit numerical consequence of Theorem 2 at `a = 0`. -/
theorem thm2Greedy_a0_numeric_unconditional :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ, Config x E →
      ∃ S : Finset ℕ, S ⊆ E ∧ S.card = m2 x ∧
        ∃ A : Finset (S → ℕ), A ⊆ box x 0 S ∧
          Real.exp (0.99997999 * x) ≤ (A.card : ℝ) ∧
          ∀ u ∈ A, ∀ v ∈ A, u ≠ v → eta x < |boxSum S u - boxSum S v| :=
  thm2Greedy_a0_numeric (thm2 0)

end

end P312III