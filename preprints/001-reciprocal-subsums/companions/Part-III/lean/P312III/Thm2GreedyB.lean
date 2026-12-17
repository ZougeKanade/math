import P312III.Consequences
import P312III.Asym
import P312III.Thm2Main

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

@[expose] public section

namespace P312III

open Finset Filter

noncomputable section

/-- Greedy-separation corollary of Theorem 2 at an arbitrary fixed `B ≥ 0`:
the separated subset of the box has size `exp((theta a - ε) x)` and pairwise
`x^B * eta x` separation.  (`B = 0` is `Thm2Greedy`.) -/
theorem thm2GreedyB_of_thm2 {a B : ℝ} (h2 : Thm2 a) (hB : 0 ≤ B) :
    0 ≤ a → a < 1 / 2 - delta → 0 < theta a →
      ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ,
        Config x E →
        ∃ S : Finset ℕ, S ⊆ E ∧ S.card = m2 x ∧
          ∃ A : Finset (S → ℕ), A ⊆ box x a S ∧
            Real.exp ((theta a - ε) * x) ≤ (A.card : ℝ) ∧
            ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
              x ^ B * eta x < |boxSum S u - boxSum S v| := by
  intro ha0 ha htheta ε hε
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨x0, hx0⟩ := h2 ha0 ha ε' hε'
  have hAbs : ∀ᶠ x : ℝ in atTop, 2 * x ^ B ≤ Real.exp ((ε / 2) * x) :=
    eventually_const_mul_rpow_le_exp_mul 2 B (c := ε / 2) (by positivity)
  obtain ⟨xAbs, hxAbs⟩ := Filter.eventually_atTop.mp hAbs
  refine ⟨max x0 (max 1 xAbs), ?_⟩
  intro x hx E hE
  have hxx0 : x0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by
    have h1 : 1 ≤ max 1 xAbs := le_max_left _ _
    have h2' : max 1 xAbs ≤ max x0 (max 1 xAbs) := le_max_right _ _
    exact h1.trans (h2'.trans hx)
  have hxabs : xAbs ≤ x := by
    have h1 : xAbs ≤ max 1 xAbs := le_max_right _ _
    have h2' : max 1 xAbs ≤ max x0 (max 1 xAbs) := le_max_right _ _
    exact h1.trans (h2'.trans hx)
  have hxpos : 0 < x := by linarith
  have hxpowpos : 0 < x ^ B := Real.rpow_pos_of_pos hxpos B
  obtain ⟨S, hSE, hScard, hconc⟩ := hx0 x hxx0 E hE
  have hboxpos : 0 < (box x a S).card := box_card_pos
  have hboxposR : (0 : ℝ) < ((box x a S).card : ℝ) := by exact_mod_cast hboxpos
  let p : ℝ := 2 * x ^ B * Real.exp (-(theta a - ε') * x)
  have hp : 0 < p := by
    dsimp [p]
    positivity
  have hbound0 : ∀ z : ℝ,
      (((box x a S).filter fun u => |boxSum S u - z| ≤ x ^ B * eta x).card : ℝ) ≤
        p * ((box x a S).card : ℝ) := by
    intro z
    have hb := hconc B hB z
    have hb' : (((box x a S).filter fun u =>
        |boxSum S u - z| ≤ x ^ B * eta x).card : ℝ) ≤
        (2 * x ^ B * Real.exp (-(theta a - ε') * x)) *
          ((box x a S).card : ℝ) := by
      unfold boxProb at hb
      exact (div_le_iff₀ hboxposR).mp hb
    simpa [p] using hb'
  have hsep_pos : 0 < x ^ B * eta x := by
    unfold eta
    positivity
  obtain ⟨A, hAbox, hAsize, hAsep⟩ :=
    greedy_separated_card (box x a S) (boxSum S) hsep_pos hboxpos hp hbound0
  refine ⟨S, hSE, hScard, A, hAbox, ?_, ?_⟩
  · have harg : (-(theta a - ε')) * x = -((theta a - ε') * x) := by ring
    have hinv : 1 / p = Real.exp ((theta a - ε') * x) / (2 * x ^ B) := by
      dsimp [p]
      rw [harg, Real.exp_neg]
      have he : Real.exp ((theta a - ε') * x) ≠ 0 := (Real.exp_pos _).ne'
      have hxne : x ^ B ≠ 0 := hxpowpos.ne'
      field_simp [he, hxne]
    have hdenpos : 0 < 2 * x ^ B := by positivity
    have hdenle : 2 * x ^ B ≤ Real.exp ((ε / 2) * x) := hxAbs x hxabs
    have hexp_le : Real.exp ((theta a - ε) * x) ≤ 1 / p := by
      rw [hinv]
      have hsplit : Real.exp ((theta a - ε) * x) =
          Real.exp ((theta a - ε') * x) / Real.exp ((ε / 2) * x) := by
        rw [← Real.exp_sub]
        congr 1
        dsimp [ε']
        ring
      rw [hsplit]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hdenpos hdenle
    exact hexp_le.trans hAsize
  · intro u hu v hv huv
    exact hAsep u hu v hv huv

/-- Unconditional arbitrary-`B` greedy-separation consequence of Theorem 2. -/
theorem thm2GreedyB (a B : ℝ) (hB : 0 ≤ B) :
    0 ≤ a → a < 1 / 2 - delta → 0 < theta a →
      ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ,
        Config x E →
        ∃ S : Finset ℕ, S ⊆ E ∧ S.card = m2 x ∧
          ∃ A : Finset (S → ℕ), A ⊆ box x a S ∧
            Real.exp ((theta a - ε) * x) ≤ (A.card : ℝ) ∧
            ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
              x ^ B * eta x < |boxSum S u - boxSum S v| :=
  thm2GreedyB_of_thm2 (thm2 a) hB

end

end P312III
