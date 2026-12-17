import P312III.Discrete41

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

@[expose] public section

namespace P312III

open Filter Finset

noncomputable section

/-- Discrete Lemma 4.1 for arbitrary fixed `a, ρ, CH, CU`: for every
`ε > 0`, eventually the number of eligible integers is at most
`exp((1-θ(a)+ε)x)`. -/
theorem discrete_frequency_count {a ρ CH CU : ℝ}
    (ha0 : 0 ≤ a) (ha : a < 1 / 2 - delta)
    (hρ0 : 0 < ρ) (hCH : 0 < CH) (hCU : 0 < CU) :
    ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ E : Finset ℕ, Config x E → ∀ H U : ℝ,
        0 ≤ H → 0 ≤ U → H ≤ CH * x ^ (1 + a) * (L x) ^ 2 →
        U ≤ CU * Real.exp x →
        ((eligibleFin E H U ρ).card : ℝ) ≤
          Real.exp (((1 - theta a) + ε) * x) := by
  intro ε hε
  obtain ⟨t, v, D, C, ht, htlt, hv, hvlt, hD, hDv, hC, hFexp, hCbig⟩ :=
    exists_discrete41_params ha0 ha hε
  have h_ev := eligibleFin_card_eventually (a := a) (ρ := ρ) (ε := ε)
    (CH := CH) (CU := CU) (t := t) (v := v) (D := D) (C := C)
    ha0 ha hρ0 hCH hCU hε ht htlt hv hvlt hD hDv hC hFexp hCbig
  rw [Filter.eventually_atTop] at h_ev
  exact h_ev

end

end P312III
