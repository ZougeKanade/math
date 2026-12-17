import P312III.Section7Extension

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

@[expose] public section

namespace P312III

open Filter Finset

noncomputable section

/-- Closing `(7.2)+(7.3) → (7.4)` (including the `W` extension) packages the
geometric input `Geom73` into Proposition 7.1. -/
theorem geom73_implies_prop71 (hG : Geom73) : Prop71 := by
  rcases hG with ⟨Clo, Chi, Crho, C73, hClo, hChi, hCrho, hC73, xG, hGmain⟩
  have hV := vupper_of_bounds73 (Chi := Chi) hClo hCrho hC73
  have hRange := eventually_lam0_range
  have hVR : ∀ᶠ x : ℝ in atTop,
      (∀ E : Finset ℕ, ∀ r : ℕ, ∀ ρ : ℝ, 0 < ρ →
        Clo * Z x ≤ (r : ℝ) →
        (r : ℝ) ≤ Chi * x / L x →
        ρ ≤ Crho * (L x) ^ ((3 : ℝ) / 2) →
        (∀ v : ℝ, (occCount (eta x) (translate v (Vset x E (lam0 x))) : ℝ) ≤
          C73 * (Real.exp x / lam0 x) * (28 * lam0 x * ρ) ^ r) →
        VUpper (Clo / 8) x E) ∧
      (x ^ (-(4 / 5 : ℝ)) ≤ lam0 x ∧ lam0 x ≤ 1 / 10) := by
    filter_upwards [hV, hRange] with x hVx hRx
    exact ⟨fun E r ρ hρ hrlo hrhi hrho h73 =>
      hVx E hρ hrlo hrhi hrho h73, hRx⟩
  obtain ⟨xV, hxV⟩ := Filter.eventually_atTop.mp hVR
  refine ⟨Clo, Chi, Crho, C73, Clo / 8,
    hClo, hChi, hCrho, hC73, by positivity, max xG xV, ?_⟩
  constructor
  · intro x hx E hE b hb havoid
    have hxG : xG ≤ x := (le_max_left _ _).trans hx
    have hxV' : xV ≤ x := (le_max_right _ _).trans hx
    obtain ⟨hVE, hRangeX⟩ := hxV x hxV'
    obtain ⟨r, ρ, hρ, hrlo, hrhi, hrho, h73⟩ :=
      hGmain x hxG E hE b hb havoid
    refine ⟨r, ρ, hρ, hrlo, hrhi, hrho, h73, ?_⟩
    apply hVE E r ρ hρ hrlo hrhi hrho
    intro v
    exact h73 (lam0 x) hRangeX.1 hRangeX.2 v
  · intro C1 hC1
    have hW := wupper_of_bounds73 (Chi := Chi) (C1 := C1)
      hClo hCrho hC73 hC1
    obtain ⟨xW, hxW⟩ := Filter.eventually_atTop.mp hW
    obtain ⟨xR, hxR⟩ := Filter.eventually_atTop.mp eventually_lam0_range
    refine ⟨Clo / 16, by positivity, max xW xR, ?_⟩
    intro x hx E hE b hb havoid hlog
    have hx0 : max xG xV ≤ x := (le_max_left _ _).trans hx
    have hxWle : xW ≤ x := by
      have h1 : max xW xR ≤ x := (le_max_right _ _).trans hx
      exact (le_max_left _ _).trans h1
    have hxG : xG ≤ x := (le_max_left _ _).trans hx0
    obtain ⟨r, ρ, hρ, hrlo, hrhi, hrho, h73⟩ :=
      hGmain x hxG E hE b hb havoid
    exact hxW x hxWle E hE hlog (r := r) (ρ := ρ) hρ hrlo hrhi hrho h73

end

end P312III
