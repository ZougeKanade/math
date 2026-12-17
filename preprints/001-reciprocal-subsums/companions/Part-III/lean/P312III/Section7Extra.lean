import P312III.Statements7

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

/-- Eventually `Z_x ≤ x/2`. -/
lemma eventually_Z_le_half_self :
    ∀ᶠ x : ℝ in atTop, Z x ≤ x / 2 := by
  have hL : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ L x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  have hx1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_ge_atTop 1
  filter_upwards [hL, hx1] with x hLx hx1x
  have hxpos : 0 < x := by linarith
  have hpow : x ^ (1 - delta) ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1x
      (by linarith [delta_pos] : 1 - delta ≤ 1)
    simpa using h
  have hLpow : (2 : ℝ) ≤ (L x) ^ ((3 : ℝ) / 2) := by
    have h1 : L x ≤ (L x) ^ ((3 : ℝ) / 2) := by
      have h := Real.rpow_le_rpow_of_exponent_le
        (by linarith : (1 : ℝ) ≤ L x)
        (by norm_num : (1 : ℝ) ≤ (3 : ℝ) / 2)
      simpa using h
    linarith
  unfold Z
  have hnum : x ^ (1 - delta) / (L x) ^ ((3 : ℝ) / 2) ≤
      x / (L x) ^ ((3 : ℝ) / 2) :=
    div_le_div_of_nonneg_right hpow (by positivity)
  have hden : x / (L x) ^ ((3 : ℝ) / 2) ≤ x / 2 :=
    div_le_div_of_nonneg_left hxpos.le (by norm_num : (0 : ℝ) < 2) hLpow
  exact hnum.trans hden

/-- Under the unproved lower bound `Hyp76`, the upper bound `VUpper c` is
eventually impossible for every `c > 0`. -/
lemma not_vupper_of_hyp76 (h76 : Hyp76) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ E : Finset ℕ, Config x E → ¬ VUpper c x E := by
  rcases h76 with ⟨x76, h76⟩
  have hx76 : ∀ᶠ x : ℝ in atTop, x76 ≤ x := eventually_ge_atTop x76
  have hx1 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x := eventually_ge_atTop 2
  have hZ : ∀ᶠ x : ℝ in atTop, Z x ≤ x / 2 := eventually_Z_le_half_self
  have hlogL : ∀ᶠ x : ℝ in atTop, 1 < c * Real.log (L x) := by
    have hlim : Tendsto (fun x : ℝ => Real.log (L x)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    exact (hlim.const_mul_atTop hc).eventually_gt_atTop 1
  filter_upwards [hx76, hx1, hZ, hlogL] with x hx76x hx1x hZx hlogx
  intro E hE hv
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := L_pos (by linarith)
  have hZpos : 0 < Z x := by
    unfold Z
    exact div_pos (Real.rpow_pos_of_pos hxpos _) (Real.rpow_pos_of_pos hLpos _)
  let Nn : ℕ := occCount (eta x) (Vset x E (lam0 x))
  have hlo : x - Z x ≤ Real.log (Nn : ℝ) := h76 x hx76x E hE
  have hhi : (Nn : ℝ) ≤ Real.exp (x - c * Z x * Real.log (L x)) := by
    have hv0 := hv 0
    have htr : translate (0 : ℝ) (Vset x E (lam0 x)) = Vset x E (lam0 x) := by
      ext y
      simp [translate]
    have hNn : Nn = occCount (eta x) (translate 0 (Vset x E (lam0 x))) := by
      unfold Nn
      rw [htr]
    rw [hNn]
    exact hv0
  have hNpos : (0 : ℝ) < (Nn : ℝ) := by
    by_contra hnot
    have hle : (Nn : ℝ) ≤ 0 := le_of_not_gt hnot
    have hN0 : (Nn : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hN0, Real.log_zero] at hlo
    linarith
  exact no_exclusion_when_c_logL_gt_one hZpos hc hlogx hNpos hlo hhi

/-- If admissible configurations with avoidance exist eventually, then
Proposition 7.1 and `Hyp76` are incompatible. -/
lemma prop71_false_of_hyp76_of_eventually_config
    (h71 : Prop71) (h76 : Hyp76)
    (hEx : ∀ᶠ x : ℝ in atTop, ∃ E : Finset ℕ, ∃ b : ℕ → ℕ,
      Config x E ∧ (∀ p ∈ E, alpha x ≤ (b p : ℝ) / (p : ℝ)) ∧
        Avoids x E b) : False := by
  rcases h71 with ⟨Clo, Chi, Crho, C73, c10,
    hClo, hChi, hCrho, hC73, hc10, x71, h71main, h71W⟩
  have hnv := not_vupper_of_hyp76 h76 hc10
  have hex' : ∀ᶠ x : ℝ in atTop,
      x71 ≤ x ∧ (∀ E : Finset ℕ, Config x E → ¬ VUpper c10 x E) ∧
        (∃ E : Finset ℕ, ∃ b : ℕ → ℕ,
          Config x E ∧ (∀ p ∈ E, alpha x ≤ (b p : ℝ) / (p : ℝ)) ∧
            Avoids x E b) := by
    filter_upwards [eventually_ge_atTop x71, hnv, hEx] with x hx hnvx hExx
    exact ⟨hx, hnvx, hExx⟩
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hex'
  obtain ⟨hx71, hnvX, E, b, hEcfg, hb, havoid⟩ := hX X (le_refl X)
  obtain ⟨r, ρ, hρ, h1, h2, h3, h4, hVup⟩ :=
    h71main X hx71 E hEcfg b hb havoid
  exact hnvX E hEcfg hVup

end

end P312III
