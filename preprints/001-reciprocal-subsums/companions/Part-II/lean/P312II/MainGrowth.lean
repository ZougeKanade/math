module

public import P312II.Growth
public import P312II.FourierAsymptotic
public import P312II.TailProp

@[expose] public section

open scoped BigOperators
open Filter

namespace P312II
noncomputable section

lemma eventually_L_sq_le_Y : ∀ᶠ x : ℝ in atTop, (L x) ^ 2 ≤ Y x := by
  filter_upwards [eventually_ell_add_twenty_le,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      eventually_gt_atTop (0 : ℝ)] with x hdiff hL2 hxpos
  have hL2L : (2 : ℝ) ≤ L x := by simpa [L] using hL2
  have hLpos : 0 < L x := by linarith
  have hell0 : 0 ≤ ell x := Real.log_nonneg (by linarith)
  have hellle : ell x ≤ L x / 8 := by linarith
  have hsq : 4 * (ell x) ^ 2 ≤ 2 * L x * (ell x + 20) := by
    nlinarith [hLpos, hell0, hellle]
  have hBge : 2 * ell x ≤ B x := by
    have h := Real.sqrt_le_sqrt hsq
    have hleft : Real.sqrt (4 * (ell x) ^ 2) = 2 * ell x := by
      rw [show (4 : ℝ) * (ell x) ^ 2 = (2 * ell x) ^ 2 by ring,
        Real.sqrt_sq (by linarith [hell0])]
    rwa [hleft] at h
  have hYeq : Real.exp (2 * ell x) = (L x) ^ 2 := by
    rw [show (2 : ℝ) * ell x = (2 : ℕ) * ell x by norm_num]
    rw [Real.exp_nat_mul]
    have hExpEll : Real.exp (ell x) = L x := by simpa [ell] using Real.exp_log hLpos
    rw [hExpEll]
  unfold Y
  rw [← hYeq]
  exact Real.exp_le_exp.mpr hBge

lemma eventually_tableR0_le_Y : ∀ᶠ x : ℝ in atTop, tableR0 ≤ Y x := by
  filter_upwards [eventually_L_sq_le_Y,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 tableR0))] with x hY hL
  have hL' : max 1 tableR0 ≤ L x := by simpa [L] using hL
  have hL1 : 1 ≤ L x := le_trans (le_max_left _ _) hL'
  have hLt : tableR0 ≤ L x := le_trans (le_max_right _ _) hL'
  have hLl : L x ≤ (L x) ^ 2 := by nlinarith
  exact hLt.trans (hLl.trans hY)

lemma eventually_Y_le_g : ∀ᶠ x : ℝ in atTop, Y x ≤ x / Y x := by
  filter_upwards [eventually_Y_le_sqrt, eventually_gt_atTop (0 : ℝ)] with x hY hx
  have hYpos : 0 < Y x := Real.exp_pos _
  have hsq : (Y x) ^ 2 ≤ x := by
    have h := pow_le_pow_left₀ hYpos.le hY 2
    rwa [Real.sq_sqrt hx.le] at h
  exact (le_div_iff₀ hYpos).mpr (by simpa [pow_two] using hsq)

lemma eventually_tailLinear_data : ∀ᶠ x : ℝ in atTop,
    1000 ≤ x ∧ 1000 ≤ L x ∧ B x ≤ L x / 2 ∧ ell x + 20 ≤ L x / 8 ∧
      (L x) ^ 2 ≤ Y x ∧ tableR0 ≤ Y x ∧ Y x ≤ x / Y x ∧ fourierThreshold ≤ x := by
  have hx1000 : ∀ᶠ x : ℝ in atTop, (1000 : ℝ) ≤ x := eventually_ge_atTop 1000
  have hL1000 : ∀ᶠ x : ℝ in atTop, (1000 : ℝ) ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1000)
  have hF : ∀ᶠ x : ℝ in atTop, fourierThreshold ≤ x := eventually_ge_atTop _
  filter_upwards [hx1000, hL1000, eventually_B_le_half, eventually_ell_add_twenty_le,
    eventually_L_sq_le_Y, eventually_tableR0_le_Y, eventually_Y_le_g, hF] with
    x hx hL hB hll hY hR hle hf
  exact ⟨hx, hL, hB, hll, hY, hR, hle, hf⟩

end
end P312II