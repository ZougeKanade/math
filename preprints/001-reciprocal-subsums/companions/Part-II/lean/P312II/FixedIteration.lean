module

public import P312II.TailIter
public import P312II.TailProp
public import P312.Results

/-! Theorem 1.3: the fixed-iteration tail estimate, for each fixed integer k ≥ 1. -/

@[expose] public section
open scoped BigOperators Classical
open Filter
namespace P312II
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem fixedIterationEstimate (k : ℕ) (hk : 1 ≤ k) : FixedIterationEstimate k := by
  classical
  rcases P312.common_interval with ⟨D0, hD0pos, X0, hI⟩
  let Ccoef : ℝ := 100 * (D0 + 1) ^ 2 + 1024
  let D : ℝ := max (iterC k) (max (Ccoef + 5) (2048 * iterCW k))
  have hDgeC : iterC k ≤ D := le_max_left _ _
  have hDgeInner : max (Ccoef + 5) (2048 * iterCW k) ≤ D := le_max_right _ _
  have hCcoef5D : Ccoef + 5 ≤ D := le_trans (le_max_left _ _) hDgeInner
  have hDgeCW : 2048 * iterCW k ≤ D := le_trans (le_max_right _ _) hDgeInner
  have hDpos : 0 < D := lt_of_lt_of_le (iterC_pos k) hDgeC
  have hL1000ev : ∀ᶠ x : ℝ in atTop, 1000 ≤ L x := by
    have h := Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1000 : ℝ))
    simpa [L] using h
  have hev : ∀ᶠ x : ℝ in atTop,
      X0 ≤ x ∧ 1000 ≤ x ∧ 1000 ≤ L x ∧ fourierThreshold ≤ x ∧
      (∀ y : ℝ, 0 < y → y ≤ Real.sqrt x → iterC k * (L x) ^ (k + 1) ≤ y →
        iterW k x y ≤ x / y ∧
        880 * L x * (2 : ℝ) ^ k ≤ tableCstar * iterW k x y ∧
        (3080 * (10001 : ℝ) ^ k * (L x) ^ (k + 1) + 440 * L x) * (2 : ℝ) ^ k ≤
          30 * iterW k x y ∧
        tableR0 ≤ iterW k x y ∧ 1 ≤ iterW k x y) := by
    filter_upwards [Filter.eventually_ge_atTop X0, Filter.eventually_ge_atTop (1000 : ℝ),
      hL1000ev, Filter.eventually_ge_atTop fourierThreshold, eventually_iterW_data k hk]
      with x hX hx1000 hL1000 hF hdata
    exact ⟨hX, hx1000, hL1000, hF, hdata⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨Xall, hXall⟩
  refine ⟨D, max Xall 1000, hDpos, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1000) (le_max_right _ _)
  intro x hx y hyD hyS A hApos hBad
  rcases hXall x ((le_max_left _ _).trans hx) with ⟨_hX0, hx1000, hL1000, hF, hdata⟩
  have hx1 : 1 ≤ x := by linarith
  have hL1 : 1 ≤ L x := by linarith
  have hL2 : 2 ≤ L x := by linarith
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hpowpos : 0 < (L x) ^ (k + 1) := pow_pos hLpos _
  have hy0 : 0 < y := lt_of_lt_of_le (mul_pos hDpos hpowpos) hyD
  have hCmul : iterC k * (L x) ^ (k + 1) ≤ y :=
    le_trans (mul_le_mul_of_nonneg_right hDgeC hpowpos.le) hyD
  have hkp : 2 ≤ k + 1 := by omega
  have hLpow_ge_sq : (L x) ^ 2 ≤ (L x) ^ (k + 1) :=
    pow_le_pow_right₀ hL1 hkp
  have hLpow_le_y : (L x) ^ (k + 1) ≤ y := by
    have hC1 : (1 : ℝ) ≤ iterC k := by linarith [iterC_ge200 k]
    calc (L x) ^ (k + 1) = 1 * (L x) ^ (k + 1) := by ring
      _ ≤ iterC k * (L x) ^ (k + 1) := mul_le_mul_of_nonneg_right hC1 hpowpos.le
      _ ≤ y := hCmul
  have hyL : (L x) ^ 2 ≤ y := le_trans hLpow_ge_sq hLpow_le_y
  obtain ⟨hWg, hE1, hE2, hWtab, _hWone⟩ := hdata y hy0 hyS hCmul
  have hno : NoTables x y (iterW k x y) :=
    noTables_iter_of_large k hk hx1 hL2 hy0 hyS hCmul hE1 hE2
  have htail : tailMass A y ≤
      100 * (D0 + 1) ^ 2 * x + 2048 * (x / y) * iterW k x y + 1024 * x + 5 := by
    exact tailMass_le_of_noTables (D := D0) (x := x) (y := y) (W := iterW k x y)
      hD0pos hx1000 hL1000 hyL hyS hWg hWtab hF (hI x _hX0) hno hBad
  let G : ℝ := Real.rpow (x / y) (1 + 1 / ((k : ℝ) + 1)) *
    Real.rpow (L x) (1 + (k : ℝ) / 2)
  have hgpos : 0 < x / y := div_pos hxpos hy0
  have hrpow_g_add :
      Real.rpow (x / y) (1 + 1 / ((k : ℝ) + 1)) =
        (x / y) * Real.rpow (x / y) (1 / ((k : ℝ) + 1)) := by
    have h := Real.rpow_add hgpos (1 : ℝ) (1 / ((k : ℝ) + 1))
    rw [Real.rpow_one] at h
    exact h
  have hterm : 2048 * (x / y) * iterW k x y = 2048 * iterCW k * G := by
    dsimp only [G]
    unfold iterW
    rw [hrpow_g_add]
    ring
  have hbound1 : tailMass A y ≤ Ccoef * x + 2048 * iterCW k * G + 5 := by
    calc tailMass A y ≤ 100 * (D0 + 1) ^ 2 * x + 2048 * (x / y) * iterW k x y + 1024 * x + 5 := htail
      _ = Ccoef * x + 2048 * iterCW k * G + 5 := by
        rw [hterm]
        dsimp [Ccoef]
        ring
  have hlin : Ccoef * x + 5 ≤ D * x := by
    have h5 : (5 : ℝ) ≤ 5 * x := by nlinarith
    have hmul : (Ccoef + 5) * x ≤ D * x :=
      mul_le_mul_of_nonneg_right hCcoef5D hxpos.le
    nlinarith [hmul, h5]
  have hGnonneg : 0 ≤ G := by
    dsimp only [G]
    exact mul_nonneg (Real.rpow_nonneg hgpos.le _) (Real.rpow_nonneg hLpos.le _)
  have hGbound : 2048 * iterCW k * G ≤ D * G := by
    exact mul_le_mul_of_nonneg_right hDgeCW hGnonneg
  have hsum : tailMass A y ≤ D * (x + G) := by
    calc tailMass A y ≤ Ccoef * x + 2048 * iterCW k * G + 5 := hbound1
      _ = (Ccoef * x + 5) + 2048 * iterCW k * G := by ring
      _ ≤ D * x + D * G := add_le_add hlin hGbound
      _ = D * (x + G) := by ring
  simpa [G] using hsum

end
end P312II
