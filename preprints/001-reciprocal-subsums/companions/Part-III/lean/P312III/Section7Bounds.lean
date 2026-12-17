import P312III.Statements7
import P312III.Asym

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

/-- Eventual absorption of `C L^2` by `exp (a Z log L)`, uniformly for fixed
positive constants `a, C`. -/
lemma eventually_const_mul_L_sq_le_exp_Z_logL {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * (L x) ^ 2 ≤ Real.exp (a * Z x * Real.log (L x)) := by
  have hδpos : 0 < delta := by unfold delta; norm_num
  have hδ1 : 0 < 1 - delta := by unfold delta; norm_num
  have hlogpow : ∀ᶠ x : ℝ in atTop, (L x) ^ 5 ≤ x ^ (1 - delta) := by
    have h := eventually_log_pow_le_mul_rpow (n := 5) (s := 1 - delta) (c := 1) hδ1 one_pos
    filter_upwards [h] with x hx
    simpa using hx
  have hlogLle : ∀ᶠ x : ℝ in atTop, Real.log (L x) ≤ (1 / 4 : ℝ) * L x :=
    eventually_log_L_le_mul (by norm_num)
  have hx1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_one_le_x
  have hLpos : ∀ᶠ x : ℝ in atTop, 0 < L x := eventually_L_pos
  have hLge1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ L x := eventually_L_ge_one
  have hLgeE : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1))
  have hLgeInvA : ∀ᶠ x : ℝ in atTop, 1 / a ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 / a))
  have hLgeLogC : ∀ᶠ x : ℝ in atTop, 2 * max 0 (Real.log C) + 8 ≤ L x :=
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (2 * max 0 (Real.log C) + 8))
  filter_upwards [hlogpow, hlogLle, hx1, hLpos, hLge1, hLgeE, hLgeInvA, hLgeLogC]
    with x hpow hlogL hx1 hLpos hL1 hLe hLinv hLC
  have hx0 : 0 < x := by linarith
  have hlogLnonneg : 0 ≤ Real.log (L x) := Real.log_nonneg hL1
  have hlogL1 : 1 ≤ Real.log (L x) := by
    have := Real.log_le_log (Real.exp_pos 1) hLe
    rwa [Real.log_exp] at this
  have hlogL_le : Real.log (L x) ≤ L x / 4 := by linarith
  have hL2pos : 0 < (L x) ^ 2 := by positivity
  have hlog_le : Real.log (C * (L x) ^ 2) ≤ L x := by
    have hlogC : Real.log C ≤ max 0 (Real.log C) := le_max_right _ _
    have hLC' : Real.log C ≤ L x / 2 := by linarith
    have hlog2L : 2 * Real.log (L x) ≤ L x / 2 := by linarith
    calc
      Real.log (C * (L x) ^ 2) = Real.log C + Real.log ((L x) ^ 2) := by
        rw [Real.log_mul hC.ne' (by positivity)]
      _ = Real.log C + 2 * Real.log (L x) := by
        rw [Real.log_pow]
        norm_num
      _ ≤ L x := by linarith
  have hL2_le_x45 : (L x) ^ 2 ≤ x ^ ((4 : ℝ) / 5) := by
    have hxpowpos : 0 < x ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hx0 _
    have hlogx : Real.log (x ^ ((4 : ℝ) / 5)) = (4 / 5 : ℝ) * Real.log x := by
      rw [Real.log_rpow hx0]
    have hlogL2 : Real.log ((L x) ^ 2) = 2 * Real.log (L x) := by
      rw [Real.log_pow]; norm_num
    have hlogineq : Real.log ((L x) ^ 2) ≤ Real.log (x ^ ((4 : ℝ) / 5)) := by
      rw [hlogL2, hlogx]
      have hxlog : Real.log x = L x := rfl
      rw [hxlog]
      nlinarith
    exact (Real.log_le_log_iff hL2pos hxpowpos).mp hlogineq
  have hZlog : (L x) ^ 3 ≤ Z x * Real.log (L x) := by
    have hL45pos : 0 < x ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hx0 _
    have hL23 : (L x) ^ ((3 : ℝ) / 2) ≤ (L x) ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (3 : ℝ) / 2 ≤ 2)
      have h2 : (L x) ^ (2 : ℝ) = (L x) ^ 2 := Real.rpow_natCast _ 2
      rwa [h2] at h
    have hdenpos : 0 < (L x) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hLpos _
    have hxpowpos : 0 < x ^ (1 - delta) := Real.rpow_pos_of_pos hx0 _
    have hden2pos : 0 < (L x) ^ 2 := hL2pos
    have hfrac1 : (L x) ^ 5 / (L x) ^ 2 ≤ x ^ (1 - delta) / (L x) ^ 2 :=
      div_le_div_of_nonneg_right hpow hden2pos.le
    have hfrac2 : x ^ (1 - delta) / (L x) ^ 2 ≤ x ^ (1 - delta) / (L x) ^ ((3 : ℝ) / 2) :=
      div_le_div_of_nonneg_left hxpowpos.le hdenpos hL23
    have hL3 : (L x) ^ 3 = (L x) ^ 5 / (L x) ^ 2 := by
      field_simp [hLpos.ne']
    have hZge : (L x) ^ 3 ≤ Z x := by
      unfold Z
      rw [hL3]
      exact hfrac1.trans hfrac2
    have hlog_nonneg : 0 ≤ Real.log (L x) := hlogLnonneg
    have hlog_ge1 : 1 ≤ Real.log (L x) := hlogL1
    calc
      (L x) ^ 3 = (L x) ^ 3 * 1 := by ring
      _ ≤ (L x) ^ 3 * Real.log (L x) :=
        mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
      _ ≤ Z x * Real.log (L x) :=
        mul_le_mul_of_nonneg_right hZge hlog_nonneg
  have haL : 1 ≤ a * L x := by
    have := (div_le_iff₀ ha).mp hLinv
    simpa [mul_comm] using this
  have hL_le_aZlog : L x ≤ a * (Z x * Real.log (L x)) := by
    have hL2 : L x ≤ (L x) ^ 2 := by nlinarith [hL1]
    have hL3 : (L x) ^ 2 ≤ a * (L x) ^ 3 := by
      have h := mul_le_mul_of_nonneg_right haL (sq_nonneg (L x))
      nlinarith [h]
    have hZlog' : (L x) ^ 3 ≤ Z x * Real.log (L x) := hZlog
    calc
      L x ≤ (L x) ^ 2 := hL2
      _ ≤ a * (L x) ^ 3 := hL3
      _ ≤ a * (Z x * Real.log (L x)) := mul_le_mul_of_nonneg_left hZlog' ha.le
  calc
    C * (L x) ^ 2 = Real.exp (Real.log (C * (L x) ^ 2)) :=
      (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (L x) := Real.exp_le_exp.mpr hlog_le
    _ ≤ Real.exp (a * Z x * Real.log (L x)) := by
      apply Real.exp_le_exp.mpr
      have h := hL_le_aZlog
      calc L x ≤ a * (Z x * Real.log (L x)) := h
        _ = a * Z x * Real.log (L x) := by ring

/-- The `V` part of (7.4) follows from the data (7.2)+(7.3) alone. -/
lemma vupper_of_bounds73 {Clo Chi Crho C73 : ℝ}
    (hClo : 0 < Clo) (hCrho : 0 < Crho) (hC73 : 0 < C73) :
    ∀ᶠ x : ℝ in atTop, ∀ (E : Finset ℕ) {r : ℕ} {ρ : ℝ},
      0 < ρ →
      Clo * Z x ≤ (r : ℝ) →
      (r : ℝ) ≤ Chi * x / L x →
      ρ ≤ Crho * (L x) ^ ((3 : ℝ) / 2) →
      (∀ v : ℝ, (occCount (eta x) (translate v (Vset x E (lam0 x))) : ℝ) ≤
        C73 * (Real.exp x / lam0 x) * (28 * lam0 x * ρ) ^ r) →
      VUpper (Clo / 8) x E := by
  have hAbs := eventually_const_mul_L_sq_le_exp_Z_logL (C := C73) (a := Clo / 16)
    hC73 (by positivity)
  have hLpos : ∀ᶠ x : ℝ in atTop, 0 < L x := eventually_L_pos
  have hL1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ L x := eventually_L_ge_one
  have hx1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_one_le_x
  have hL14 : ∀ᶠ x : ℝ in atTop, 28 * Crho ≤ Real.exp ((1 / 4 : ℝ) * Real.log (L x)) := by
    have hloglim : Tendsto (fun x : ℝ => Real.log (L x)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have h : ∀ᶠ x : ℝ in atTop,
        Real.log (max 1 (28 * Crho)) ≤ (1 / 4 : ℝ) * Real.log (L x) := by
      have h1 := (hloglim.eventually (eventually_ge_atTop (4 * Real.log (max 1 (28 * Crho)))))
      filter_upwards [h1] with x hx
      nlinarith
    filter_upwards [h] with x hx
    have hKpos : 0 < max 1 (28 * Crho) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hKle : max 1 (28 * Crho) ≤ Real.exp ((1 / 4 : ℝ) * Real.log (L x)) := by
      exact (Real.log_le_iff_le_exp hKpos).mp hx
    exact (le_max_right _ _).trans hKle
  filter_upwards [hAbs, hLpos, hL1, hx1, hL14] with x hAbsx hLpos hL1 hx1 hL14
  intro E r ρ hρpos hrlo hrhi hrho h73
  have hx0 : 0 < x := by linarith
  have hll_nonneg : 0 ≤ Real.log (L x) := Real.log_nonneg hL1
  let ll := Real.log (L x)
  have hlam0 : lam0 x = Real.exp (-2 * ll) := by
    unfold lam0
    rw [Real.rpow_def_of_pos hLpos]
    congr 1
    dsimp [ll]
    ring
  have hL32 : (L x) ^ ((3 : ℝ) / 2) = Real.exp ((3 / 2 : ℝ) * ll) := by
    rw [Real.rpow_def_of_pos hLpos]
    congr 1
    dsimp [ll]
    ring
  have hL2exp : (L x) ^ 2 = Real.exp (2 * ll) := by
    calc
      (L x) ^ 2 = (Real.exp ll) ^ 2 := by rw [Real.exp_log hLpos]
      _ = Real.exp (2 * ll) := by
        rw [← Real.exp_nat_mul]
        norm_num
  have hdiv : Real.exp x / lam0 x = Real.exp x * (L x) ^ 2 := by
    calc
      Real.exp x / lam0 x = Real.exp x * (Real.exp (-2 * ll))⁻¹ := by
        rw [hlam0, div_eq_mul_inv]
      _ = Real.exp x * Real.exp (-(-2 * ll)) := by
        rw [← Real.exp_neg (-2 * ll)]
      _ = Real.exp x * Real.exp (2 * ll) := by
        congr 2
        ring
      _ = Real.exp x * (L x) ^ 2 := by rw [hL2exp]
  have hbase_nn : 0 ≤ 28 * lam0 x * ρ := by
    have hlpos : 0 < lam0 x := by rw [hlam0]; positivity
    positivity
  have hbase_le : 28 * lam0 x * ρ ≤ Real.exp (-(1 / 4 : ℝ) * ll) := by
    have hρle : ρ ≤ Crho * Real.exp ((3 / 2 : ℝ) * ll) := by
      simpa [hL32, ll] using hrho
    have hstep : 28 * lam0 x * ρ ≤
        28 * Real.exp (-2 * ll) * (Crho * Real.exp ((3 / 2 : ℝ) * ll)) := by
      have hlam_pos : 0 < lam0 x := by rw [hlam0]; positivity
      have h1 : 28 * lam0 x ≤ 28 * Real.exp (-2 * ll) := by
        rw [hlam0]
      exact mul_le_mul h1 hρle hρpos.le (by positivity)
    have heq : 28 * Real.exp (-2 * ll) * (Crho * Real.exp ((3 / 2 : ℝ) * ll)) =
        (28 * Crho) * Real.exp (-(1 / 2 : ℝ) * ll) := by
      have hexp : Real.exp (-2 * ll) * Real.exp ((3 / 2 : ℝ) * ll) =
          Real.exp (-(1 / 2 : ℝ) * ll) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        28 * Real.exp (-2 * ll) * (Crho * Real.exp ((3 / 2 : ℝ) * ll)) =
            28 * Crho * (Real.exp (-2 * ll) * Real.exp ((3 / 2 : ℝ) * ll)) := by ring
        _ = 28 * Crho * Real.exp (-(1 / 2 : ℝ) * ll) := by rw [hexp]
    have hstep2 : (28 * Crho) * Real.exp (-(1 / 2 : ℝ) * ll) ≤
        Real.exp ((1 / 4 : ℝ) * ll) * Real.exp (-(1 / 2 : ℝ) * ll) := by
      exact mul_le_mul_of_nonneg_right hL14 (Real.exp_pos _).le
    have hcombine : Real.exp ((1 / 4 : ℝ) * ll) * Real.exp (-(1 / 2 : ℝ) * ll) =
        Real.exp (-(1 / 4 : ℝ) * ll) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      28 * lam0 x * ρ ≤ 28 * Real.exp (-2 * ll) * (Crho * Real.exp ((3 / 2 : ℝ) * ll)) := hstep
      _ = (28 * Crho) * Real.exp (-(1 / 2 : ℝ) * ll) := heq
      _ ≤ Real.exp ((1 / 4 : ℝ) * ll) * Real.exp (-(1 / 2 : ℝ) * ll) := hstep2
      _ = Real.exp (-(1 / 4 : ℝ) * ll) := hcombine
  have hpow_le : (28 * lam0 x * ρ) ^ r ≤ Real.exp (-(1 / 4 : ℝ) * ll * (r : ℝ)) := by
    calc
      (28 * lam0 x * ρ) ^ r ≤ (Real.exp (-(1 / 4 : ℝ) * ll)) ^ r :=
        pow_le_pow_left₀ hbase_nn hbase_le r
      _ = Real.exp ((r : ℝ) * (-(1 / 4 : ℝ) * ll)) := by
        rw [Real.exp_nat_mul]
      _ = Real.exp (-(1 / 4 : ℝ) * ll * (r : ℝ)) := by
        congr 1
        ring
  have hZpos : 0 < Z x := by
    unfold Z
    apply div_pos (Real.rpow_pos_of_pos hx0 _)
    exact Real.rpow_pos_of_pos hLpos _
  have hrlo_nn : 0 ≤ Clo * Z x := mul_nonneg hClo.le hZpos.le
  have hpow_le2 : Real.exp (-(1 / 4 : ℝ) * ll * (r : ℝ)) ≤
      Real.exp (-(Clo / 4) * Z x * ll) := by
    apply Real.exp_le_exp.mpr
    have hrlo' : Clo * Z x * ll ≤ (r : ℝ) * ll :=
      mul_le_mul_of_nonneg_right hrlo hll_nonneg
    nlinarith
  have hNv : ∀ v : ℝ,
      (occCount (eta x) (translate v (Vset x E (lam0 x))) : ℝ) ≤
        C73 * (Real.exp x * (L x) ^ 2) * Real.exp (-(Clo / 4) * Z x * ll) := by
    intro v
    have h1 := h73 v
    rw [hdiv] at h1
    have h2 : C73 * (Real.exp x * (L x) ^ 2) * (28 * lam0 x * ρ) ^ r ≤
        C73 * (Real.exp x * (L x) ^ 2) * Real.exp (-(Clo / 4) * Z x * ll) := by
      have hpos : 0 ≤ C73 * (Real.exp x * (L x) ^ 2) := by positivity
      exact mul_le_mul_of_nonneg_left (hpow_le.trans hpow_le2) hpos
    exact h1.trans h2
  intro v
  have h1 := hNv v
  have hAbs' : C73 * (L x) ^ 2 ≤ Real.exp ((Clo / 16) * Z x * ll) := by
    simpa [ll, mul_assoc] using hAbsx
  have hpos_exp : 0 ≤ Real.exp x := (Real.exp_pos _).le
  calc
    (occCount (eta x) (translate v (Vset x E (lam0 x))) : ℝ) ≤
        C73 * (Real.exp x * (L x) ^ 2) * Real.exp (-(Clo / 4) * Z x * ll) := h1
    _ = Real.exp x * (C73 * (L x) ^ 2) * Real.exp (-(Clo / 4) * Z x * ll) := by ring
    _ ≤ Real.exp x * Real.exp ((Clo / 16) * Z x * ll) *
          Real.exp (-(Clo / 4) * Z x * ll) := by
      have h2 : Real.exp x * (C73 * (L x) ^ 2) ≤
          Real.exp x * Real.exp ((Clo / 16) * Z x * ll) :=
        mul_le_mul_of_nonneg_left hAbs' hpos_exp
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp x * (Real.exp ((Clo / 16) * Z x * ll) *
          Real.exp (-(Clo / 4) * Z x * ll)) := by ring
    _ = Real.exp x * Real.exp (((Clo / 16) * Z x * ll) + (-(Clo / 4) * Z x * ll)) := by
      rw [← Real.exp_add]
    _ = Real.exp (x + (((Clo / 16) * Z x * ll) + (-(Clo / 4) * Z x * ll))) := by
      rw [← Real.exp_add]
    _ ≤ Real.exp (x - (Clo / 8) * Z x * ll) := by
      apply Real.exp_le_exp.mpr
      have hT : 0 ≤ Z x * ll := mul_nonneg hZpos.le hll_nonneg
      nlinarith

/-- Eventually `lam0 x` lies in the range required by (7.3). -/
lemma eventually_lam0_range :
    ∀ᶠ x : ℝ in atTop, x ^ (-(4 / 5 : ℝ)) ≤ lam0 x ∧ lam0 x ≤ 1 / 10 := by
  have hLpos : ∀ᶠ x : ℝ in atTop, 0 < L x := eventually_L_pos
  have hLge : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4)
  have hx1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_one_le_x
  have hlogLle : ∀ᶠ x : ℝ in atTop, Real.log (L x) ≤ (1 / 4 : ℝ) * L x :=
    eventually_log_L_le_mul (by norm_num)
  filter_upwards [hLpos, hLge, hx1, hlogLle] with x hLpos hLge hx1 hlogLle
  have hx0 : 0 < x := by linarith
  have hL2pos : 0 < (L x) ^ 2 := by positivity
  have hlam0_eq : lam0 x = ((L x) ^ 2)⁻¹ := by
    unfold lam0
    rw [Real.rpow_neg hLpos.le]
    rw [← Real.rpow_natCast]
    norm_num
  have hL2_le_x45 : (L x) ^ 2 ≤ x ^ ((4 : ℝ) / 5) := by
    have hlogL2 : Real.log ((L x) ^ 2) = 2 * Real.log (L x) := by
      rw [Real.log_pow]; norm_num
    have hlogx : Real.log (x ^ ((4 : ℝ) / 5)) = (4 / 5 : ℝ) * Real.log x := by
      rw [Real.log_rpow hx0]
    have hxlog : Real.log x = L x := rfl
    have hineq : Real.log ((L x) ^ 2) ≤ Real.log (x ^ ((4 : ℝ) / 5)) := by
      rw [hlogL2, hlogx, hxlog]
      nlinarith
    exact (Real.log_le_log_iff hL2pos (Real.rpow_pos_of_pos hx0 _)).mp hineq
  have hle1 : x ^ (-(4 / 5 : ℝ)) ≤ lam0 x := by
    have hxpow : x ^ (-(4 / 5 : ℝ)) = (x ^ ((4 : ℝ) / 5))⁻¹ := by
      rw [Real.rpow_neg hx0.le]
    rw [hxpow, hlam0_eq, inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hL2pos hL2_le_x45
  have hle2 : lam0 x ≤ 1 / 10 := by
    rw [hlam0_eq]
    have hL2ge : (10 : ℝ) ≤ (L x) ^ 2 := by nlinarith
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) hL2ge
  exact ⟨hle1, hle2⟩

end

end P312III
