module

public import P312II.TailIterConst
public import P312II.RankIter
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Fixed-iteration tail estimate: analytic preliminaries. -/

@[expose] public section
open scoped BigOperators Classical
open Filter
namespace P312II
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

lemma eventually_const_mul_pow_le_exp {c : ℝ} (hc : 0 < c) (A : ℝ) (n : ℕ) :
    ∀ᶠ u : ℝ in atTop, A * u ^ n ≤ Real.exp (c * u) := by
  by_cases hA : A ≤ 0
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
    have hp : 0 ≤ u ^ n := pow_nonneg hu n
    exact (mul_nonpos_of_nonpos_of_nonneg hA hp).trans (Real.exp_pos _).le
  · have hApos : 0 < A := lt_of_not_ge hA
    let M : ℝ := A / c ^ n
    have hcne : c ^ n ≠ 0 := by positivity
    have htend : Tendsto (fun u : ℝ => c * u) atTop atTop :=
      tendsto_id.const_mul_atTop hc
    have ht := (Real.tendsto_exp_div_pow_atTop n).comp htend
    have hge : ∀ᶠ u : ℝ in atTop, M ≤ Real.exp (c * u) / (c * u) ^ n :=
      ht.eventually (Filter.eventually_ge_atTop M)
    filter_upwards [hge, Filter.eventually_gt_atTop (0 : ℝ)] with u hu hu0
    have hcnu : 0 < (c * u) ^ n := pow_pos (mul_pos hc hu0) n
    have hmul : M * (c * u) ^ n ≤ Real.exp (c * u) :=
      (le_div_iff₀ hcnu).mp hu
    have hcalc : M * (c * u) ^ n = A * u ^ n := by
      dsimp [M]
      rw [mul_pow]
      field_simp [hc.ne', hcne]
    rwa [hcalc] at hmul

lemma rpow_iterExponent_le_pow_succ {u : ℝ} (hu : 1 ≤ u) (k : ℕ) :
    Real.rpow u (1 + (k : ℝ) / 2) ≤ u ^ (k + 1) := by
  have hge : (1 : ℝ) + (k : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hle := Real.rpow_le_rpow_of_exponent_le hu hge
  have hcast : u ^ ((k + 1 : ℕ) : ℝ) = u ^ (k + 1) := Real.rpow_natCast u (k + 1)
  exact hle.trans_eq hcast

lemma sqrt_eq_exp_half {x : ℝ} (hx : 0 < x) : Real.sqrt x = Real.exp (L x / 2) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  calc Real.sqrt x = Real.exp (Real.log (Real.sqrt x)) := (Real.exp_log hsx).symm
    _ = Real.exp (L x / 2) := by rw [Real.log_sqrt hx.le]; rfl

lemma iterW_pos (k : ℕ) (x y : ℝ) (hg : 0 < x / y) (hL : 0 < L x) : 0 < iterW k x y := by
  unfold iterW
  have hcw := iterCW_pos k
  have hr1 : 0 < Real.rpow (x / y) (1 / ((k : ℝ) + 1)) := Real.rpow_pos_of_pos hg _
  have hr2 : 0 < Real.rpow (L x) (1 + (k : ℝ) / 2) := Real.rpow_pos_of_pos hL _
  exact mul_pos (mul_pos hcw hr1) hr2

lemma iterateW_ge_L_mul {k : ℕ} {x y : ℝ} (hx : 0 < x) (hL1 : 1 ≤ L x)
    (hg1 : 1 ≤ x / y) : L x ≤ iterW k x y := by
  unfold iterW
  change L x ≤ iterCW k * (x / y) ^ (1 / ((k : ℝ) + 1)) * (L x) ^ (1 + (k : ℝ) / 2)
  have hcw := one_le_iterCW k
  have hpos : 0 < L x := by linarith
  have hq : (L x) ^ (1 + (k : ℝ) / 2) = L x * (L x) ^ ((k : ℝ) / 2) := by
    rw [Real.rpow_add hpos, Real.rpow_one]
  have hr : 1 ≤ (L x) ^ ((k : ℝ) / 2) := by
    exact Real.one_le_rpow hL1 (by positivity)
  have hg : 1 ≤ (x / y) ^ (1 / ((k : ℝ) + 1)) := by
    exact Real.one_le_rpow hg1 (by positivity)
  rw [hq]
  have hA : 1 ≤ iterCW k * (x / y) ^ (1 / ((k : ℝ) + 1)) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ iterCW k * (x / y) ^ (1 / ((k : ℝ) + 1)) := mul_le_mul hcw hg zero_le_one (by positivity)
  have hB : L x ≤ L x * (L x) ^ ((k : ℝ) / 2) := by
    have := mul_le_mul_of_nonneg_left hr hpos.le
    simpa using this
  have hA0 : 0 ≤ iterCW k * (x / y) ^ (1 / ((k : ℝ) + 1)) := by linarith
  have hprod := mul_le_mul hA hB hpos.le hA0
  calc L x = 1 * L x := by ring
    _ ≤ (iterCW k * (x / y) ^ (1 / ((k : ℝ) + 1))) * (L x * (L x) ^ ((k : ℝ) / 2)) := hprod
    _ = iterCW k * (x / y) ^ (1 / ((k : ℝ) + 1)) * (L x * (L x) ^ ((k : ℝ) / 2)) := by ring


lemma iterW_lower_exp_q (k : ℕ) {x y : ℝ} (hxpos : 0 < x) (hL1 : 1 ≤ L x)
    (hypos : 0 < y) (hyS : y ≤ Real.sqrt x) :
    Real.exp ((1 / (2 * ((k : ℝ) + 1))) * L x) * Real.rpow (L x) (1 + (k : ℝ) / 2) ≤
      iterW k x y := by
  have hsqrtpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hgpos : 0 < x / y := by positivity
  have hstrong : Real.sqrt x ≤ x / y := by
    rw [le_div_iff₀ hypos]
    exact (mul_le_mul_of_nonneg_left hyS hsqrtpos.le).trans_eq (Real.mul_self_sqrt hxpos.le)
  have hgpow : Real.exp ((1 / (2 * ((k : ℝ) + 1))) * L x) ≤
      Real.rpow (x / y) (1 / ((k : ℝ) + 1)) := by
    have hxEq : Real.rpow (Real.sqrt x) (1 / ((k : ℝ) + 1)) =
        Real.exp ((1 / (2 * ((k : ℝ) + 1))) * L x) := by
      rw [sqrt_eq_exp_half hxpos]
      change (Real.exp (L x / 2)) ^ (1 / ((k : ℝ) + 1)) = _
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      field_simp
    rw [← hxEq]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg x) hstrong (by positivity)
  have hLpos : 0 < L x := by linarith
  have hgpowpos : 0 ≤ Real.rpow (x / y) (1 / ((k : ℝ) + 1)) :=
    (Real.rpow_pos_of_pos hgpos _).le
  have hLqpos : 0 ≤ Real.rpow (L x) (1 + (k : ℝ) / 2) :=
    (Real.rpow_pos_of_pos hLpos _).le
  have hmul : Real.exp ((1 / (2 * ((k : ℝ) + 1))) * L x) * Real.rpow (L x) (1 + (k : ℝ) / 2) ≤
      Real.rpow (x / y) (1 / ((k : ℝ) + 1)) * Real.rpow (L x) (1 + (k : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right hgpow hLqpos
  unfold iterW
  change Real.exp ((1 / (2 * ((k : ℝ) + 1))) * L x) * (L x) ^ (1 + (k : ℝ) / 2) ≤
    iterCW k * (x / y) ^ (1 / ((k : ℝ) + 1)) * (L x) ^ (1 + (k : ℝ) / 2)
  have hzc : 0 ≤ Real.rpow (x / y) (1 / ((k : ℝ) + 1)) * Real.rpow (L x) (1 + (k : ℝ) / 2) :=
    mul_nonneg hgpowpos (Real.rpow_pos_of_pos hLpos _).le
  have hcw := one_le_iterCW k
  have hmulCW : Real.rpow (x / y) (1 / ((k : ℝ) + 1)) * Real.rpow (L x) (1 + (k : ℝ) / 2) ≤
      iterCW k * Real.rpow (x / y) (1 / ((k : ℝ) + 1)) * Real.rpow (L x) (1 + (k : ℝ) / 2) := by
    calc Real.rpow (x / y) (1 / ((k : ℝ) + 1)) * Real.rpow (L x) (1 + (k : ℝ) / 2)
        = 1 * (Real.rpow (x / y) (1 / ((k : ℝ) + 1)) * Real.rpow (L x) (1 + (k : ℝ) / 2)) := by ring
      _ ≤ iterCW k * (Real.rpow (x / y) (1 / ((k : ℝ) + 1)) * Real.rpow (L x) (1 + (k : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hcw hzc
      _ = iterCW k * Real.rpow (x / y) (1 / ((k : ℝ) + 1)) * Real.rpow (L x) (1 + (k : ℝ) / 2) := by ring
  exact hmul.trans hmulCW


lemma eventually_iterW_data (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 0 < y → y ≤ Real.sqrt x →
      iterC k * (L x) ^ (k + 1) ≤ y →
      iterW k x y ≤ x / y ∧
      880 * L x * (2 : ℝ) ^ k ≤ tableCstar * iterW k x y ∧
      (3080 * (10001 : ℝ) ^ k * (L x) ^ (k + 1) + 440 * L x) * (2 : ℝ) ^ k ≤
        30 * iterW k x y ∧
      tableR0 ≤ iterW k x y ∧
      1 ≤ iterW k x y := by
  let c : ℝ := 1 / (2 * ((k : ℝ) + 1))
  let d : ℝ := (k : ℝ) / (2 * ((k : ℝ) + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  let Adata : ℝ := 4000 * (10001 : ℝ) ^ k * (2 : ℝ) ^ k + 440 * (2 : ℝ) ^ k
  let A1 : ℝ := 880 * (2 : ℝ) ^ k / tableCstar
  have hD0 := eventually_const_mul_pow_le_exp hd (iterCW k) (k + 1)
  have hDmap : ∀ᶠ x : ℝ in atTop, iterCW k * (L x) ^ (k + 1) ≤ Real.exp (d * L x) := by
    have h := Real.tendsto_log_atTop.eventually hD0
    simpa [L] using h
  have hC0 := eventually_const_mul_pow_le_exp hc Adata (k + 1)
  have hCmap : ∀ᶠ x : ℝ in atTop, Adata * (L x) ^ (k + 1) ≤ Real.exp (c * L x) := by
    have h := Real.tendsto_log_atTop.eventually hC0
    simpa [L] using h
  have h10 := eventually_const_mul_pow_le_exp hc A1 0
  have h1map : ∀ᶠ x : ℝ in atTop, A1 ≤ Real.exp (c * L x) := by
    have h := Real.tendsto_log_atTop.eventually h10
    filter_upwards [h] with x hx
    simpa [L] using hx
  have hL1ev : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := by
    have h := Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))
    simpa [L] using h
  have hR0ev : ∀ᶠ x : ℝ in atTop, tableR0 ≤ L x := by
    have h := Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop tableR0)
    simpa [L] using h
  filter_upwards [hDmap, hCmap, h1map, hL1ev, hR0ev, Filter.eventually_ge_atTop (1 : ℝ)]
    with x hdomD hdomC hdom1 hL1 hLr0 hx1
  intro y hypos hyS _hyD
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hsqrtpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hsqrtle : Real.sqrt x ≤ x := by
    have hle : x ≤ x ^ 2 := by nlinarith [hx1]
    have := Real.sqrt_le_sqrt hle
    simpa [Real.sqrt_sq hxpos.le] using this
  have hg1 : 1 ≤ x / y := by
    rw [le_div_iff₀ hypos]
    nlinarith [hyS, hsqrtle, hx1]
  have hgstrong : Real.sqrt x ≤ x / y := by
    rw [le_div_iff₀ hypos]
    exact (mul_le_mul_of_nonneg_left hyS hsqrtpos.le).trans_eq (Real.mul_self_sqrt hxpos.le)
  have hgpos : 0 < x / y := by positivity
  have hkn : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnon : 0 ≤ 1 - 1 / ((k : ℝ) + 1) := by
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hkn]
      linarith
    linarith
  have hpowg : Real.exp (d * L x) ≤ (x / y) ^ (1 - 1 / ((k : ℝ) + 1)) := by
    have hxEq : Real.rpow (Real.sqrt x) (1 - 1 / ((k : ℝ) + 1)) = Real.exp (d * L x) := by
      rw [sqrt_eq_exp_half hxpos]
      change (Real.exp (L x / 2)) ^ (1 - 1 / ((k : ℝ) + 1)) = _
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      dsimp [d]
      field_simp
      ring
    rw [← hxEq]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg x) hgstrong hnon
  have hCWq : iterCW k * (L x) ^ (1 + (k : ℝ) / 2) ≤ Real.exp (d * L x) := by
    have hA := rpow_iterExponent_le_pow_succ hL1 k
    have hm := mul_le_mul_of_nonneg_left hA (iterCW_pos k).le
    exact hm.trans hdomD
  have hWg : iterW k x y ≤ x / y := by
    unfold iterW
    change iterCW k * (x / y) ^ (1 / ((k : ℝ) + 1)) * (L x) ^ (1 + (k : ℝ) / 2) ≤ x / y
    have hqnon : 0 ≤ (x / y) ^ (1 / ((k : ℝ) + 1)) := (Real.rpow_pos_of_pos hgpos _).le
    calc iterCW k * (x / y) ^ (1 / ((k : ℝ) + 1)) * (L x) ^ (1 + (k : ℝ) / 2)
        = (iterCW k * (L x) ^ (1 + (k : ℝ) / 2)) * (x / y) ^ (1 / ((k : ℝ) + 1)) := by ring
      _ ≤ Real.exp (d * L x) * (x / y) ^ (1 / ((k : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_right hCWq hqnon
      _ ≤ (x / y) ^ (1 - 1 / ((k : ℝ) + 1)) * (x / y) ^ (1 / ((k : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_right hpowg hqnon
      _ = (x / y) ^ (1 - 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := by
        rw [← Real.rpow_add hgpos]
      _ = x / y := by
        rw [show 1 - 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 1 by ring, Real.rpow_one]
  have hlowq := iterW_lower_exp_q k hxpos hL1 hypos hyS
  have hlowL : Real.exp (c * L x) * L x ≤ iterW k x y := by
    have hq : L x ≤ Real.rpow (L x) (1 + (k : ℝ) / 2) := by
      have hqexp : (1 : ℝ) ≤ 1 + (k : ℝ) / 2 := by
        have hk0 : 0 ≤ (k : ℝ) / 2 := by positivity
        linarith
      have h := Real.rpow_le_rpow_of_exponent_le hL1 hqexp
      simpa using h
    have hm := mul_le_mul_of_nonneg_left hq (Real.exp_pos (c * L x)).le
    exact hm.trans hlowq
  have hExp1 : 880 * L x * (2 : ℝ) ^ k ≤ tableCstar * iterW k x y := by
    have hA1le : 880 * (2 : ℝ) ^ k ≤ tableCstar * Real.exp (c * L x) := by
      have hm := mul_le_mul_of_nonneg_left hdom1 tableCstar_pos.le
      calc 880 * (2 : ℝ) ^ k = tableCstar * (880 * (2 : ℝ) ^ k / tableCstar) := by
            field_simp [tableCstar_pos.ne']
        _ ≤ tableCstar * Real.exp (c * L x) := hm
    have hm1 := mul_le_mul_of_nonneg_right hA1le (by linarith : 0 ≤ L x)
    have hm2 := mul_le_mul_of_nonneg_left hlowL tableCstar_pos.le
    calc 880 * L x * (2 : ℝ) ^ k = 880 * (2 : ℝ) ^ k * L x := by ring
      _ ≤ tableCstar * Real.exp (c * L x) * L x := hm1
      _ = tableCstar * (Real.exp (c * L x) * L x) := by ring
      _ ≤ tableCstar * iterW k x y := hm2
  have hExp2 : (3080 * (10001 : ℝ) ^ k * (L x) ^ (k + 1) + 440 * L x) * (2 : ℝ) ^ k ≤
      30 * iterW k x y := by
    have hTq1 : 1 ≤ Real.rpow (L x) (1 + (k : ℝ) / 2) := by
      exact Real.one_le_rpow hL1 (by positivity)
    have hTgeL : L x ≤ (L x) ^ (k + 1) := by
      have h := pow_le_pow_right₀ hL1 (show 1 ≤ k + 1 by omega)
      simpa using h
    have hb0 : 0 ≤ (2 : ℝ) ^ k := by positivity
    have ha0 : 0 ≤ (10001 : ℝ) ^ k := by positivity
    have hT0 : 0 ≤ (L x) ^ (k + 1) := by positivity
    have ht1 : 3080 * (10001 : ℝ) ^ k * (L x) ^ (k + 1) * (2 : ℝ) ^ k ≤
        4000 * (10001 : ℝ) ^ k * (L x) ^ (k + 1) * (2 : ℝ) ^ k := by
      have hnon' : 0 ≤ (10001 : ℝ) ^ k * (L x) ^ (k + 1) * (2 : ℝ) ^ k := by positivity
      nlinarith
    have ht2 : 440 * L x * (2 : ℝ) ^ k ≤ 440 * (L x) ^ (k + 1) * (2 : ℝ) ^ k := by
      apply mul_le_mul_of_nonneg_right _ hb0
      apply mul_le_mul_of_nonneg_left hTgeL (by norm_num)
    have hcomb := add_le_add ht1 ht2
    have hQle : (3080 * (10001 : ℝ) ^ k * (L x) ^ (k + 1) + 440 * L x) * (2 : ℝ) ^ k ≤
        Adata * (L x) ^ (k + 1) := by
      dsimp [Adata]
      nlinarith [hcomb]
    have hExpTq : Real.exp (c * L x) ≤ iterW k x y := by
      have hm : Real.exp (c * L x) * 1 ≤ Real.exp (c * L x) * Real.rpow (L x) (1 + (k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hTq1 (Real.exp_pos (c * L x)).le
      have := hm.trans hlowq
      simpa using this
    have hQleW : (3080 * (10001 : ℝ) ^ k * (L x) ^ (k + 1) + 440 * L x) * (2 : ℝ) ^ k ≤
        iterW k x y := hQle.trans (hdomC.trans hExpTq)
    have hWpos := iterW_pos k x y hgpos hLpos
    nlinarith
  have hLW := iterateW_ge_L_mul (k := k) hxpos hL1 hg1
  refine ⟨hWg, hExp1, hExp2, hLr0.trans hLW, hL1.trans hLW⟩


lemma tableCstar_le_one : tableCstar ≤ 1 := by
  norm_num [tableCstar, tableC, extraGap]

lemma iterB_le_five_div (k : ℕ) : iterB k ≤ tableCstar / (5 * (2 : ℝ) ^ k) := by
  refine (iterB_le_cstar_div k).trans ?_
  apply div_le_div_of_nonneg_left tableCstar_pos.le
  · positivity
  · nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

lemma iterDeg_mul_L_le_pow (x : ℝ) (hL1 : 1 ≤ L x) {i k : ℕ} (hi : i ≤ k) :
    (iterDeg x i : ℝ) * L x ≤ (10001 : ℝ) ^ k * (L x) ^ (k + 1) := by
  have hLpos : 0 < L x := by linarith
  have hp0 := iterDeg_le_pow (x := x) hL1 i
  have hb1 : (1 : ℝ) ≤ (10001 : ℝ) * L x := by nlinarith
  have hmono := pow_le_pow_right₀ hb1 hi
  have hder0 := hp0.trans hmono
  have hder : (iterDeg x i : ℝ) ≤ (10001 : ℝ) ^ k * (L x) ^ k := by
    have hpm : ((10001 : ℝ) * L x) ^ k = (10001 : ℝ) ^ k * (L x) ^ k := by rw [mul_pow]
    rwa [hpm] at hder0
  calc (iterDeg x i : ℝ) * L x ≤ ((10001 : ℝ) ^ k * (L x) ^ k) * L x :=
        mul_le_mul_of_nonneg_right hder hLpos.le
    _ = (10001 : ℝ) ^ k * (L x) ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

lemma iterW_pow_succ (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hL : 0 ≤ L x) :
    (iterW k x y) ^ (k + 1) =
      (iterCW k) ^ (k + 1) * (x / y) *
        Real.rpow (L x) (((k : ℝ) + 1) * (1 + (k : ℝ) / 2)) := by
  unfold iterW
  rw [mul_pow, mul_pow]
  have hg : 0 ≤ x / y := div_nonneg hx.le hy.le
  have hgpow : (Real.rpow (x / y) (1 / ((k : ℝ) + 1))) ^ (k + 1) = x / y := by
    calc (Real.rpow (x / y) (1 / ((k : ℝ) + 1))) ^ (k + 1)
        = Real.rpow (x / y) ((1 / ((k : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ)) :=
          (Real.rpow_mul_natCast hg _ (k + 1)).symm
      _ = Real.rpow (x / y) 1 := by
          have hcoef : (1 / ((k : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) = 1 := by
            push_cast
            have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hk1]
          rw [hcoef]
      _ = x / y := Real.rpow_one _
  have hLpow : (Real.rpow (L x) (1 + (k : ℝ) / 2)) ^ (k + 1) =
      Real.rpow (L x) (((k : ℝ) + 1) * (1 + (k : ℝ) / 2)) := by
    calc (Real.rpow (L x) (1 + (k : ℝ) / 2)) ^ (k + 1)
        = Real.rpow (L x) ((1 + (k : ℝ) / 2) * ((k + 1 : ℕ) : ℝ)) :=
          (Real.rpow_mul_natCast hL _ (k + 1)).symm
      _ = Real.rpow (L x) (((k : ℝ) + 1) * (1 + (k : ℝ) / 2)) := by
          congr 1
          push_cast
          ring
  rw [hgpow, hLpow]

lemma iterM_formula (k : ℕ) (x R : ℝ) (hL : L x ≠ 0)
    (hD : ∀ j : ℕ, (iterDeg x j : ℝ) ≠ 0) (i : ℕ) :
    (iterB k * R / L x *
        ∏ j ∈ Finset.range i, (iterB k * R / ((iterDeg x j : ℝ) * L x))) =
      (iterB k * R) ^ (i + 1) /
        ((L x) ^ (i + 1) * ∏ j ∈ Finset.range i, (iterDeg x j : ℝ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      conv_lhs => rw [← mul_assoc]
      rw [ih]
      have hQne : (∏ j ∈ Finset.range i, (iterDeg x j : ℝ)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        exact hD j
      rw [pow_succ]
      field_simp [hL, hD i, hQne]
      ring

lemma noTables_iter_of_large (k : ℕ) (hk : 1 ≤ k) {x y : ℝ}
    (hx1 : 1 ≤ x) (hL2 : 2 ≤ L x) (hy0 : 0 < y) (hyS : y ≤ Real.sqrt x)
    (hyD : iterC k * (L x) ^ (k + 1) ≤ y)
    (hE1 : 880 * L x * (2 : ℝ) ^ k ≤ tableCstar * iterW k x y)
    (hE2 : (3080 * (10001 : ℝ) ^ k * (L x) ^ (k + 1) + 440 * L x) *
      (2 : ℝ) ^ k ≤ 30 * iterW k x y) :
    NoTables x y (iterW k x y) := by
  classical
  intro T hWleR hRle5 hTle tau hAdm hPcard hle
  set g : ℝ := x / y with hgdef
  set R : ℝ := (T : ℝ) / (128 * g) with hRdef
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hsx : Real.sqrt x ≤ x := by
    have hle : x ≤ x ^ 2 := by nlinarith [hx1]
    have := Real.sqrt_le_sqrt hle
    simpa [Real.sqrt_sq hxpos.le] using this
  have hxy_le : y ≤ x := hyS.trans hsx
  have hg1 : 1 ≤ g := by
    rw [hgdef, le_div_iff₀ hy0]
    simpa using hxy_le
  have hgpos : 0 < g := by linarith
  have hWpos : 0 < iterW k x y := iterW_pos k x y hgpos hLpos
  have hRpos : 0 < R := lt_of_lt_of_le hWpos hWleR
  have hTeq : (T : ℝ) = 128 * g * R := by
    rw [hRdef]
    field_simp [hgpos.ne']
  have hTpos : (0 : ℝ) < T := by rw [hTeq]; positivity
  have hP2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hP2one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let T0 : ℝ := (T : ℝ) / (2 : ℝ) ^ k
  let a0 : ℝ := tableCstar * R / (2 : ℝ) ^ k
  have hT0eq : (2 : ℝ) ^ k * T0 = (T : ℝ) := by
    dsimp [T0]
    field_simp [hP2pos.ne']
  have hT0eqR : T0 = 128 * g * R / (2 : ℝ) ^ k := by
    dsimp [T0]
    rw [hTeq]
  have hE1' : 880 * L x * (2 : ℝ) ^ k ≤ tableCstar * R := by
    exact hE1.trans (mul_le_mul_of_nonneg_left hWleR tableCstar_pos.le)
  have ha0ge : 880 * L x ≤ a0 := by
    have hdiv := div_le_div_of_nonneg_right hE1' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    dsimp [a0]
    calc 880 * L x = 880 * L x * (2 : ℝ) ^ k / (2 : ℝ) ^ k := by
          field_simp [hP2pos.ne']
      _ ≤ tableCstar * R / (2 : ℝ) ^ k := hdiv
  have hRdiv_ge : 880 * L x ≤ R / (2 : ℝ) ^ k := by
    refine ha0ge.trans ?_
    dsimp [a0]
    apply div_le_div_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have hm := mul_le_mul_of_nonneg_right tableCstar_le_one hRpos.le
    simpa using hm
  have hT0R : 128 * g * (R / (2 : ℝ) ^ k) ≤ T0 := by
    rw [hT0eqR]
    exact le_of_eq (by ring)
  have hT0 : (Nat.ceil (7 * (x / y)) : ℝ) ≤ T0 := by
    have hz := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 7 * (x / y))
    have hgx : 7 * (x / y) = 7 * g := by rw [hgdef]
    have h8 : 7 * g + 1 ≤ 8 * g := by nlinarith [hg1]
    have h88 : (8 : ℝ) ≤ 128 * (880 * L x) := by nlinarith [hL2]
    have hconstg := mul_le_mul_of_nonneg_left h88 hgpos.le
    have hm1 : 7 * g + 1 ≤ 128 * g * (880 * L x) := by nlinarith [h8, hconstg]
    have hmR := mul_le_mul_of_nonneg_left hRdiv_ge (by positivity : (0 : ℝ) ≤ 128 * g)
    have hbig := hm1.trans (hmR.trans hT0R)
    rw [hgx] at hz ⊢
    linarith
  have hLpow1 : (1 : ℝ) ≤ (L x) ^ (k + 1) := one_le_pow₀ (by linarith : (1 : ℝ) ≤ L x)
  have hy200 : 200 ≤ y := by
    have hmin : (200 : ℝ) ≤ 200 * (L x) ^ (k + 1) := by
      have := mul_le_mul_of_nonneg_left hLpow1 (by norm_num : (0 : ℝ) ≤ 200)
      simpa using this
    have hc := mul_le_mul_of_nonneg_right (iterC_ge200 k) (pow_pos hLpos (k + 1)).le
    exact hmin.trans (hc.trans hyD)
  have hy1000 : 1000 * (10001 : ℝ) ^ k * (L x) ^ (k + 1) ≤ y := by
    have hc := mul_le_mul_of_nonneg_right (iterC_ge1000 k) (pow_pos hLpos (k + 1)).le
    simpa [mul_assoc] using hc.trans hyD
  have hdL : ∀ i ≤ k, (iterDeg x i : ℝ) * L x ≤ y / 1000 := by
    intro i hi
    have hle := iterDeg_mul_L_le_pow (x := x) (by linarith : (1 : ℝ) ≤ L x) (i := i) (k := k) hi
    have hlin := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1000)
    have h1000 : 1000 * ((iterDeg x i : ℝ) * L x) ≤ y := by
      have hlin2 : 1000 * ((iterDeg x i : ℝ) * L x) ≤ 1000 * ((10001 : ℝ) ^ k * (L x) ^ (k + 1)) := by
        simpa [mul_assoc] using hlin
      exact hlin2.trans (by simpa [mul_assoc] using hy1000)
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr (by simpa [mul_comm] using h1000)
  have hLY : L x ≤ y / 100 := by
    have h0 := hdL 0 (Nat.zero_le k)
    have h0' : L x ≤ y / 1000 := by simpa using h0
    nlinarith [h0', hy0]
  have hnum : ∀ i ≤ k,
      (2 * L x + y / 2 + 4 * x * (iterDeg x i : ℝ) ≤ 5 * (iterDeg x i : ℝ) * x) ∧
      (Real.log 2 + 2 * L x + y / 2 + 4 * (iterDeg x i : ℝ) * L x < y) ∧
      (2 + y / 2 + 4 * (iterDeg x i : ℝ) * L x + 2 * L x ≤ (3 / 5 : ℝ) * y) := by
    intro i hi
    have hd1 : (1 : ℝ) ≤ (iterDeg x i : ℝ) := by exact_mod_cast iterDeg_pos hLpos i
    have hdLi := hdL i hi
    have hdL1 : 4 * (iterDeg x i : ℝ) * L x ≤ y / 250 := by nlinarith [hdLi]
    have h2L : 2 * L x ≤ y / 500 := by nlinarith [hLY]
    have h2Lsmall : 2 * L x ≤ y / 100 := by nlinarith [hLY]
    have hlog := log_two_bounds.1
    have h2le : 2 ≤ y / 100 := by linarith [hy200]
    have hdx : x ≤ (iterDeg x i : ℝ) * x := by
      have := mul_le_mul_of_nonneg_right hd1 hxpos.le
      simpa using this
    refine ⟨?_, ?_, ?_⟩
    · have hLx : 2 * L x + y / 2 ≤ x := by nlinarith [h2Lsmall, hxy_le, hy0]
      nlinarith [hLx, hdx]
    · nlinarith [h2L, hdL1, hlog, hy200]
    · nlinarith [h2le, h2L, hdL1, hy200]
  let N : ℕ := Nat.ceil (10 * L x)
  have hNle : (N : ℝ) ≤ 11 * L x := by
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 10 * L x)
    have hL1 : (1 : ℝ) ≤ L x := by linarith
    dsimp [N]
    linarith [hc, hL1]
  let M : ℕ → ℝ := fun i => iterB k * R / L x *
      ∏ j ∈ Finset.range i, (iterB k * R / ((iterDeg x j : ℝ) * L x))
  have hM_succ : ∀ i, M (i + 1) = M i * (iterB k * R / ((iterDeg x i : ℝ) * L x)) := by
    intro i
    dsimp [M]
    rw [Finset.prod_range_succ]
    ring
  have hbpos : 0 < iterB k := iterB_pos k
  have hMpos : ∀ i ≤ k, 0 < M i := by
    intro i hi
    dsimp [M]
    apply mul_pos
    · exact div_pos (mul_pos hbpos hRpos) hLpos
    · apply Finset.prod_pos
      intro j hj
      exact div_pos (mul_pos hbpos hRpos) (mul_pos (by exact_mod_cast iterDeg_pos hLpos j) hLpos)
  have hM0 : M 0 ≤ a0 / (5 * L x) := by
    have hb5 := iterB_le_five_div k
    have hbR5 : iterB k * R ≤ (tableCstar / (5 * (2 : ℝ) ^ k)) * R :=
      mul_le_mul_of_nonneg_right hb5 hRpos.le
    dsimp [M, a0]
    rw [mul_one]
    rw [div_le_iff₀ hLpos]
    have hRHS : tableCstar * R / (2 : ℝ) ^ k / (5 * L x) * L x =
        tableCstar * R / (2 : ℝ) ^ k / 5 := by
      field_simp [hLpos.ne', hP2pos.ne']
    rw [hRHS]
    calc iterB k * R ≤ (tableCstar / (5 * (2 : ℝ) ^ k)) * R := hbR5
      _ = tableCstar * R / (2 : ℝ) ^ k / 5 := by field_simp [hP2pos.ne']
  have hMr : ∀ i < k, M (i + 1) / M i =
      iterB k * R / ((iterDeg x i : ℝ) * L x) := by
    intro i hi
    have hm := (hMpos i (Nat.le_of_lt hi)).ne'
    rw [hM_succ]
    field_simp [hm]
  have hratio : ∀ i < k,
      40 * (N : ℝ) * (1 + M (i + 1) / M i) < a0 ∧
      40 * (N : ℝ) *
          (Nat.ceil (7 * (iterDeg x i : ℝ) * (x / y)) : ℝ) *
          (1 + M (i + 1) / M i) < T0 := by
    intro i hi
    have hik : i ≤ k := Nat.le_of_lt hi
    have hdi_pos : 0 < (iterDeg x i : ℝ) := by exact_mod_cast iterDeg_pos hLpos i
    have hdi_one : (1 : ℝ) ≤ (iterDeg x i : ℝ) := by exact_mod_cast iterDeg_pos hLpos i
    have hratioeq := hMr i hi
    have hpnonneg : 0 ≤ iterB k * R := mul_nonneg hbpos.le hRpos.le
    have hp_nonneg : 0 ≤ iterB k * R / ((iterDeg x i : ℝ) * L x) :=
      div_nonneg hpnonneg (mul_nonneg hdi_pos.le hLpos.le)
    have hp_le : iterB k * R / ((iterDeg x i : ℝ) * L x) ≤ iterB k * R / L x := by
      rw [div_le_div_iff₀ (mul_pos hdi_pos hLpos) hLpos]
      have hdenge : L x ≤ (iterDeg x i : ℝ) * L x := by
        have := mul_le_mul_of_nonneg_right hdi_one hLpos.le
        simpa using this
      exact mul_le_mul_of_nonneg_left hdenge hpnonneg
    have h40N : 40 * (N : ℝ) ≤ 440 * L x := by nlinarith [hNle, hLpos]
    have hNp : (N : ℝ) * (iterB k * R / ((iterDeg x i : ℝ) * L x)) ≤
        11 * (iterB k * R) := by
      have hm := mul_le_mul hNle hp_le hp_nonneg (by linarith [hLpos])
      calc (N : ℝ) * (iterB k * R / ((iterDeg x i : ℝ) * L x))
          ≤ (11 * L x) * (iterB k * R / L x) := hm
        _ = 11 * (iterB k * R) := by field_simp [hLpos.ne']
    have h40Np : 40 * (N : ℝ) * (iterB k * R / ((iterDeg x i : ℝ) * L x)) ≤
        440 * (iterB k * R) := by
      have := mul_le_mul_of_nonneg_left hNp (by norm_num : (0 : ℝ) ≤ 40)
      nlinarith [this]
    have ha0pos : 0 < a0 := lt_of_lt_of_le (by positivity) ha0ge
    have h440L : 440 * L x ≤ a0 / 2 := by nlinarith [ha0ge, hLpos]
    have h440b : 440 * (iterB k * R) < a0 / 2 := by
      have hb := mul_le_mul_of_nonneg_right (iterB_le_cstar_div k) hRpos.le
      have h1 := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 440)
      have h2 : 440 * (tableCstar / (1000 * (2 : ℝ) ^ k) * R) = (11 / 25) * a0 := by
        dsimp [a0]
        field_simp [hP2pos.ne']
        ring
      rw [h2] at h1
      nlinarith [h1, ha0pos]
    have h1hat : 40 * (N : ℝ) * (1 + iterB k * R / ((iterDeg x i : ℝ) * L x)) < a0 := by
      calc 40 * (N : ℝ) * (1 + iterB k * R / ((iterDeg x i : ℝ) * L x))
          = 40 * (N : ℝ) + 40 * (N : ℝ) * (iterB k * R / ((iterDeg x i : ℝ) * L x)) := by ring
        _ ≤ 440 * L x + 440 * (iterB k * R) := add_le_add h40N h40Np
        _ < a0 := by linarith
    have hfirst : 40 * (N : ℝ) * (1 + M (i + 1) / M i) < a0 := by
      simpa [hratioeq] using h1hat
    set q : ℝ := (Nat.ceil (7 * (iterDeg x i : ℝ) * (x / y)) : ℝ) with hqdef
    change (40 * (N : ℝ) * (1 + M (i + 1) / M i) < a0 ∧
      40 * (N : ℝ) * q * (1 + M (i + 1) / M i) < T0)
    have hqle : q ≤ 7 * (iterDeg x i : ℝ) * g + 1 := by
      have hz := Nat.ceil_lt_add_one
        (by positivity : (0 : ℝ) ≤ 7 * (iterDeg x i : ℝ) * (x / y))
      have hgx : 7 * (iterDeg x i : ℝ) * (x / y) = 7 * (iterDeg x i : ℝ) * g := by
        rw [hgdef]
      rw [hgx] at hz
      rw [hqdef]
      exact le_of_lt hz
    have hqnonneg : 0 ≤ q := by rw [hqdef]; positivity
    have hA1 : 40 * (N : ℝ) * q ≤ 440 * L x * (7 * (iterDeg x i : ℝ) * g + 1) := by
      exact mul_le_mul h40N hqle hqnonneg (by linarith [hLpos])
    let Q : ℝ := 3080 * (10001 : ℝ) ^ k * (L x) ^ (k + 1) + 440 * L x
    have hA_G : 40 * (N : ℝ) * q ≤ g * Q := by
      have hdLpow := iterDeg_mul_L_le_pow (x := x) (by linarith : (1 : ℝ) ≤ L x)
        (i := i) (k := k) hik
      have hdg := mul_le_mul_of_nonneg_left hdLpow hgpos.le
      have hterm := mul_le_mul_of_nonneg_left hdg (by norm_num : (0 : ℝ) ≤ 3080)
      have htail : 440 * L x ≤ 440 * g * L x := by nlinarith [hg1, hLpos]
      dsimp [Q]
      nlinarith [hA1, hterm, htail]
    have hQle : Q ≤ 30 * R / (2 : ℝ) ^ k := by
      have hE2' := hE2.trans (mul_le_mul_of_nonneg_left hWleR (by norm_num : (0 : ℝ) ≤ 30))
      exact (le_div_iff₀ hP2pos).mpr (by simpa [Q] using hE2')
    have hA : 40 * (N : ℝ) * q ≤ 30 * g * R / (2 : ℝ) ^ k := by
      have h := hA_G.trans (mul_le_mul_of_nonneg_left hQle hgpos.le)
      calc 40 * (N : ℝ) * q ≤ g * (30 * R / (2 : ℝ) ^ k) := h
        _ = 30 * g * R / (2 : ℝ) ^ k := by ring
    have hAp1 := mul_le_mul_of_nonneg_right hA1 hp_nonneg
    have hsimp : (440 * L x * (7 * (iterDeg x i : ℝ) * g + 1)) *
        (iterB k * R / ((iterDeg x i : ℝ) * L x)) =
        440 * (iterB k * R) * (7 * g + 1 / (iterDeg x i : ℝ)) := by
      field_simp [hdi_pos.ne', hLpos.ne']
    have hinv_d : 1 / (iterDeg x i : ℝ) ≤ 1 := by
      rw [div_le_one hdi_pos]
      linarith [hdi_one]
    have hfactor : 7 * g + 1 / (iterDeg x i : ℝ) ≤ 8 * g := by
      nlinarith [hg1, hinv_d]
    have hfin : 440 * (iterB k * R) * (7 * g + 1 / (iterDeg x i : ℝ)) ≤
        4 * g * R / (2 : ℝ) ^ k := by
      have hmul := mul_le_mul_of_nonneg_left hfactor
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 440) hpnonneg)
      have hbR := mul_le_mul_of_nonneg_right (iterB_le_small k) hRpos.le
      have hbR3520 := mul_le_mul_of_nonneg_left hbR (by norm_num : (0 : ℝ) ≤ 3520)
      have hbRg := mul_le_mul_of_nonneg_right hbR3520 hgpos.le
      have hstep : (3520 : ℝ) * (iterB k * R) * g ≤
          3520 * (1 / (1000 * (2 : ℝ) ^ k) * R) * g := by
        simpa [mul_assoc] using hbRg
      have hgr : 0 < g * R / (2 : ℝ) ^ k := by positivity
      calc 440 * (iterB k * R) * (7 * g + 1 / (iterDeg x i : ℝ))
          ≤ 440 * (iterB k * R) * (8 * g) := hmul
        _ = 3520 * (iterB k * R) * g := by ring
        _ ≤ 3520 * (1 / (1000 * (2 : ℝ) ^ k) * R) * g := hstep
        _ = (3520 / 1000) * (g * R / (2 : ℝ) ^ k) := by
              field_simp [hP2pos.ne']
        _ ≤ 4 * (g * R / (2 : ℝ) ^ k) := by nlinarith [hgr]
        _ = 4 * g * R / (2 : ℝ) ^ k := by ring
    have hAp : 40 * (N : ℝ) * q * (iterB k * R / ((iterDeg x i : ℝ) * L x)) ≤
        4 * g * R / (2 : ℝ) ^ k := by
      calc 40 * (N : ℝ) * q * (iterB k * R / ((iterDeg x i : ℝ) * L x))
          ≤ (440 * L x * (7 * (iterDeg x i : ℝ) * g + 1)) *
              (iterB k * R / ((iterDeg x i : ℝ) * L x)) := hAp1
        _ = 440 * (iterB k * R) * (7 * g + 1 / (iterDeg x i : ℝ)) := hsimp
        _ ≤ 4 * g * R / (2 : ℝ) ^ k := hfin
    have h2hat : 40 * (N : ℝ) * q * (1 + iterB k * R / ((iterDeg x i : ℝ) * L x)) < T0 := by
      have hsum : 40 * (N : ℝ) * q * (1 + iterB k * R / ((iterDeg x i : ℝ) * L x)) =
          40 * (N : ℝ) * q + 40 * (N : ℝ) * q * (iterB k * R / ((iterDeg x i : ℝ) * L x)) := by ring
      have htot := add_le_add hA hAp
      have hgr : 0 < g * R / (2 : ℝ) ^ k := by positivity
      calc 40 * (N : ℝ) * q * (1 + iterB k * R / ((iterDeg x i : ℝ) * L x))
          = 40 * (N : ℝ) * q + 40 * (N : ℝ) * q * (iterB k * R / ((iterDeg x i : ℝ) * L x)) := by ring
        _ ≤ 30 * g * R / (2 : ℝ) ^ k + 4 * g * R / (2 : ℝ) ^ k := htot
        _ = 34 * (g * R / (2 : ℝ) ^ k) := by ring
        _ < 128 * (g * R / (2 : ℝ) ^ k) := by nlinarith [hgr]
        _ = T0 := by rw [hT0eqR]; ring
    have hsecond : 40 * (N : ℝ) * q * (1 + M (i + 1) / M i) < T0 := by
      simpa [hratioeq] using h2hat
    exact ⟨hfirst, hsecond⟩
  have hLevel : Level x y T0 a0 k tau := by
    refine ⟨hAdm, ?_, ?_⟩
    · rw [hT0eq, hPcard]
    · have ha0eq : (2 : ℝ) ^ k * a0 = tableCstar * R := by
        dsimp [a0]
        field_simp [hP2pos.ne']
      exact ha0eq.trans_le hle
  have hlog2y : Real.log 2 < y := by linarith [log_two_bounds.1, hy200]
  have hcap := rank_iteration_capacity (x := x) (y := y) (T0 := T0) (a0 := a0) (k := k)
      (M := M) (N := N) rfl hx1 hL2 hy0 hlog2y (by linarith [ha0ge]) hT0 hMpos hM0 hnum hratio tau hLevel
  have hMform : M k = (iterB k * R) ^ (k + 1) /
      ((L x) ^ (k + 1) * ∏ j ∈ Finset.range k, (iterDeg x j : ℝ)) := by
    dsimp [M]
    apply iterM_formula
    · exact hLpos.ne'
    · intro j
      have hj : (0 : ℝ) < (iterDeg x j : ℝ) := by exact_mod_cast iterDeg_pos hLpos j
      exact hj.ne'
  have hD0pos : 0 < (L x) ^ (k + 1) * ∏ j ∈ Finset.range k, (iterDeg x j : ℝ) := by
    apply mul_pos (pow_pos hLpos (k + 1))
    apply Finset.prod_pos
    intro j hj
    exact_mod_cast iterDeg_pos hLpos j
  have hcapg : M k ≤ 12 * (iterDeg x k : ℝ) * g := by
    simpa [hgdef] using hcap
  have hcap2 : (iterB k * R) ^ (k + 1) ≤
      12 * g * (L x) ^ (k + 1) * ∏ j ∈ Finset.range (k + 1), (iterDeg x j : ℝ) := by
    have hh := hcapg
    rw [hMform] at hh
    have hm := (div_le_iff₀ hD0pos).mp hh
    rw [Finset.prod_range_succ]
    calc (iterB k * R) ^ (k + 1)
        ≤ (12 * (iterDeg x k : ℝ) * g) *
            ((L x) ^ (k + 1) * ∏ j ∈ Finset.range k, (iterDeg x j : ℝ)) := hm
      _ = 12 * g * (L x) ^ (k + 1) *
            ((∏ j ∈ Finset.range k, (iterDeg x j : ℝ)) * (iterDeg x k : ℝ)) := by ring
  have hprod_le : ∏ j ∈ Finset.range (k + 1), (iterDeg x j : ℝ) ≤
      ((10001 : ℝ) * L x) ^ (k * (k + 1) / 2) := by
    have h1 : ∏ j ∈ Finset.range (k + 1), (iterDeg x j : ℝ) ≤
        ∏ j ∈ Finset.range (k + 1), ((10001 : ℝ) * L x) ^ j := by
      apply Finset.prod_le_prod₀
      · intro j hj
        positivity
      · intro j hj
        exact iterDeg_le_pow (x := x) (by linarith : (1 : ℝ) ≤ L x) j
    have h2 : ∏ j ∈ Finset.range (k + 1), ((10001 : ℝ) * L x) ^ j =
        ((10001 : ℝ) * L x) ^ (k * (k + 1) / 2) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
      congr 1
      rw [Nat.add_sub_cancel]
      ring
    exact le_trans h1 (le_of_eq h2)
  let m : ℕ := k * (k + 1) / 2
  have hmainpow : (iterB k * R) ^ (k + 1) ≤
      12 * g * (L x) ^ (k + 1) * ((10001 : ℝ) * L x) ^ m := by
    exact hcap2.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  have hmainpow2 : (iterB k * R) ^ (k + 1) ≤
      12 * g * (L x) ^ (k + 1) * ((10001 : ℝ) ^ m * (L x) ^ m) := by
    have h := hmainpow
    have hmul_rhs : ((10001 : ℝ) * L x) ^ m = (10001 : ℝ) ^ m * (L x) ^ m := by rw [mul_pow]
    rw [hmul_rhs] at h
    exact h
  have hmainpow3 : (iterB k * R) ^ (k + 1) ≤
      12 * (10001 : ℝ) ^ m * (g * (L x) ^ ((k + 1) + m)) := by
    have := hmainpow2
    have heq : 12 * g * (L x) ^ (k + 1) * ((10001 : ℝ) ^ m * (L x) ^ m) =
        12 * (10001 : ℝ) ^ m * (g * ((L x) ^ (k + 1) * (L x) ^ m)) := by ring
    rw [heq] at this
    rw [← pow_add] at this
    exact this
  have hcast_m : (m : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    dsimp [m]
    have hdvd : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
    rw [Nat.cast_div hdvd (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    ring
  have hEreal : ((k : ℝ) + 1) * (1 + (k : ℝ) / 2) = ((k + 1) + m : ℕ) := by
    push_cast
    rw [hcast_m]
    ring
  have hLrpow : Real.rpow (L x) (((k : ℝ) + 1) * (1 + (k : ℝ) / 2)) =
      (L x) ^ ((k + 1) + m) := by
    rw [hEreal]
    exact Real.rpow_natCast (L x) ((k + 1) + m)
  have hWpow := iterW_pow_succ (k := k) (x := x) (y := y) hxpos hy0 hLpos.le
  have hWR : (iterCW k) ^ (k + 1) * (g * (L x) ^ ((k + 1) + m)) ≤ R ^ (k + 1) := by
    have := pow_le_pow_left₀ hWpos.le hWleR (k + 1)
    rw [hWpow] at this
    rw [hLrpow] at this
    simpa [hgdef, pow_add, mul_assoc] using this
  have hineq : (iterB k * iterCW k) ^ (k + 1) * (g * (L x) ^ ((k + 1) + m)) ≤
      12 * (10001 : ℝ) ^ m * (g * (L x) ^ ((k + 1) + m)) := by
    have hbpow : 0 ≤ (iterB k) ^ (k + 1) := pow_nonneg hbpos.le (k + 1)
    calc (iterB k * iterCW k) ^ (k + 1) * (g * (L x) ^ ((k + 1) + m))
        = (iterB k) ^ (k + 1) * ((iterCW k) ^ (k + 1) * (g * (L x) ^ ((k + 1) + m))) := by
            rw [mul_pow]; ring
      _ ≤ (iterB k) ^ (k + 1) * R ^ (k + 1) := mul_le_mul_of_nonneg_left hWR hbpow
      _ = (iterB k * R) ^ (k + 1) := by rw [mul_pow]
      _ ≤ 12 * (10001 : ℝ) ^ m * (g * (L x) ^ ((k + 1) + m)) := hmainpow3
  have hSpos : 0 < g * (L x) ^ ((k + 1) + m) := by positivity
  have hCancel : (iterB k * iterCW k) ^ (k + 1) ≤ 12 * (10001 : ℝ) ^ m := by
    exact le_of_mul_le_mul_right hineq hSpos
  have hCWb_eq : iterCW k * iterB k = (10001 : ℝ) ^ (k + 1) * (1 + iterB k) * 1000000 := by
    unfold iterCW
    rw [pow_succ]
    have hb := iterB_pos k
    field_simp [hb.ne']
    ring
  have hCWb_ge : (10001 : ℝ) ^ (k + 1) ≤ iterCW k * iterB k := by
    rw [hCWb_eq]
    have hp := pow_pos (by norm_num : (0 : ℝ) < 10001) (k + 1)
    have hb1 : (1 : ℝ) ≤ 1 + iterB k := by linarith [iterB_pos k]
    have h1 : (10001 : ℝ) ^ (k + 1) ≤ (10001 : ℝ) ^ (k + 1) * (1 + iterB k) := by
      have hmul := mul_le_mul_of_nonneg_left hb1 hp.le
      simpa using hmul
    have hprodnonneg : 0 ≤ (10001 : ℝ) ^ (k + 1) * (1 + iterB k) :=
      mul_nonneg hp.le (by linarith [iterB_pos k])
    have h2 : (10001 : ℝ) ^ (k + 1) * (1 + iterB k) ≤
        (10001 : ℝ) ^ (k + 1) * (1 + iterB k) * 1000000 := by
      have hconst : (1 : ℝ) ≤ 1000000 := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hconst hprodnonneg
      simpa using hmul
    exact h1.trans h2
  have hLowerPow : (10001 : ℝ) ^ ((k + 1) * (k + 1)) ≤
      (iterCW k * iterB k) ^ (k + 1) := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (10001 : ℝ) ^ (k + 1)) hCWb_ge (k + 1)
    rwa [← pow_mul] at h
  have hpowle : m + 1 ≤ (k + 1) * (k + 1) := by
    have hm_le : m ≤ k * (k + 1) := Nat.div_le_self _ _
    have hdiff : k * (k + 1) + 1 ≤ (k + 1) * (k + 1) := by
      rw [show (k + 1) * (k + 1) = k * (k + 1) + (k + 1) by ring]
      omega
    omega
  have hmul12 : 12 * (10001 : ℝ) ^ m < (10001 : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    have hp := pow_pos (by norm_num : (0 : ℝ) < 10001) m
    nlinarith [hp]
  have hupper : 12 * (10001 : ℝ) ^ m < (10001 : ℝ) ^ ((k + 1) * (k + 1)) := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10001) hpowle
    exact hmul12.trans_le h
  have hCancel' : (iterCW k * iterB k) ^ (k + 1) ≤ 12 * 10001 ^ m := by
    simpa [mul_comm] using hCancel
  linarith [hCancel', hLowerPow, hupper]

end
end P312II
