module

public import P312.FourierLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
An elementary Fourier criterion with explicit (deliberately large) constants.
For S = √D split the integral at S/4, 2^20 S and D. The central interval
contributes at least S/16. The next two intervals cost at most a constant
and S/256 respectively. The upper bound under avoidance forces high-frequency
mass. No Fourier inversion theorem or probabilistic limit theorem is needed.
-/

@[expose] public section

open Finset intervalIntegral MeasureTheory

namespace P312

private lemma lower_const {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ t, a ≤ t → t ≤ b → c ≤ f t) : (b-a)*c ≤ ∫ t in a..b, f t := by
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    integral_mono_on (μ := volume) hab (continuous_const.intervalIntegrable a b) (hf.intervalIntegrable a b)
      (fun t ht => h t ht.1 ht.2)

private lemma lower_tail {a b C : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC : 0 ≤ C) (hf : Continuous f) (h : ∀ t, a ≤ t → t ≤ b → -(C/t^2) ≤ f t) :
    -(C/a) ≤ ∫ t in a..b, f t := by
  have ht (t : ℝ) (hm : t ∈ Set.uIcc a b) : 0 < t :=
    ha.trans_le ((Set.uIcc_of_le hab ▸ hm : t ∈ Set.Icc a b).1)
  have hi : IntervalIntegrable (fun t => -(C/t^2)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun t hm => pow_ne_zero 2 (ht t hm).ne')).neg
  have he : (∫ t in a..b, -(C/t^2)) = C/b - C/a := by
    apply integral_eq_sub_of_hasDerivAt (f := fun t => C/t) _ hi
    intro t hm
    convert (hasDerivAt_const t C).div (hasDerivAt_id' t) (ht t hm).ne' using 1
    ring
  apply le_trans _ (integral_mono_on hab hi (hf.intervalIntegrable a b)
    (fun t hm => h t hm.1 hm.2))
  rw [he]
  linarith [div_nonneg hC (ha.le.trans hab)]

private lemma error_bound {S D t : ℝ} (hS : 10^30 ≤ S) (he : S^2 = D)
    (ht : t ≤ 1048576*S) (ht' : 0 ≤ t) :
    2*t^3/D^2 + t/D ≤ 10^19/S := by
  have hs : 0 < S := by linarith
  subst D
  have h3 := pow_le_pow_left₀ ht' ht 3
  calc
    _ ≤ 2*(1048576*S)^3/(S^2)^2 + (1048576*S)/S^2 :=
      add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (div_le_div_of_nonneg_right ht (by positivity))
    _ ≤ _ := by field_simp; nlinarith

private lemma weight {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (ht' : t ≤ T) :
    0 ≤ 1-t/T ∧ 1-t/T ≤ 1 :=
  ⟨sub_nonneg.mpr ((div_le_one hT).mpr ht'), sub_le_self _ (div_nonneg ht hT.le)⟩

private lemma weighted_loss {ι : Type} (E : Finset ι) (n r : ι → ℕ) (θ : ι → ℝ)
    (y : ℝ) {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (ht' : t ≤ T) :
    -((1-t/T) * signal E n r θ y t) ≤ ‖∏ i ∈ E, blockChar (θ i) (r i) (t/n i)‖ := by
  have hw := weight hT ht ht'
  apply (neg_le_abs _).trans
  rw [abs_mul, abs_of_nonneg hw.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans
  unfold signal
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, wave_norm, one_mul]

theorem fourierCriterion : FourierCriterion := by
  refine ⟨10^60, by norm_num, ?_⟩
  intro x D hD hN s hb ι E n r θ h
  have hd : 0 < D := by linarith
  let S := Real.sqrt D
  let N := Real.exp x
  let T := Real.exp (3*x)
  have he : S^2 = D := Real.sq_sqrt hd.le
  have hs : 10^30 ≤ S := Real.le_sqrt_of_sq_le (by norm_num at hD ⊢; exact hD)
  have hs' : 0 < S := by linarith
  have hx : 0 ≤ x := Real.one_le_exp_iff.mp (by linarith)
  have hDT : D ≤ T := hN.trans (Real.exp_le_exp.mpr (by linarith))
  have hT : 0 < T := hd.trans_le hDT
  have h₁ : 0 ≤ S/4 := by positivity
  have h₂ : S/4 ≤ 1048576*S := by linarith
  have h₃ : 1048576*S ≤ D := by nlinarith
  let y := 1-1/N/2
  let f (t : ℝ) := (1-t/T)*signal E n r θ y t
  let g (t : ℝ) := ‖∏ i ∈ E, blockChar (θ i) (r i) (t/n i)‖
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have herr : 10^19/S ≤ 1/4 := (div_le_iff₀ hs').mpr (by linarith)
  have hc : S/16 ≤ ∫ t in (0 : ℝ)..S/4, f t := by
    rw [show S/16 = (S/4-0)*(1/4) by ring]
    apply lower_const h₁ hf
    intro t ht ht'
    have htd := ht'.trans (h₂.trans h₃)
    have hl := (signal_low h hd hN ht htd).2
    have he' := error_bound hs he (ht'.trans h₂) ht
    have ht2 : 2*t^2/D ≤ 1/8 := (div_le_iff₀ hd).mpr
      (by nlinarith [pow_le_pow_left₀ ht ht' 2])
    have hy : 1/2 ≤ signal E n r θ y t := by unfold y N; linarith
    have hw : 1/2 ≤ 1-t/T := by
      have : t/T ≤ 1/2 := (div_le_iff₀ hT).mpr (by linarith)
      linarith
    exact (show (1:ℝ)/4 ≤ 1/2*(1/2) by norm_num).trans
      (mul_le_mul hw hy (by norm_num) (by linarith))
  have ha : -(1048576*10^19) ≤ ∫ t in S/4..1048576*S, f t := by
    apply le_trans _ (lower_const (c := -(10^19/S)) h₂ hf (by
      intro t ht ht'
      have ht0 := h₁.trans ht
      have htd := ht'.trans h₃
      have hl := (signal_low h hd hN ht0 htd).1
      have he' := error_bound hs he ht' ht0
      have hw := weight hT ht0 (htd.trans hDT)
      have hy : -(10^19/S) ≤ signal E n r θ y t := by unfold y N; linarith
      exact (neg_le_neg (mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 10^19/S) hw.2)).trans
        (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hy hw.1)))
    field_simp
    linarith
  have hm : -(S/256) ≤ ∫ t in 1048576*S..D, f t := by
    have hu : 0 < 1048576*S := by positivity
    rw [show S/256 = 4096*D/(1048576*S) by rw [← he]; field_simp; ring]
    apply lower_tail hu h₃ (by positivity) hf
    intro t ht ht'
    have ht0 := hu.trans_le ht
    exact neg_le.mp ((weighted_loss E n r θ y hT ht0.le (ht'.trans hDT)).trans
      (product_middle h hd ht0 ht'))
  have hh : -(∫ t in D..T, f t) ≤ ∫ t in D..T, g t := by
    rw [← intervalIntegral.integral_neg]
    exact integral_mono_on hDT (hf.neg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
      (fun t ht => weighted_loss E n r θ y hT (hd.le.trans ht.1) ht.2)
  have hu : (∫ t in (0 : ℝ)..T, f t) ≤ 8 := by
    have hm' := bad_upper hb h
    rw [Real.exp_neg, ← one_div] at hm'
    exact hm'.trans ((div_le_iff₀ (Real.exp_pos _)).mpr (by linarith))
  have hi (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  have hs₁ := integral_add_adjacent_intervals (hi 0 (S/4)) (hi (S/4) (1048576*S))
  have hs₂ := integral_add_adjacent_intervals (hi 0 (1048576*S)) (hi (1048576*S) D)
  have hs₃ := integral_add_adjacent_intervals (hi 0 D) (hi D T)
  change 1 ≤ ∫ t in D..T, g t
  linarith only [hs, hc, ha, hm, hh, hu, hs₁, hs₂, hs₃]

end P312
