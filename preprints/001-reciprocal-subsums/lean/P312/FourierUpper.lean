module

public import P312.FourierDef
public import P312.BlockMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The triangular frequency weight gives an elementary upper bound under
avoidance. Integrate each possible subsum by an explicit antiderivative. -/

@[expose] public section

open Finset intervalIntegral

namespace P312

variable {ι : Type}

noncomputable def signal (E : Finset ι) (n r : ι → ℕ) (θ : ι → ℝ) (y t : ℝ) : ℝ :=
  (wave (-(t*y)) * ∏ i ∈ E, blockChar (θ i) (r i) (t / n i)).re

@[fun_prop] lemma signal_cont (E : Finset ι) (n r : ι → ℕ) (θ : ι → ℝ) (y : ℝ) :
    Continuous (signal E n r θ y) := by
  unfold signal
  fun_prop

private lemma triangle_integral {T y : ℝ} (hT : 0 < T) (hy : y ≠ 0) :
    (∫ t in (0 : ℝ)..T, (1 - t/T) * Real.cos (t*y)) =
      (1 - Real.cos (T*y)) / (T*y^2) := by
  let F (t : ℝ) := (1-t/T) * Real.sin (t*y) / y - Real.cos (t*y) / (T*y^2)
  have hF (t : ℝ) : HasDerivAt F ((1-t/T) * Real.cos (t*y)) t := by
    have ht := hasDerivAt_id' t
    have h := (((((hasDerivAt_const t (1 : ℝ)).sub (ht.div_const T)).mul
      (ht.mul_const y).sin).div_const y).sub ((ht.mul_const y).cos.div_const (T*y^2)))
    convert h using 1
    simp only [Pi.sub_apply]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F, hT.ne']
  ring

private lemma integral_bm (T θ : ℝ) (r : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, Continuous (f j)) :
    (∫ t in (0 : ℝ)..T, bm θ r (fun j => f j t)) =
      bm θ r (fun j => ∫ t in (0 : ℝ)..T, f j t) := by
  unfold bm
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul,
    integral_const_mul, integral_finsetSum (fun j _ => (hf j).intervalIntegrable _ _)]

private lemma signal_insert [DecidableEq ι] (E : Finset ι) (n r : ι → ℕ) (θ : ι → ℝ)
    (y t : ℝ) (i : ι) (hi : i ∉ E) :
    signal (insert i E) n r θ y t =
      bm (θ i) (r i) (fun j => signal E n r θ (y - j / (n i : ℝ)) t) := by
  unfold signal
  rw [prod_insert hi, ← mul_assoc, bm_re]
  congr 1
  funext j
  rw [show -(t*y) + j * (t / (n i : ℝ)) = -(t * (y - j / (n i : ℝ))) by ring]

private lemma upper_aux (E : Finset ι) (n r : ι → ℕ) (θ : ι → ℝ)
    (hp : ∀ i ∈ E, 0 ≤ θ i ∧ θ i ≤ 1) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (y : ℝ) (hgap : ∀ u ≤ ∑ i ∈ E, Multiset.replicate (r i) (n i), δ ≤ |mass u - y|) :
    (∫ t in (0 : ℝ)..T, (1-t/T) * signal E n r θ y t) ≤ 2 / (T*δ^2) := by
  classical
  induction E using Finset.induction_on generalizing y with
  | empty =>
    have hy : δ ≤ |y| := by simpa [mass] using hgap 0 (by simp)
    have hy' := abs_pos.mp (hδ.trans_le hy)
    simp only [signal, prod_empty, mul_one, wave_re, Real.cos_neg]
    rw [triangle_integral hT hy']
    have hs : δ^2 ≤ y^2 := by simpa using pow_le_pow_left₀ hδ.le hy 2
    exact div_le_div₀ (by norm_num) (by linarith [Real.neg_one_le_cos (T*y)])
      (by positivity) (mul_le_mul_of_nonneg_left hs hT.le)
  | @insert i E hi ih =>
    let f (j : ℕ) (t : ℝ) := (1-t/T) * signal E n r θ (y - j / (n i : ℝ)) t
    have he (t : ℝ) : (1-t/T) * signal (insert i E) n r θ y t =
        bm (θ i) (r i) (fun j => f j t) := by
      rw [signal_insert E n r θ y t i hi, ← bm_mul]
    simp_rw [he]
    rw [integral_bm T _ _ f (by intro j; unfold f; fun_prop)]
    apply le_trans _ (bm_const (θ i) (r i) (2 / (T*δ^2))).le
    apply bm_mono (hp i (mem_insert_self _ _))
    intro j hj
    apply ih (fun k hk => hp k (mem_insert_of_mem hk))
    intro u hu
    have hx := hgap (Multiset.replicate j (n i) + u) (by
      rw [sum_insert hi]
      exact add_le_add ((Multiset.replicate_le_replicate _).mpr hj) hu)
    have hm : mass (Multiset.replicate j (n i) + u) = j / (n i : ℝ) + mass u := by
      simp [mass, div_eq_mul_inv]
    rw [hm] at hx
    rwa [show mass u - (y - j / (n i : ℝ)) = j / (n i : ℝ) + mass u - y by ring]

theorem bad_upper {x D : ℝ} {s : Multiset ℕ} {E : Finset ι}
    {n r : ι → ℕ} {θ : ι → ℝ} (hb : Bad x s) (h : BlockData E n r θ s D) :
    (∫ t in (0 : ℝ)..Real.exp (3*x),
      (1-t/Real.exp (3*x)) * signal E n r θ (1 - Real.exp (-x)/2) t) ≤
        8 / Real.exp x := by
  have he : 2 / (Real.exp (3*x) * (Real.exp (-x)/2)^2) = 8 / Real.exp x := by
    rw [show 3*x = x+x+x by ring, Real.exp_add, Real.exp_add, Real.exp_neg]
    field_simp
    ring
  rw [← he]
  apply upper_aux E n r θ h.prob (Real.exp_pos _) (by positivity)
  intro u hu
  by_contra! ha
  obtain ⟨hl, hr⟩ := abs_lt.mp ha
  exact hb ⟨u, hu.trans h.copies, by linarith, by linarith⟩

end P312
