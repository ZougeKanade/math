module

public import P312.FourierUpper
public import P312.BlockLocal

/-! Low-frequency bounds without taking complex logarithms. -/

@[expose] public section

open Finset

namespace P312

variable {ι : Type}

private lemma product_lower (E : Finset ι) (z : ι → ℂ) (u v : ι → ℝ)
    (h : ∀ i ∈ E, ‖z i‖ ≤ 1 ∧ 0 ≤ (z i).re ∧
      1-u i ≤ (z i).re ∧ |(z i).im| ≤ v i) :
    -(∑ i ∈ E, v i) ≤ (∏ i ∈ E, z i).re ∧
    1 - (∑ i ∈ E, u i) - (∑ i ∈ E, v i) ≤ (∏ i ∈ E, z i).re := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert i E hi ih =>
    have hs := fun j (hj : j ∈ E) => h j (mem_insert_of_mem hj)
    obtain ⟨ha,hb⟩ := ih hs
    obtain ⟨hn,hr,hu,hv⟩ := h i (mem_insert_self _ _)
    have hr' := (Complex.re_le_norm _).trans hn
    have hm : ‖∏ j ∈ E, z j‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j hj => (hs j hj).1)
    have hi' : (z i).im * (∏ j ∈ E, z j).im ≤ v i := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm _).trans hm)).trans hv
    have hv' : 0 ≤ ∑ j ∈ E, v j :=
      sum_nonneg (fun j hj => (abs_nonneg _).trans (hs j hj).2.2.2)
    rw [sum_insert hi, sum_insert hi, prod_insert hi, Complex.mul_re]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left ha hr, mul_le_mul_of_nonneg_right hr' hv']
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr')
        (sub_nonneg.mpr ((Complex.re_le_norm _).trans hm))]

private lemma wave_sum (E : Finset ι) (f : ι → ℝ) :
    wave (∑ i ∈ E, f i) = ∏ i ∈ E, wave (f i) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert i E hi ih => rw [sum_insert hi, prod_insert hi, wave_add, ih]

variable {E : Finset ι} {n r : ι → ℕ} {θ : ι → ℝ} {D : ℝ} {s : Multiset ℕ}

private lemma local_size (h : BlockData E n r θ s D) (hD : 0 < D)
    {t : ℝ} (ht : 0 ≤ t) (htD : t ≤ D) {i : ι} (hi : i ∈ E) :
    (r i : ℝ) * (t / n i) ≤ t/D ∧ t/D ≤ 1 := by
  constructor
  · have := mul_le_mul_of_nonneg_left (h.size i hi) ht
    rw [show (r i : ℝ) * (t / n i) = t * ((r i : ℝ) / n i) by ring]
    simpa only [one_div, div_eq_mul_inv, one_mul] using this
  · exact (div_le_one hD).mpr htD

theorem signal_low (h : BlockData E n r θ s D) (hD : 0 < D)
    {N t : ℝ} (hN : D ≤ N) (ht : 0 ≤ t) (htD : t ≤ D) :
    let err := 2*t^3/D^2 + t/D
    let f := signal E n r θ (1-1/N/2) t
    (-err ≤ f ∧ 1-2*t^2/D-err ≤ f) := by
  have hN' := hD.trans_le hN
  let b (i : ι) := t / (n i : ℝ)
  let R (i : ι) := (r i : ℝ) * b i
  let m (i : ι) := -(θ i * R i / 2)
  let z (i : ι) := wave (m i) * blockChar (θ i) (r i) (b i)
  have hR (i : ι) : 0 ≤ R i := by unfold R b; positivity
  have hz (i : ι) (hi : i ∈ E) : ‖z i‖ ≤ 1 := by
    unfold z
    rw [norm_mul, wave_norm, one_mul]
    exact block_norm_le_one (h.prob i hi) _ _
  have hs : (∑ i ∈ E, θ i * R i) = 2*t := by
    rw [← h.mean, sum_mul]
    apply sum_congr rfl
    intro i _
    unfold R b
    ring
  have hu : (∑ i ∈ E, θ i * R i ^ 2) ≤ 2*t^2/D := by
    rw [show 2*t^2/D = 2*t * (t/D) by ring, ← hs, sum_mul]
    apply sum_le_sum
    intro i hi
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (local_size h hD ht htD hi).1
      (mul_nonneg (h.prob i hi).1 (hR i))
  have hv : (∑ i ∈ E, θ i * R i ^ 3) ≤ 2*t^3/D^2 := by
    rw [show 2*t^3/D^2 = 2*t * (t/D)^2 by ring, ← hs, sum_mul]
    apply sum_le_sum
    intro i hi
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hR i) (local_size h hD ht htD hi).1 2)
      (mul_nonneg (h.prob i hi).1 (hR i))
  obtain ⟨ha,hb⟩ := product_lower E z (fun i => θ i * R i ^ 2)
    (fun i => θ i * R i ^ 3) (by
      intro i hi
      have hR' : R i ≤ 1 := (local_size h hD ht htD hi).1.trans (local_size h hD ht htD hi).2
      have hc := centered_local (h.prob i hi) (by unfold b; positivity : 0 ≤ b i) hR'
      have hr : θ i * R i ^ 2 ≤ 1 :=
        (mul_le_of_le_one_left (sq_nonneg _) (h.prob i hi).2).trans (pow_le_one₀ (hR i) hR')
      exact ⟨hz i hi, (sub_nonneg.mpr hr).trans hc.1, hc⟩)
  have hm : (∑ i ∈ E, m i) = -t := by
    unfold m
    rw [sum_neg_distrib, ← sum_div, hs]
    ring
  let q := t/N/2
  have hq : t/N ≤ t/D := div_le_div_of_nonneg_left ht hD hN
  have hq' : q ≤ 1 := by unfold q; linarith [(div_le_one hD).mpr htD]
  have he : signal E n r θ (1-1/N/2) t = (wave q * ∏ i ∈ E, z i).re := by
    unfold signal z b
    rw [prod_mul_distrib, ← wave_sum, hm, ← mul_assoc, ← wave_add]
    rw [show -(t*(1-1/N/2)) = q + -t by unfold q; ring]
  have hn : ‖∏ i ∈ E, z i‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) hz
  have hd : (∏ i ∈ E, z i).re - (wave q * ∏ i ∈ E, z i).re ≤ t/D := by
    rw [← Complex.sub_re, ← one_sub_mul]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, norm_sub_rev]
    apply (mul_le_of_le_one_right (norm_nonneg _) hn).trans
    exact (wave_error (by unfold q; positivity) hq').trans (by unfold q; linarith)
  dsimp only
  rw [he]
  constructor <;> linarith

theorem product_middle (h : BlockData E n r θ s D) (hD : 0 < D)
    {t : ℝ} (ht : 0 < t) (htD : t ≤ D) :
    ‖∏ i ∈ E, blockChar (θ i) (r i) (t/n i)‖ ≤ 4096*D/t^2 := by
  let f (i : ι) := -(θ i * ((r i : ℝ)*(t/n i))^2 / 128)
  have hp : ‖∏ i ∈ E, blockChar (θ i) (r i) (t/n i)‖ ≤ Real.exp (∑ i ∈ E, f i) := by
    rw [norm_prod, Real.exp_sum]
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i hi
    by_cases hr : r i = 0
    · simpa [f, hr] using block_norm_le_one (h.prob i hi) (r i) (t / n i)
    have hb : 0 ≤ t/(n i : ℝ) := by positivity
    have hR := (local_size h hD ht.le htD hi).1.trans (local_size h hD ht.le htD hi).2
    have hr' : (1 : ℝ) ≤ r i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    have ha : |t/(n i : ℝ)| ≤ Real.pi := by
      rw [abs_of_nonneg hb]
      nlinarith [mul_le_mul_of_nonneg_right hr' hb, Real.two_le_pi]
    exact blockChar_bound (h.prob i hi).1 (h.prob i hi).2 ha (by positivity) hR
      (by rw [abs_of_nonneg hb])
  have hs : (∑ i ∈ E, f i) ≤ -(t^2/(4096*D)) := by
    calc
      _ = -(t^2/128 * ∑ i ∈ E, θ i * ((r i : ℝ)/n i)^2) := by
        rw [mul_sum, ← sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        unfold f
        ring
      _ ≤ -(t^2/128 * (1/(32*D))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left h.spread (by positivity))
      _ = _ := by ring
  apply (hp.trans (Real.exp_le_exp.mpr hs)).trans
  rw [Real.exp_neg, ← inv_div (a := t^2) (b := 4096*D)]
  exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t^2/(4096*D))])

end P312
