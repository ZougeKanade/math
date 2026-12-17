import P312III.FourierKernel
import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

@[expose] public section

namespace P312III

open Finset

noncomputable section

lemma cphase_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    cphase (∑ i ∈ s, f i) = ∏ i ∈ s, cphase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cphase_zero]
  | @insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha, cphase_add, ih]

lemma norm_cphase_sub_one_le_mul (y : ℝ) (hy : |y| ≤ 1 / (4 * Real.pi)) :
    ‖cphase y - 1‖ ≤ 4 * Real.pi * |y| := by
  have hpipos : 0 < Real.pi := Real.pi_pos
  have hnorm : ‖(((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.pi * |y| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have harg_le1 : ‖(((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [hnorm]
    have hy' : 2 * Real.pi * |y| ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2 * Real.pi)
      have h2 : 2 * Real.pi * (1 / (4 * Real.pi)) = 1 / 2 := by
        field_simp [hpipos.ne']
        ring
      linarith
    linarith
  have h := Complex.norm_exp_sub_one_le harg_le1
  have hphase : cphase y = Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := rfl
  rw [← hphase] at h
  calc
    ‖cphase y - 1‖ ≤ 2 * ‖(((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)‖ := h
    _ = 4 * Real.pi * |y| := by rw [hnorm]; ring

/-- Fejér kernel `(1/K) |∑_{a<K} e(ay)|²`. -/
def fejerK (K : ℕ) (y : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ‖geomSum (cphase y) K‖ ^ 2

lemma fejerK_nonneg (K : ℕ) (y : ℝ) : 0 ≤ fejerK K y := by
  unfold fejerK
  positivity

/-- Lower bound for the Fejér kernel on `|y| ≤ r` when `K r ≤ 1/32`. -/
lemma fejerK_lower {K : ℕ} (hK : 0 < K) {y r : ℝ} (hy : |y| ≤ r) (hr : 0 ≤ r)
    (hKr : (K : ℝ) * r ≤ 1 / 32) : (K : ℝ) / 4 ≤ fejerK K y := by
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hsum_eq : geomSum (cphase y) K =
      ∑ u ∈ Finset.range K, cphase ((u : ℝ) * y) := by
    unfold geomSum
    apply Finset.sum_congr rfl
    intro u hu
    rw [cphase_nat_mul]
  have hdiff : geomSum (cphase y) K - (K : ℂ) =
      ∑ u ∈ Finset.range K, (cphase ((u : ℝ) * y) - 1) := by
    rw [hsum_eq]
    rw [Finset.sum_sub_distrib]
    simp
  have hterm (u : ℕ) (hu : u ∈ Finset.range K) :
      ‖cphase ((u : ℝ) * y) - 1‖ ≤ 4 * Real.pi * ((u : ℝ) * |y|) := by
    have huK : u ≤ K := le_of_lt (Finset.mem_range.mp hu)
    have huR : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast huK
    have hyu : |(u : ℝ) * y| ≤ 1 / (4 * Real.pi) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u)]
      have h1 : (u : ℝ) * |y| ≤ (K : ℝ) * r := by
        exact mul_le_mul huR hy (abs_nonneg _) hKpos.le
      have h2 : (K : ℝ) * r ≤ 1 / 32 := hKr
      have hfrac : (1 : ℝ) / 32 ≤ 1 / (4 * Real.pi) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.pi_lt_four]
      linarith
    have h := norm_cphase_sub_one_le_mul ((u : ℝ) * y) hyu
    calc
      ‖cphase ((u : ℝ) * y) - 1‖ ≤ 4 * Real.pi * |(u : ℝ) * y| := h
      _ = 4 * Real.pi * ((u : ℝ) * |y|) := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u)]
  have hbound : ‖geomSum (cphase y) K - (K : ℂ)‖ ≤ (Real.pi / 8) * (K : ℝ) := by
    rw [hdiff]
    calc
      ‖∑ u ∈ Finset.range K, (cphase ((u : ℝ) * y) - 1)‖
          ≤ ∑ u ∈ Finset.range K, ‖cphase ((u : ℝ) * y) - 1‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ Finset.range K, (4 * Real.pi * |y|) * (u : ℝ) := by
            apply sum_le_sum
            intro u hu
            have h := hterm u hu
            have hrew : 4 * Real.pi * ((u : ℝ) * |y|) =
                (4 * Real.pi * |y|) * (u : ℝ) := by ring
            linarith
      _ = (4 * Real.pi * |y|) * ∑ u ∈ Finset.range K, (u : ℝ) := by
            rw [Finset.mul_sum]
      _ ≤ (Real.pi / 8) * (K : ℝ) := by
            have hyK : |y| * (K : ℝ) ≤ 1 / 32 := by
              have h1 := mul_le_mul_of_nonneg_right hy hKpos.le
              have h2 : r * (K : ℝ) ≤ 1 / 32 := by
                have h2' : r * (K : ℝ) = (K : ℝ) * r := by ring
                rw [h2']
                exact hKr
              linarith
            have hsum_le : (∑ u ∈ Finset.range K, (u : ℝ)) ≤ (K : ℝ) * (K : ℝ) := by
              calc
                (∑ u ∈ Finset.range K, (u : ℝ)) ≤
                    ∑ _u ∈ Finset.range K, (K : ℝ) := by
                  apply sum_le_sum
                  intro u hu
                  exact_mod_cast (le_of_lt (Finset.mem_range.mp hu))
                _ = (K : ℝ) * (K : ℝ) := by simp
            have hstep1 : (4 * Real.pi * |y|) * (∑ u ∈ Finset.range K, (u : ℝ)) ≤
                (4 * Real.pi * |y|) * ((K : ℝ) * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
            have hstep2 : (4 * Real.pi * |y|) * ((K : ℝ) * (K : ℝ)) =
                4 * Real.pi * (|y| * (K : ℝ)) * (K : ℝ) := by ring
            rw [hstep2] at hstep1
            have hstep3 : 4 * Real.pi * (|y| * (K : ℝ)) * (K : ℝ) ≤
                (Real.pi / 8) * (K : ℝ) := by
              have hcoef : 4 * Real.pi * (|y| * (K : ℝ)) ≤ 4 * Real.pi * (1 / 32) :=
                mul_le_mul_of_nonneg_left hyK (by positivity)
              have hcoef' : (4 * Real.pi * (1 / 32)) * (K : ℝ) = (Real.pi / 8) * (K : ℝ) := by
                ring
              rw [← hcoef']
              exact mul_le_mul_of_nonneg_right hcoef hKpos.le
            exact hstep1.trans hstep3
  have hsqrt : (K : ℝ) / 2 ≤ ‖geomSum (cphase y) K‖ := by
    have h1 : ‖geomSum (cphase y) K‖ ≥ (K : ℝ) - ‖geomSum (cphase y) K - (K : ℂ)‖ := by
      have hdist := norm_sub_norm_le (K : ℂ) (geomSum (cphase y) K)
      have hKnorm : ‖(K : ℂ)‖ = (K : ℝ) := Complex.norm_natCast K
      have hrev : ‖(K : ℂ) - geomSum (cphase y) K‖ =
          ‖geomSum (cphase y) K - (K : ℂ)‖ := norm_sub_rev _ _
      rw [hKnorm, hrev] at hdist
      linarith
    have hpi : (Real.pi / 8) * (K : ℝ) ≤ (K : ℝ) / 2 := by
      have hpi' : Real.pi / 8 ≤ 1 / 2 := by nlinarith [Real.pi_lt_four]
      calc
        (Real.pi / 8) * (K : ℝ) ≤ (1 / 2) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right hpi' hKpos.le
        _ = (K : ℝ) / 2 := by ring
    linarith
  have hsq : ((K : ℝ) / 2) ^ 2 ≤ ‖geomSum (cphase y) K‖ ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) hsqrt 2
  unfold fejerK
  have hpos := Real.sqrt_nonneg (‖geomSum (cphase y) K‖)
  have hsqnonneg : 0 ≤ ‖geomSum (cphase y) K‖ ^ 2 := sq_nonneg _
  -- `1/K * K²/4 = K/4`
  calc
    (K : ℝ) / 4 = (1 / (K : ℝ)) * ((K : ℝ) ^ 2 / 4) := by
      field_simp [hKpos.ne']
    _ ≤ (1 / (K : ℝ)) * ‖geomSum (cphase y) K‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [hsq]

/-- Complex box characteristic function, factored over coordinates. -/
def boxChar (x a : ℝ) (S : Finset ℕ) (n : ℤ) : ℂ :=
  ∏ p : S, factorSum (p : ℕ) (cap2 x a (p : ℕ) + 1) n

lemma box_card_eq_prod (x a : ℝ) (S : Finset ℕ) :
    (box x a S).card = ∏ p : S, (cap2 x a (p : ℕ) + 1) := by
  unfold box
  rw [Fintype.card_piFinset]
  simp

lemma box_card_pos_fourier (x a : ℝ) (S : Finset ℕ) : 0 < (box x a S).card := by
  classical
  have hnonempty : (box x a S).Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    rw [box, Fintype.mem_piFinset]
    intro p
    rw [mem_range]
    omega
  exact Finset.card_pos.mpr hnonempty

/-- Average of a complex function over the product box. -/
def boxAvgC (x a : ℝ) (S : Finset ℕ) (f : (S → ℕ) → ℂ) : ℂ :=
  ((((box x a S).card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ u ∈ box x a S, f u

lemma prod_inv_nat_complex {α : Type} (s : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, 0 < f a) :
    (∏ a ∈ s, ((((1 : ℝ) / (f a : ℝ) : ℝ) : ℂ))) =
      ((((∏ a ∈ s, f a : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfa : 0 < f a := hf a (mem_insert_self a s)
      have hfs : ∀ b ∈ s, 0 < f b := fun b hb => hf b (mem_insert_of_mem hb)
      rw [prod_insert ha, prod_insert ha, ih hfs]
      have hfaR : (f a : ℝ) ≠ 0 := by positivity
      have hprodpos : (0 : ℝ) < ((∏ b ∈ s, f b : ℕ) : ℝ) := by
        have : 0 < (∏ b ∈ s, f b : ℕ) := Finset.prod_pos hfs
        exact_mod_cast this
      have hprodne : (((∏ b ∈ s, f b : ℕ) : ℝ)) ≠ 0 := hprodpos.ne'
      rw [← Complex.ofReal_mul]
      congr 1
      push_cast
      field_simp [hfaR, hprodne]

lemma box_avg_phase (x a : ℝ) (S : Finset ℕ) (n : ℤ) :
    boxAvgC x a S (fun u => cphase ((n : ℝ) * boxSum S u)) = boxChar x a S n := by
  classical
  have hcardpos : 0 < (box x a S).card := box_card_pos_fourier x a S
  have hcardR : (0 : ℝ) < ((box x a S).card : ℝ) := by exact_mod_cast hcardpos
  have hsum : (∑ u ∈ box x a S, cphase ((n : ℝ) * boxSum S u)) =
      ∏ p : S, ∑ k ∈ Finset.range (cap2 x a (p : ℕ) + 1),
        cphase (((n : ℝ) * (k : ℝ)) / ((p : ℕ) : ℝ)) := by
    calc
      (∑ u ∈ box x a S, cphase ((n : ℝ) * boxSum S u))
          = ∑ u ∈ Fintype.piFinset (fun p : S => Finset.range (cap2 x a (p : ℕ) + 1)),
              ∏ p : S, cphase (((n : ℝ) * (u p : ℝ)) / ((p : ℕ) : ℝ)) := by
                unfold box
                apply sum_congr rfl
                intro u hu
                unfold boxSum
                rw [Finset.mul_sum, cphase_sum]
                apply prod_congr rfl
                intro p hp
                congr 1
                ring
      _ = ∏ p : S, ∑ k ∈ Finset.range (cap2 x a (p : ℕ) + 1),
              cphase (((n : ℝ) * (k : ℝ)) / ((p : ℕ) : ℝ)) := by
                exact (Finset.prod_univ_sum
                  (t := fun p : S => Finset.range (cap2 x a (p : ℕ) + 1))
                  (f := fun p k => cphase (((n : ℝ) * (k : ℝ)) / ((p : ℕ) : ℝ)))).symm
  have hconstprod : (∏ p : S, ((((1 : ℝ) / ((cap2 x a (p : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ))) =
      ((((box x a S).card : ℝ)⁻¹ : ℝ) : ℂ) := by
    classical
    have hf : ∀ p ∈ (Finset.univ : Finset S), 0 < (cap2 x a (p : ℕ) + 1 : ℕ) := by
      intro p hp; omega
    have h := prod_inv_nat_complex (univ : Finset S) (fun p : S => cap2 x a (p : ℕ) + 1) hf
    simpa [box_card_eq_prod] using h
  have hfactor (p : S) :
      factorSum (p : ℕ) (cap2 x a (p : ℕ) + 1) n =
        ((((1 : ℝ) / ((cap2 x a (p : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
          ∑ k ∈ Finset.range (cap2 x a (p : ℕ) + 1),
            cphase (((n : ℝ) * (k : ℝ)) / ((p : ℕ) : ℝ)) := by
    rfl
  calc
    boxAvgC x a S (fun u => cphase ((n : ℝ) * boxSum S u))
        = ((((box x a S).card : ℝ)⁻¹ : ℝ) : ℂ) *
            ∏ p : S, ∑ k ∈ Finset.range (cap2 x a (p : ℕ) + 1),
              cphase (((n : ℝ) * (k : ℝ)) / ((p : ℕ) : ℝ)) := by
          unfold boxAvgC
          rw [hsum]
    _ = (∏ p : S, ((((1 : ℝ) / ((cap2 x a (p : ℕ) + 1 : ℕ) : ℝ) : ℝ) : ℂ))) *
          ∏ p : S, ∑ k ∈ Finset.range (cap2 x a (p : ℕ) + 1),
            cphase (((n : ℝ) * (k : ℝ)) / ((p : ℕ) : ℝ)) := by
          rw [hconstprod]
    _ = ∏ p : S, factorSum (p : ℕ) (cap2 x a (p : ℕ) + 1) n := by
          rw [← Finset.prod_mul_distrib]
          apply prod_congr rfl
          intro p hp
          rw [hfactor p]
    _ = boxChar x a S n := rfl

end

end P312III
