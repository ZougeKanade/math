import P312III.GeneralFejer

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- Coefficient box on an ordered tuple of primes (repetitions allowed at this stage). -/
def tupleBox (x a : ℝ) {m : ℕ} (f : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun i : Fin m => Finset.range (cap2 x a (f i) + 1)

/-- Reciprocal sum over the tuple with position coefficients. -/
def tupleSum {m : ℕ} (f u : Fin m → ℕ) : ℝ :=
  ∑ i : Fin m, (u i : ℝ) / (f i : ℝ)

/-- Exact finite concentration probability on the tuple box. -/
def tupleProb (x a : ℝ) {m : ℕ} (f : Fin m → ℕ) (h z : ℝ) : ℝ :=
  (((tupleBox x a f).filter fun u => |tupleSum f u - z| ≤ h).card : ℝ) /
    ((tupleBox x a f).card : ℝ)

/-- Product Fourier characteristic factor on the tuple box. -/
def tupleChar (x a : ℝ) {m : ℕ} (f : Fin m → ℕ) (n : ℤ) : ℂ :=
  ∏ i : Fin m, factorSum (f i) (cap2 x a (f i) + 1) n

lemma tupleBox_card_eq_prod (x a : ℝ) {m : ℕ} (f : Fin m → ℕ) :
    (tupleBox x a f).card = ∏ i : Fin m, (cap2 x a (f i) + 1) := by
  unfold tupleBox
  rw [Fintype.card_piFinset]
  simp

lemma tupleBox_card_pos (x a : ℝ) {m : ℕ} (f : Fin m → ℕ) :
    0 < (tupleBox x a f).card := by
  classical
  have hnonempty : (tupleBox x a f).Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    rw [tupleBox, Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    omega
  exact Finset.card_pos.mpr hnonempty

lemma tupleChar_eq_avgChar (x a : ℝ) {m : ℕ} (f : Fin m → ℕ)
    (hfpos : ∀ i, 0 < f i) (n : ℤ) :
    tupleChar x a f n = avgChar (tupleBox x a f) (tupleSum f) n := by
  classical
  let M : Fin m → ℕ := fun i => cap2 x a (f i) + 1
  have hcardpos : 0 < (tupleBox x a f).card := tupleBox_card_pos x a f
  have hcardR : 0 < ((tupleBox x a f).card : ℝ) := by exact_mod_cast hcardpos
  have hsum : (∑ u ∈ tupleBox x a f, cphase ((n : ℝ) * tupleSum f u)) =
      ∏ i : Fin m, ∑ k ∈ Finset.range (M i),
        cphase (((n : ℝ) * (k : ℝ)) / ((f i : ℕ) : ℝ)) := by
    calc
      (∑ u ∈ tupleBox x a f, cphase ((n : ℝ) * tupleSum f u))
          = ∑ u ∈ Fintype.piFinset (fun i : Fin m => Finset.range (M i)),
              ∏ i : Fin m, cphase (((n : ℝ) * (u i : ℝ)) / ((f i : ℕ) : ℝ)) := by
                unfold tupleBox
                apply sum_congr rfl
                intro u hu
                unfold tupleSum
                rw [Finset.mul_sum, cphase_sum]
                apply prod_congr rfl
                intro i hi
                congr 1
                ring
      _ = ∏ i : Fin m, ∑ k ∈ Finset.range (M i),
              cphase (((n : ℝ) * (k : ℝ)) / ((f i : ℕ) : ℝ)) := by
                exact (Finset.prod_univ_sum
                  (t := fun i : Fin m => Finset.range (M i))
                  (f := fun i k => cphase (((n : ℝ) * (k : ℝ)) / ((f i : ℕ) : ℝ)))).symm
  have hconstprod :
      (∏ i : Fin m, ((((1 : ℝ) / (M i : ℝ) : ℝ) : ℂ))) =
        ((((tupleBox x a f).card : ℝ)⁻¹ : ℝ) : ℂ) := by
    have hf : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 < M i := by
      intro i hi; dsimp [M]; omega
    have h := prod_inv_nat_complex (Finset.univ : Finset (Fin m)) M hf
    have hcard : (∏ i ∈ (Finset.univ : Finset (Fin m)), M i) = (tupleBox x a f).card := by
      simpa using (tupleBox_card_eq_prod x a f).symm
    simpa [M, hcard] using h
  have hfactor (i : Fin m) :
      factorSum (f i) (M i) n =
        ((((1 : ℝ) / (M i : ℝ) : ℝ) : ℂ)) *
          ∑ k ∈ Finset.range (M i),
            cphase (((n : ℝ) * (k : ℝ)) / ((f i : ℕ) : ℝ)) := rfl
  unfold avgChar tupleChar
  calc
    (∏ i : Fin m, factorSum (f i) (M i) n)
        = ∏ i : Fin m, (((((1 : ℝ) / (M i : ℝ) : ℝ) : ℂ)) *
            ∑ k ∈ Finset.range (M i),
              cphase (((n : ℝ) * (k : ℝ)) / ((f i : ℕ) : ℝ))) := by
          apply prod_congr rfl
          intro i hi
          exact hfactor i
    _ = (∏ i : Fin m, ((((1 : ℝ) / (M i : ℝ) : ℝ) : ℂ))) *
          ∏ i : Fin m, ∑ k ∈ Finset.range (M i),
            cphase (((n : ℝ) * (k : ℝ)) / ((f i : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib]
    _ = ((((tupleBox x a f).card : ℝ)⁻¹ : ℝ) : ℂ) *
          ∏ i : Fin m, ∑ k ∈ Finset.range (M i),
            cphase (((n : ℝ) * (k : ℝ)) / ((f i : ℕ) : ℝ)) := by
          rw [hconstprod]
    _ = ((((tupleBox x a f).card : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ u ∈ tupleBox x a f, cphase ((n : ℝ) * tupleSum f u) := by
          rw [hsum]

/-- Fejér bound for a tuple box, with the characteristic function expressed as a product. -/
lemma tupleProb_le_charSum (x a : ℝ) {m : ℕ} (f : Fin m → ℕ)
    (hfpos : ∀ i, 0 < f i) (h z : ℝ) {K : ℕ} (hK : 0 < K)
    (hh : 0 ≤ h) (hKh : (K : ℝ) * h ≤ 1 / 32) :
    tupleProb x a f h z ≤
      (4 / (K : ℝ)) *
        ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖tupleChar x a f n‖ := by
  classical
  have hbase := finite_fejer_prob_bound (tupleBox x a f) (tupleBox_card_pos x a f)
    (tupleSum f) h z hK hh hKh
  have hEq : ∀ n : ℤ, avgChar (tupleBox x a f) (tupleSum f) n = tupleChar x a f n := by
    intro n
    exact (tupleChar_eq_avgChar x a f hfpos n).symm
  have hsumEq : (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ‖avgChar (tupleBox x a f) (tupleSum f) n‖) =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ‖tupleChar x a f n‖ := by
    apply sum_congr rfl
    intro n hn
    rw [hEq n]
  simpa [tupleProb, hsumEq] using hbase

end

end P312III
