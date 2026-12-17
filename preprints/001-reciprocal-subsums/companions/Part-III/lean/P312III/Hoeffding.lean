import P312.Dimension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Trigonometric

set_option linter.unusedVariables false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- The symmetric integer interval `[-M, M]` used in the coefficient box. -/
def symBox (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)

lemma mem_symBox {M : ℕ} {b : ℤ} : b ∈ symBox M ↔ -((M : ℤ)) ≤ b ∧ b ≤ (M : ℤ) := by
  unfold symBox
  exact mem_Icc

lemma card_symBox (M : ℕ) : (symBox M).card = 2 * M + 1 := by
  unfold symBox
  rw [Int.card_Icc]
  omega

/-- Elementary MGF bound for a symmetric uniform integer on `[-M, M]`. -/
lemma sum_exp_mul_le (M : ℕ) (x : ℝ) :
    (∑ b ∈ symBox M, Real.exp (x * (b : ℝ))) ≤
      ((2 * M + 1 : ℕ) : ℝ) * Real.exp (((M : ℝ) * |x|) ^ 2 / 2) := by
  classical
  have hsym : (∑ b ∈ symBox M, Real.exp (-(x * (b : ℝ)))) =
      ∑ b ∈ symBox M, Real.exp (x * (b : ℝ)) := by
    have hinj : Set.InjOn (fun b : ℤ => -b) (symBox M) := by
      intro a _ b _ hab
      exact neg_injective hab
    have himg : (symBox M).image (fun b : ℤ => -b) = symBox M := by
      ext q
      simp only [mem_image, mem_symBox]
      constructor
      · rintro ⟨b, hb, rfl⟩
        omega
      · intro hq
        refine ⟨-q, ?_, by simp⟩
        omega
    calc
      (∑ b ∈ symBox M, Real.exp (-(x * (b : ℝ))))
          = ∑ b ∈ (symBox M).image (fun b : ℤ => -b), Real.exp (x * (b : ℝ)) := by
            rw [Finset.sum_image hinj]
            apply sum_congr rfl
            intro b hb
            simp
      _ = ∑ b ∈ symBox M, Real.exp (x * (b : ℝ)) := by rw [himg]
  have hcosh : (∑ b ∈ symBox M, Real.exp (x * (b : ℝ))) =
      ∑ b ∈ symBox M, Real.cosh (x * (b : ℝ)) := by
    have h2 : (2 : ℝ) * (∑ b ∈ symBox M, Real.exp (x * (b : ℝ))) =
        ∑ b ∈ symBox M, (Real.exp (x * (b : ℝ)) + Real.exp (-(x * (b : ℝ)))) := by
      calc
        (2 : ℝ) * (∑ b ∈ symBox M, Real.exp (x * (b : ℝ)))
            = (∑ b ∈ symBox M, Real.exp (x * (b : ℝ))) +
              (∑ b ∈ symBox M, Real.exp (x * (b : ℝ))) := by ring
        _ = (∑ b ∈ symBox M, Real.exp (x * (b : ℝ))) +
              (∑ b ∈ symBox M, Real.exp (-(x * (b : ℝ)))) := by rw [hsym]
        _ = ∑ b ∈ symBox M, (Real.exp (x * (b : ℝ)) + Real.exp (-(x * (b : ℝ)))) := by
              rw [sum_add_distrib]
    have hcosh_sum : (∑ b ∈ symBox M, Real.cosh (x * (b : ℝ))) =
        (1 / 2 : ℝ) * ∑ b ∈ symBox M, (Real.exp (x * (b : ℝ)) + Real.exp (-(x * (b : ℝ)))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      rw [Real.cosh_eq]
      ring
    rw [hcosh_sum, ← h2]
    ring
  have hbound (b : ℤ) (hb : b ∈ symBox M) :
      Real.cosh (x * (b : ℝ)) ≤ Real.exp (((M : ℝ) * |x|) ^ 2 / 2) := by
    have hb' : -((M : ℤ)) ≤ b ∧ b ≤ (M : ℤ) := mem_symBox.mp hb
    have hbabsZ : |b| ≤ (M : ℤ) := abs_le.mpr hb'
    have hbabs : |(b : ℝ)| ≤ (M : ℝ) := by
      have h : ((|b| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hbabsZ
      simpa [Int.cast_abs] using h
    have habs : |x * (b : ℝ)| ≤ (M : ℝ) * |x| := by
      rw [abs_mul, mul_comm (M : ℝ) |x|]
      exact mul_le_mul_of_nonneg_left hbabs (abs_nonneg x)
    have hm : |x * (b : ℝ)| ≤ abs ((M : ℝ) * |x|) := by
      rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) * |x|)]
    exact (Real.cosh_le_cosh.mpr hm).trans (Real.cosh_le_exp_half_sq _)
  calc
    (∑ b ∈ symBox M, Real.exp (x * (b : ℝ)))
        = ∑ b ∈ symBox M, Real.cosh (x * (b : ℝ)) := hcosh
    _ ≤ ∑ _b ∈ symBox M, Real.exp (((M : ℝ) * |x|) ^ 2 / 2) := by
      apply sum_le_sum
      intro b hb
      exact hbound b hb
    _ = ((symBox M).card : ℝ) * Real.exp (((M : ℝ) * |x|) ^ 2 / 2) := by simp
    _ = ((2 * M + 1 : ℕ) : ℝ) * Real.exp (((M : ℝ) * |x|) ^ 2 / 2) := by
      rw [card_symBox]

/-- Tensorisation of the symmetric MGF bound over the coefficient box. -/
lemma box_exp_bound (d M : ℕ) (c : Fin d → ℝ) (t : ℝ) :
    (∑ b ∈ P312.coeffBox d M,
        Real.exp (t * ∑ i, (b i : ℝ) * c i)) ≤
      (((2 * M + 1 : ℕ) : ℝ) ^ d) *
        Real.exp (t ^ 2 * (∑ i, ((M : ℝ) * |c i|) ^ 2) / 2) := by
  classical
  let s : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hbox : P312.coeffBox d M = Fintype.piFinset (fun _ : Fin d => s) := by
    rfl
  have hfactor : ∀ b : Fin d → ℤ,
      Real.exp (t * ∑ i, (b i : ℝ) * c i) =
        ∏ i : Fin d, Real.exp (t * ((b i : ℝ) * c i)) := by
    intro b
    rw [Finset.mul_sum, Real.exp_sum]
  have hsumfactor :
      (∑ b ∈ P312.coeffBox d M, Real.exp (t * ∑ i, (b i : ℝ) * c i)) =
        ∏ i : Fin d, ∑ b ∈ symBox M, Real.exp (t * ((b : ℝ) * c i)) := by
    calc
      (∑ b ∈ P312.coeffBox d M, Real.exp (t * ∑ i, (b i : ℝ) * c i))
          = ∑ b ∈ Fintype.piFinset (fun _ : Fin d => s),
              ∏ i : Fin d, Real.exp (t * ((b i : ℝ) * c i)) := by
                rw [← hbox]
                apply sum_congr rfl
                intro b hb
                exact hfactor b
      _ = ∏ i : Fin d, ∑ b ∈ s, Real.exp (t * ((b : ℝ) * c i)) := by
                exact Finset.sum_prod_piFinset s (fun i b => Real.exp (t * ((b : ℝ) * c i)))
      _ = ∏ i : Fin d, ∑ b ∈ symBox M, Real.exp (t * ((b : ℝ) * c i)) := by
                rfl
  have hsingle (i : Fin d) :
      (∑ b ∈ symBox M, Real.exp (t * ((b : ℝ) * c i))) ≤
        ((2 * M + 1 : ℕ) : ℝ) * Real.exp (((M : ℝ) * |t * c i|) ^ 2 / 2) := by
    have heq : (∑ b ∈ symBox M, Real.exp (t * ((b : ℝ) * c i))) =
        ∑ b ∈ symBox M, Real.exp ((t * c i) * (b : ℝ)) := by
      apply sum_congr rfl
      intro b hb
      congr 1
      ring
    rw [heq]
    exact sum_exp_mul_le M (t * c i)
  have hprod :
      (∏ i : Fin d, ∑ b ∈ symBox M, Real.exp (t * ((b : ℝ) * c i))) ≤
        ∏ i : Fin d, (((2 * M + 1 : ℕ) : ℝ) *
          Real.exp (((M : ℝ) * |t * c i|) ^ 2 / 2)) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact Finset.sum_nonneg (fun b hb => (Real.exp_pos _).le)
    · intro i hi
      exact hsingle i
  have hprod_eval :
      (∏ i : Fin d, (((2 * M + 1 : ℕ) : ℝ) *
          Real.exp (((M : ℝ) * |t * c i|) ^ 2 / 2))) =
        (((2 * M + 1 : ℕ) : ℝ) ^ d) *
          Real.exp (∑ i : Fin d, (((M : ℝ) * |t * c i|) ^ 2 / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
  have hexpsum : (∑ i : Fin d, (((M : ℝ) * |t * c i|) ^ 2 / 2)) =
      t ^ 2 * (∑ i, ((M : ℝ) * |c i|) ^ 2) / 2 := by
    have hterm : ∀ i : Fin d, (((M : ℝ) * |t * c i|) ^ 2 / 2) =
        (t ^ 2 / 2) * ((M : ℝ) * |c i|) ^ 2 := by
      intro i
      have htc : |t * c i| ^ 2 = t ^ 2 * |c i| ^ 2 := by
        rw [abs_mul, mul_pow, sq_abs]
      calc
        (((M : ℝ) * |t * c i|) ^ 2 / 2) = (M : ℝ) ^ 2 * |t * c i| ^ 2 / 2 := by ring
        _ = (M : ℝ) ^ 2 * (t ^ 2 * |c i| ^ 2) / 2 := by rw [htc]
        _ = (t ^ 2 / 2) * ((M : ℝ) * |c i|) ^ 2 := by ring
    calc
      (∑ i : Fin d, (((M : ℝ) * |t * c i|) ^ 2 / 2))
          = ∑ i : Fin d, (t ^ 2 / 2) * ((M : ℝ) * |c i|) ^ 2 := by
            apply sum_congr rfl
            intro i hi
            exact hterm i
      _ = (t ^ 2 / 2) * ∑ i : Fin d, ((M : ℝ) * |c i|) ^ 2 := by rw [Finset.mul_sum]
      _ = t ^ 2 * (∑ i, ((M : ℝ) * |c i|) ^ 2) / 2 := by ring
  rw [hsumfactor]
  calc
    (∏ i : Fin d, ∑ b ∈ symBox M, Real.exp (t * ((b : ℝ) * c i)))
        ≤ ∏ i : Fin d, (((2 * M + 1 : ℕ) : ℝ) *
          Real.exp (((M : ℝ) * |t * c i|) ^ 2 / 2)) := hprod
    _ = (((2 * M + 1 : ℕ) : ℝ) ^ d) *
          Real.exp (∑ i : Fin d, (((M : ℝ) * |t * c i|) ^ 2 / 2)) := hprod_eval
    _ = (((2 * M + 1 : ℕ) : ℝ) ^ d) *
          Real.exp (t ^ 2 * (∑ i, ((M : ℝ) * |c i|) ^ 2) / 2) := by rw [hexpsum]

/-- Pointwise negation preserves the coefficient box. -/
lemma sum_box_neg (d M : ℕ) (g : (Fin d → ℤ) → ℝ) :
    (∑ b ∈ P312.coeffBox d M, g (fun i => -b i)) =
      ∑ b ∈ P312.coeffBox d M, g b := by
  classical
  let T : Finset (Fin d → ℤ) := P312.coeffBox d M
  have hinj : Set.InjOn (fun b : Fin d → ℤ => fun i => -b i) (T : Set (Fin d → ℤ)) := by
    intro a _ b _ hab
    funext i
    exact neg_injective (congrFun hab i)
  have himg : T.image (fun b : Fin d → ℤ => fun i => -b i) = T := by
    ext q
    simp only [mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hb' := (P312.coeffBox_mem).mp hb
      rw [P312.coeffBox_mem]
      intro i
      simpa using hb' i
    · intro hq
      have hq' := (P312.coeffBox_mem).mp hq
      refine ⟨fun i => -q i, ?_, ?_⟩
      · rw [P312.coeffBox_mem]
        intro i
        simpa using hq' i
      · funext i
        simp
  calc
    (∑ b ∈ P312.coeffBox d M, g (fun i => -b i))
        = ∑ b ∈ T.image (fun b : Fin d → ℤ => fun i => -b i), g b := by
          change (∑ b ∈ T, g ((fun b : Fin d → ℤ => fun i => -b i) b)) = _
          rw [Finset.sum_image hinj]
    _ = ∑ b ∈ P312.coeffBox d M, g b := by rw [himg]

/-- Finite Chernoff/Hoeffding tail bound for a linear functional on the
symmetric coefficient box. -/
lemma box_filter_abs_le (d M : ℕ) (c : Fin d → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (((P312.coeffBox d M).filter fun b =>
        lam ≤ |∑ i, (b i : ℝ) * c i|).card : ℝ) ≤
      2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) *
        Real.exp (-(lam ^ 2) / (2 * (∑ i, ((M : ℝ) * |c i|) ^ 2))) := by
  classical
  let B : Finset (Fin d → ℤ) := P312.coeffBox d M
  let S : (Fin d → ℤ) → ℝ := fun b => ∑ i, (b i : ℝ) * c i
  let V : ℝ := ∑ i, ((M : ℝ) * |c i|) ^ 2
  have hcard : (B.card : ℝ) = ((2 * M + 1 : ℕ) : ℝ) ^ d := by
    simp [B, P312.coeffBox_card]
  have hVnonneg : 0 ≤ V := by
    apply sum_nonneg
    intro i hi
    positivity
  by_cases hV : V = 0
  · have hSzero : ∀ b ∈ B, S b = 0 := by
      intro b hb
      have hterms : ∀ i ∈ (Finset.univ : Finset (Fin d)), ((M : ℝ) * |c i|) ^ 2 = 0 := by
        apply (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (f := fun i => ((M : ℝ) * |c i|) ^ 2) (fun i hi => by positivity)).mp
        simpa [V] using hV
      have hb' := (P312.coeffBox_mem).mp hb
      unfold S
      apply sum_eq_zero
      intro i hi
      have hi0 := hterms i hi
      have hsq : (M : ℝ) * |c i| = 0 := by
        have := sq_eq_zero_iff.mp hi0
        exact this
      have hprod : (M : ℝ) * |c i| * |(b i : ℝ)| = 0 := by rw [hsq]; ring
      by_cases hM : M = 0
      · have : b i = 0 := by
          have hbabs : |b i| ≤ (M : ℤ) := (P312.coeffBox_mem).mp hb i
          have hM0 : (M : ℤ) = 0 := by simp [hM]
          rw [hM0] at hbabs
          have hb0 : |b i| = 0 := le_antisymm hbabs (abs_nonneg _)
          have hnat : ((b i).natAbs : ℤ) = 0 := by
            rw [Int.natCast_natAbs]
            exact hb0
          have : (b i).natAbs = 0 := by omega
          exact Int.natAbs_eq_zero.mp this
        simp [this]
      · have hc0 : c i = 0 := by
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
          have hci_abs : |c i| = 0 := by
            rcases mul_eq_zero.mp hsq with h | h
            · linarith
            · exact h
          exact abs_eq_zero.mp hci_abs
        simp [hc0]
    have hempty : (B.filter fun b => lam ≤ |S b|) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hbm := mem_filter.mp hb
      have hzero := hSzero b hbm.1
      rw [hzero, abs_zero] at hbm
      linarith [hbm.2]
    rw [show (P312.coeffBox d M) = B from rfl]
    change ((B.filter fun b => lam ≤ |S b|).card : ℝ) ≤ _
    rw [hempty]
    simp only [card_empty, Nat.cast_zero]
    have hpowpos : 0 < ((2 * M + 1 : ℕ) : ℝ) ^ d := by positivity
    have hexp : 0 < Real.exp (-(lam ^ 2) / (2 * V)) := Real.exp_pos _
    positivity
  · have hVpos : 0 < V := lt_of_le_of_ne hVnonneg (Ne.symm hV)
    let t : ℝ := lam / V
    have htpos : 0 < t := div_pos hlam hVpos
    let Bad : Finset (Fin d → ℤ) := B.filter fun b => lam ≤ |S b|
    have hmarkov (b : Fin d → ℤ) (hb : b ∈ Bad) :
        (1 : ℝ) ≤ Real.exp (-(t * lam)) *
          (Real.exp (t * S b) + Real.exp (-(t * S b))) := by
      have hbabs : lam ≤ |S b| := (mem_filter.mp hb).2
      have hlow : Real.exp (t * lam) ≤
          Real.exp (t * S b) + Real.exp (-(t * S b)) := by
        by_cases hsign : 0 ≤ S b
        · have hSge : lam ≤ S b := by
            rw [abs_of_nonneg hsign] at hbabs
            exact hbabs
          have he : Real.exp (t * lam) ≤ Real.exp (t * S b) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSge htpos.le)
          linarith [Real.exp_pos (-(t * S b))]
        · have hSle : lam ≤ -S b := by
            have hneg : S b < 0 := lt_of_not_ge hsign
            rw [abs_of_neg hneg] at hbabs
            linarith
          have he : Real.exp (t * lam) ≤ Real.exp (-(t * S b)) := by
            apply Real.exp_le_exp.mpr
            have : t * lam ≤ t * (-S b) := mul_le_mul_of_nonneg_left hSle htpos.le
            nlinarith
          linarith [Real.exp_pos (t * S b)]
      have hpos := Real.exp_pos (-(t * lam))
      calc
        (1 : ℝ) = Real.exp (-(t * lam)) * Real.exp (t * lam) := by
          rw [← Real.exp_add]
          have hzero : -(t * lam) + t * lam = 0 := by ring
          rw [hzero, Real.exp_zero]
        _ ≤ Real.exp (-(t * lam)) *
            (Real.exp (t * S b) + Real.exp (-(t * S b))) :=
          mul_le_mul_of_nonneg_left hlow hpos.le
    have hsumBad : (Bad.card : ℝ) ≤ ∑ b ∈ Bad, Real.exp (-(t * lam)) *
        (Real.exp (t * S b) + Real.exp (-(t * S b))) := by
      have hconst : (∑ _b ∈ Bad, (1 : ℝ)) = (Bad.card : ℝ) := by simp
      rw [← hconst]
      exact sum_le_sum hmarkov
    have hsubset : (∑ b ∈ Bad, Real.exp (-(t * lam)) *
        (Real.exp (t * S b) + Real.exp (-(t * S b)))) ≤
        Real.exp (-(t * lam)) *
          (∑ b ∈ B, (Real.exp (t * S b) + Real.exp (-(t * S b)))) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro b hb _
      exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hnegSum : (∑ b ∈ B, Real.exp (-(t * S b))) =
        ∑ b ∈ B, Real.exp (t * S b) := by
      calc
        (∑ b ∈ B, Real.exp (-(t * S b)))
            = ∑ b ∈ B, Real.exp (t * S (fun i => -b i)) := by
              apply sum_congr rfl
              intro b hb
              congr 1
              have hSb : S (fun i => -b i) = -S b := by
                unfold S
                rw [← Finset.sum_neg_distrib]
                apply sum_congr rfl
                intro i hi
                simp
              rw [hSb]
              ring
        _ = ∑ b ∈ B, Real.exp (t * S b) := by
              simpa [B, S] using (sum_box_neg d M (fun b => Real.exp (t * S b)))
    have htwo : (∑ b ∈ B, (Real.exp (t * S b) + Real.exp (-(t * S b)))) =
        2 * ∑ b ∈ B, Real.exp (t * S b) := by
      rw [sum_add_distrib, hnegSum]
      ring
    have hbox := box_exp_bound d M c t
    have hsumExp : (∑ b ∈ B, Real.exp (t * S b)) ≤
        (((2 * M + 1 : ℕ) : ℝ) ^ d) * Real.exp (t ^ 2 * V / 2) := by
      simpa [B, S, V] using hbox
    have htwoBound : (∑ b ∈ B, (Real.exp (t * S b) + Real.exp (-(t * S b)))) ≤
        2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) * Real.exp (t ^ 2 * V / 2) := by
      rw [htwo]
      nlinarith [hsumExp, show (0:ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ)^d * Real.exp (t^2 * V / 2) by positivity]
    have hbound1 : (Bad.card : ℝ) ≤
        Real.exp (-(t * lam)) * (2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) * Real.exp (t ^ 2 * V / 2)) := by
      exact (hsumBad.trans hsubset).trans
        (mul_le_mul_of_nonneg_left htwoBound (Real.exp_pos _).le)
    have hexponent : -(t * lam) + t ^ 2 * V / 2 = -(lam ^ 2) / (2 * V) := by
      unfold t
      field_simp [hV]
      ring
    have hrhs : Real.exp (-(t * lam)) *
        (2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) * Real.exp (t ^ 2 * V / 2)) =
        2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) * Real.exp (-(lam ^ 2) / (2 * V)) := by
      calc
        Real.exp (-(t * lam)) *
            (2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) * Real.exp (t ^ 2 * V / 2))
            = 2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) *
                (Real.exp (-(t * lam)) * Real.exp (t ^ 2 * V / 2)) := by ring
        _ = 2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) *
                Real.exp (-(t * lam) + t ^ 2 * V / 2) := by rw [Real.exp_add]
        _ = 2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) * Real.exp (-(lam ^ 2) / (2 * V)) := by
              rw [hexponent]
    rw [show (P312.coeffBox d M) = B from rfl]
    change (Bad.card : ℝ) ≤ _
    rw [hrhs] at hbound1
    simpa [V] using hbound1

end

end P312III
