module

public import P312II.SampleDefs

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

def sampleDelta (P : Finset ℕ) (T m : ℕ) (S : Finset ℕ) : ℝ :=
  (∑ p ∈ P, (sampleB T m S p : ℝ) / (p : ℝ)) - 1

lemma sampleCenter_sum (P S : Finset ℕ) {T m : ℕ}
    (hPcard : P.card = T) (hScard : S.card = m) (hSP : S ⊆ P)
    (hT : 0 < T) (hm : 0 < m) :
    (∑ p ∈ P, (1 / (2 * (T : ℝ)) +
      (if p ∈ S then 1 / (2 * (m : ℝ)) else 0))) = 1 := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ p ∈ P, (1 : ℝ) / (2 * (T : ℝ))) = 1 / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hPcard]
    field_simp
  have h2 : (∑ p ∈ P, (if p ∈ S then (1 : ℝ) / (2 * (m : ℝ)) else 0)) = 1 / 2 := by
    rw [Finset.sum_ite_mem, Finset.inter_comm, Finset.inter_eq_left.mpr hSP, Finset.sum_const,
      nsmul_eq_mul, hScard]
    field_simp
  rw [h1, h2]
  norm_num

lemma sample_sum_inv_le {P : Finset ℕ} {y : ℝ} (hy : ∀ p ∈ P, Real.exp y ≤ (p : ℝ)) :
    (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ (P.card : ℝ) * Real.exp (-y) := by
  calc
    (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤
        ∑ _p ∈ P, Real.exp (-y) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le (Real.exp_pos y) (hy p hp)
      have h : Real.exp (-y) = 1 / Real.exp y := by rw [Real.exp_neg, one_div]
      rw [h]
      exact one_div_le_one_div_of_le (Real.exp_pos y) (hy p hp)
    _ = (P.card : ℝ) * Real.exp (-y) := by simp

lemma sample_delta_bounds {P S : Finset ℕ} {T m : ℕ} {y : ℝ}
    (hPcard : P.card = T) (hScard : S.card = m) (hSP : S ⊆ P)
    (hT : 0 < T) (hm : 0 < m) (hy : ∀ p ∈ P, Real.exp y ≤ (p : ℝ)) :
    -(T : ℝ) * Real.exp (-y) ≤ sampleDelta P T m S ∧
      sampleDelta P T m S ≤ (T : ℝ) * Real.exp (-y) := by
  have hp0 : ∀ p ∈ P, 0 < p := by
    intro p hp
    exact_mod_cast (lt_of_lt_of_le (Real.exp_pos y) (hy p hp) : (0 : ℝ) < p)
  have hle : (∑ p ∈ P, (sampleB T m S p : ℝ) / (p : ℝ)) ≤ 1 := by
    calc
      (∑ p ∈ P, (sampleB T m S p : ℝ) / (p : ℝ)) ≤
          ∑ p ∈ P, (1 / (2 * (T : ℝ)) +
            (if p ∈ S then 1 / (2 * (m : ℝ)) else 0)) := by
        apply Finset.sum_le_sum
        intro p hp
        exact sampleB_div_le (hp0 p hp)
      _ = 1 := sampleCenter_sum P S hPcard hScard hSP hT hm
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, hPcard]
    exact hT
  have hlt : (∑ p ∈ P, (sampleB T m S p : ℝ) / (p : ℝ)) +
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) > 1 := by
    calc
      1 = ∑ p ∈ P, (1 / (2 * (T : ℝ)) +
            (if p ∈ S then 1 / (2 * (m : ℝ)) else 0)) :=
          (sampleCenter_sum P S hPcard hScard hSP hT hm).symm
      _ < ∑ p ∈ P, ((sampleB T m S p : ℝ) / (p : ℝ) + 1 / (p : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hPne (fun p hp => sampleB_lt_div_add (hp0 p hp))
      _ = (∑ p ∈ P, (sampleB T m S p : ℝ) / (p : ℝ)) +
            (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by rw [Finset.sum_add_distrib]
  have hinv := sample_sum_inv_le (P := P) (y := y) hy
  have hPcardR : (P.card : ℝ) = T := by exact_mod_cast hPcard
  rw [hPcardR] at hinv
  constructor
  · dsimp [sampleDelta]
    linarith
  · dsimp [sampleDelta]
    linarith

end

end P312II