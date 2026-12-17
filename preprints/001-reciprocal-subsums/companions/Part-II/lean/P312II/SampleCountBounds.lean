module
public import P312II.SampleSub

/-! Integer bounds for the sampled multiplicities. -/
@[expose] public section
open scoped BigOperators Classical

namespace P312II
noncomputable section

lemma abs_incDelta_le (h : ℕ) (z : Inc h) : |incDelta h z| ≤ (h : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast incDelta_natAbs_le h z

lemma abs_sampleEta0_le (P : Finset ℕ) (x : ℝ) (T J : ℕ)
    (ω : Π p : PCols P, Fin J → Inc (sampleH0 x T p.val)) (p : PCols P) :
    |sampleEta0 P x T J ω p| ≤ (J : ℤ) * (sampleH0 x T p.val : ℤ) := by
  unfold sampleEta0
  calc
    |∑ j : Fin J, incDelta (sampleH0 x T p.val) (ω p j)|
        ≤ ∑ j : Fin J, |incDelta (sampleH0 x T p.val) (ω p j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin J, (sampleH0 x T p.val : ℤ) := by
          apply Finset.sum_le_sum
          intro j _
          exact abs_incDelta_le _ _
    _ = (J : ℤ) * (sampleH0 x T p.val : ℤ) := by simp

lemma abs_sampleEta_le (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (ω : SampleDom P x T m J) (p : PCols P) :
    |sampleEta P x T m J S ω p| ≤
      (J : ℤ) * (sampleH0 x T p.val : ℤ) +
        (if p.val ∈ embRange P S then (sampleH1 m p.val : ℤ) else 0) := by
  unfold sampleEta
  by_cases h : p.val ∈ embRange P S
  · simp only [h, ite_true]
    calc
      |sampleEta0 P x T J ω.1 p + sampleEta1 P m ω.2 p|
          ≤ |sampleEta0 P x T J ω.1 p| + |sampleEta1 P m ω.2 p| := abs_add_le _ _
      _ ≤ (J : ℤ) * (sampleH0 x T p.val : ℤ) + (sampleH1 m p.val : ℤ) := by
            apply add_le_add (abs_sampleEta0_le P x T J ω.1 p)
            unfold sampleEta1
            exact abs_incDelta_le _ _
  · simp only [h, ite_false, add_zero]
    exact abs_sampleEta0_le P x T J ω.1 p

lemma sampleH0_le_div (x : ℝ) {T : ℕ} (hJ : 0 < sampleJ x) (hT : 0 < T) {p : ℕ} (_hp : 0 < p) :
    (sampleH0 x T p : ℝ) ≤ (p : ℝ) / (8 * (sampleJ x : ℝ) * (T : ℝ)) := by
  have hmul : (sampleH0 x T p : ℕ) * (8 * sampleJ x * T) ≤ p := by
    rw [sampleH0, sampleD]
    exact Nat.div_mul_le_self p (8 * sampleJ x * T)
  have hmulR : (sampleH0 x T p : ℝ) * (8 * (sampleJ x : ℝ) * (T : ℝ)) ≤ (p : ℝ) := by
    exact_mod_cast hmul
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hmulR

lemma sampleH1_le_div {m p : ℕ} (hm : 0 < m) (_hp : 0 < p) :
    (sampleH1 m p : ℝ) ≤ (p : ℝ) / (8 * (m : ℝ)) := by
  have hmul : (sampleH1 m p : ℕ) * (8 * m) ≤ p := by
    rw [sampleH1]
    exact Nat.div_mul_le_self p (8 * m)
  have hmulR : (sampleH1 m p : ℝ) * (8 * (m : ℝ)) ≤ (p : ℝ) := by
    exact_mod_cast hmul
  rw [le_div_iff₀ (by positivity)]
  exact hmulR

lemma sampleH0_term_le (x : ℝ) {T : ℕ} (hJ : 0 < sampleJ x) (hT : 0 < T) {p : ℕ}
    (hp : 0 < p) :
    (sampleJ x : ℝ) * (sampleH0 x T p : ℝ) / (p : ℝ) ≤ 1 / (8 * (T : ℝ)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hJne : (sampleJ x : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hJ)
  have h := mul_le_mul_of_nonneg_left (sampleH0_le_div x hJ hT hp)
    (by positivity : (0 : ℝ) ≤ (sampleJ x : ℝ))
  have hsimp : (sampleJ x : ℝ) * ((p : ℝ) / (8 * (sampleJ x : ℝ) * (T : ℝ))) =
      (p : ℝ) / (8 * (T : ℝ)) := by
    field_simp [hJne]
  rw [hsimp] at h
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_le_div_iff₀ hpR (by positivity)]
  nlinarith [h]

lemma sampleH1_term_le {m p : ℕ} (hm : 0 < m) (hp : 0 < p) :
    (sampleH1 m p : ℝ) / (p : ℝ) ≤ 1 / (8 * (m : ℝ)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h := sampleH1_le_div hm hp
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_le_div_iff₀ hpR (by positivity)]
  nlinarith [h]

lemma sampleCount_bounds {P : Finset ℕ} {x y R : ℝ} {T m J : ℕ} {S : Fin m ↪ PCols P}
    {ω : SampleDom P x T m J} {A : Multiset ℕ} (p : PCols P)
    (hJx : J = sampleJ x) (hJ : 0 < J) (hT : 0 < T) (hm : 0 < m) (hp : 0 < p.val)
    (hy : Real.exp y ≤ (p.val : ℝ))
    (hparlow : Real.exp (-y) < 3 / (8 * (T : ℝ)))
    (hparup : 5 / (8 * (T : ℝ)) + 5 / (8 * (m : ℝ)) + Real.exp (-y) ≤ 2 / R)
    (hwt : 2 / R ≤ (A.count p.val : ℝ) / (p.val : ℝ)) :
    0 ≤ sampleCount P x T m J S ω p ∧
      sampleCount P x T m J S ω p ≤ (A.count p.val : ℤ) ∧
      3 / (8 * (T : ℝ)) - Real.exp (-y) ≤
        (sampleCount P x T m J S ω p : ℝ) / (p.val : ℝ) := by
  subst J
  have hpR : (0 : ℝ) < p.val := by exact_mod_cast hp
  have habs := abs_sampleEta_le P x T m (sampleJ x) S ω p
  have habsR : |(sampleEta P x T m (sampleJ x) S ω p : ℝ)| ≤
      (sampleJ x : ℝ) * (sampleH0 x T p.val : ℝ) +
        (if p.val ∈ embRange P S then (sampleH1 m p.val : ℝ) else 0) := by
    exact_mod_cast habs
  have heta_le := (abs_le.mp habsR).2
  have heta_ge := (abs_le.mp habsR).1
  have hterm0 := sampleH0_term_le (x := x) (T := T) hJ hT hp
  have hterm1 := sampleH1_term_le (m := m) (p := p.val) hm hp
  have hsum_eta_upper : (sampleEta P x T m (sampleJ x) S ω p : ℝ) / (p.val : ℝ) ≤
      1 / (8 * (T : ℝ)) +
        (if p.val ∈ embRange P S then 1 / (8 * (m : ℝ)) else 0) := by
    have hdiv := div_le_div_of_nonneg_right heta_le hpR.le
    rw [add_div] at hdiv
    by_cases hmem : p.val ∈ embRange P S
    · simp only [hmem, ite_true] at hdiv ⊢
      linarith
    · simp only [hmem, ite_false, zero_div] at hdiv ⊢
      linarith
  have hsum_eta_lower : -((1 / (8 * (T : ℝ)) : ℝ) +
        (if p.val ∈ embRange P S then 1 / (8 * (m : ℝ)) else 0)) ≤
      (sampleEta P x T m (sampleJ x) S ω p : ℝ) / (p.val : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right heta_ge hpR.le
    rw [neg_div, add_div] at hdiv
    by_cases hmem : p.val ∈ embRange P S
    · simp only [hmem, ite_true] at hdiv ⊢
      have hposm : 0 ≤ 1 / (8 * (m : ℝ)) := by positivity
      linarith
    · simp only [hmem, ite_false, zero_div] at hdiv ⊢
      linarith
  have hb := sampleB_lt_div_add (T := T) (m := m) (S := embRange P S) hp
  have hbelow : (sampleB T m (embRange P S) p.val : ℝ) / (p.val : ℝ) >
      1 / (2 * (T : ℝ)) +
        (if p.val ∈ embRange P S then 1 / (2 * (m : ℝ)) else 0) - 1 / (p.val : ℝ) := by
    linarith
  have hle_inv : 1 / (p.val : ℝ) ≤ Real.exp (-y) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos y) hy
  have hqeq : sampleCount P x T m (sampleJ x) S ω p =
      (sampleB T m (embRange P S) p.val : ℤ) +
        sampleEta P x T m (sampleJ x) S ω p := rfl
  have hqreal : (sampleCount P x T m (sampleJ x) S ω p : ℝ) =
      (sampleB T m (embRange P S) p.val : ℝ) +
        (sampleEta P x T m (sampleJ x) S ω p : ℝ) := by
    exact_mod_cast hqeq
  have hle_upper : (sampleCount P x T m (sampleJ x) S ω p : ℝ) / (p.val : ℝ) ≤
      5 / (8 * (T : ℝ)) + 5 / (8 * (m : ℝ)) + Real.exp (-y) := by
    have hb_le := sampleB_div_le (T := T) (m := m) (S := embRange P S) hp
    rw [hqreal, add_div]
    by_cases hmem : p.val ∈ embRange P S
    · simp only [hmem, ite_true] at hb_le hsum_eta_upper ⊢
      have hnorm : 1 / (2 * (T : ℝ)) + 1 / (2 * (m : ℝ)) +
          (1 / (8 * (T : ℝ)) + 1 / (8 * (m : ℝ))) =
          5 / (8 * (T : ℝ)) + 5 / (8 * (m : ℝ)) := by
        field_simp [ne_of_gt hT, ne_of_gt hm]
        ring
      have hexp : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
      linarith [hb_le, hsum_eta_upper, hnorm, hexp]
    · simp only [hmem, ite_false] at hb_le hsum_eta_upper ⊢
      have hnorm : 1 / (2 * (T : ℝ)) + 1 / (8 * (T : ℝ)) = 5 / (8 * (T : ℝ)) := by
        field_simp [ne_of_gt hT]
        ring
      have hposm : 0 ≤ 5 / (8 * (m : ℝ)) := by positivity
      have hexp : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
      linarith [hb_le, hsum_eta_upper, hnorm, hexp, hposm]
  have hupper : (sampleCount P x T m (sampleJ x) S ω p : ℝ) / (p.val : ℝ) ≤
      (A.count p.val : ℝ) / (p.val : ℝ) :=
    hle_upper.trans (le_trans (le_of_eq rfl) (le_trans hparup hwt))
  have hcountR : (sampleCount P x T m (sampleJ x) S ω p : ℝ) ≤ (A.count p.val : ℝ) :=
    (div_le_div_iff_of_pos_right hpR).mp hupper
  have hcount : sampleCount P x T m (sampleJ x) S ω p ≤ (A.count p.val : ℤ) := by
    exact_mod_cast hcountR
  have hle_lower : 3 / (8 * (T : ℝ)) - Real.exp (-y) ≤
      (sampleCount P x T m (sampleJ x) S ω p : ℝ) / (p.val : ℝ) := by
    rw [hqreal, add_div]
    have hl := hsum_eta_lower
    by_cases hmem : p.val ∈ embRange P S
    · simp only [hmem, ite_true] at hl hbelow ⊢
      have hposm : 0 ≤ 3 / (8 * (m : ℝ)) := by positivity
      have hnorm : (1 / (2 * (T : ℝ)) + 1 / (2 * (m : ℝ)) - 1 / (p.val : ℝ)) +
          -(1 / (8 * (T : ℝ)) + 1 / (8 * (m : ℝ))) =
          3 / (8 * (T : ℝ)) + 3 / (8 * (m : ℝ)) - 1 / (p.val : ℝ) := by
        field_simp [ne_of_gt hT, ne_of_gt hm, ne_of_gt hpR]
        ring
      linarith [hbelow, hl, hnorm, hle_inv, hposm]
    · simp only [hmem, ite_false] at hl hbelow ⊢
      have hnorm : (1 / (2 * (T : ℝ)) + 0 - 1 / (p.val : ℝ)) +
          -(1 / (8 * (T : ℝ)) + 0) = 3 / (8 * (T : ℝ)) - 1 / (p.val : ℝ) := by
        field_simp [ne_of_gt hT, ne_of_gt hpR]
        ring
      linarith [hbelow, hl, hnorm, hle_inv]
  have hnonneg : 0 ≤ sampleCount P x T m (sampleJ x) S ω p := by
    have h1 : 0 < 3 / (8 * (T : ℝ)) - Real.exp (-y) := by linarith
    by_contra hneg
    have hnegR : (sampleCount P x T m (sampleJ x) S ω p : ℝ) < 0 := by
      exact_mod_cast lt_of_not_ge hneg
    have hdivneg := div_neg_of_neg_of_pos hnegR hpR
    linarith
  exact ⟨hnonneg, hcount, hle_lower⟩

end
end P312II
