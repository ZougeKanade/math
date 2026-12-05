module

public import P312.Basic

/-!
Inverting bounds for the total mass of a bad multiset.
The half-interval lemma handles bounded values of the real parameter.
-/

@[expose] public section

namespace P312

lemma exists_mass_half (s : Multiset ℕ) (hs : 1 / 2 < mass s) :
    ∃ t ≤ s, 1 / 2 < mass t ∧ mass t ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => norm_num [mass] at hs
  | cons n s ih =>
    by_cases h : 1 / 2 < mass s
    · obtain ⟨t, ht, h₁, h₂⟩ := ih h
      exact ⟨t, ht.trans (Multiset.le_cons_self s n), h₁, h₂⟩
    by_cases h' : mass (n ::ₘ s) ≤ 1
    · exact ⟨_, le_rfl, hs, h'⟩
    have he : mass (n ::ₘ s) = (n : ℝ)⁻¹ + mass s := by simp [mass]
    have hn : (n : ℝ)⁻¹ ≤ 1 := by
      by_cases hz : n = 0
      · simp [hz]
      apply inv_le_one_of_one_le₀
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    refine ⟨n ::ₘ (0 : Multiset ℕ), Multiset.cons_le_cons n (by simp), ?_, ?_⟩
    · have : 1 / 2 < (n : ℝ)⁻¹ := by linarith
      simpa [mass] using this
    · simpa [mass] using hn

private lemma good_smaller {s : Multiset ℕ} {x y : ℝ} (h : x ≤ y)
    (hg : Good y s) : Good x s := by
  obtain ⟨t, ht, h₁, h₂⟩ := hg
  exact ⟨t, ht, lt_of_le_of_lt
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) 1) h₁, h₂⟩

private lemma good_small {s : Multiset ℕ} (hs : 1 < mass s) {x : ℝ}
    (hx : x ≤ Real.log 2) : Good x s := by
  obtain ⟨t, ht, h₁, h₂⟩ := exists_mass_half s (by linarith)
  apply good_smaller hx
  refine ⟨t, ht, ?_, h₂⟩
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Shrink a uniform tail constant once to include all real K > 1. -/
private lemma extend_tail (f : ℝ → ℝ) (hf : ∀ K, 1 < K → 0 < f K)
    (hm : ∀ K T, 1 < K → K ≤ T → f K ≤ f T)
    (a T : ℝ) (ha : 0 < a) (hT : 1 < T)
    (ht : ∀ K, T ≤ K → ∀ s, K < mass s → Good (a * f K) s) :
    ∃ c : ℝ, 0 < c ∧ ∀ K, 1 < K → ∀ s, K < mass s → Good (c * f K) s := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hp := hf T hT
  refine ⟨min a (Real.log 2 / f T), lt_min ha (div_pos hl hp), ?_⟩
  intro K hK s hs
  rcases le_total T K with h | h
  · exact good_smaller (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf K hK).le)
      (ht K h s hs)
  apply good_small (hK.trans hs)
  calc
    _ ≤ Real.log 2 / f T * f K :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (hf K hK).le
    _ ≤ Real.log 2 / f T * f T :=
      mul_le_mul_of_nonneg_left (hm K T hK h) (div_pos hl hp).le
    _ = _ := div_mul_cancel₀ _ hp.ne'

theorem linear_iff : LinearGood ↔ LinearBound (fun _ _ => True) := by
  constructor
  · rintro ⟨c, hc, hg⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, 2 * c, ?_⟩
    intro x hx s hb _
    rw [inv_mul_eq_div]
    apply le_of_not_gt
    intro hs
    have hK : 1 < x / c := (lt_div_iff₀ hc).mpr (by linarith)
    have he : c * (x / c) = x := by field_simp
    exact hb (by simpa only [he] using hg _ hK s hs)
  · rintro ⟨C, hC, X, hb⟩
    apply extend_tail id (fun _ h => zero_lt_one.trans h) (fun _ _ _ h => h)
      C⁻¹ (max 2 (X * C)) (inv_pos.mpr hC)
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _))
    intro K hK s hs
    change Good (C⁻¹ * K) s
    rw [inv_mul_eq_div]
    by_contra h
    have hx : X ≤ K / C := (le_div_iff₀ hC).mpr ((le_max_right _ _).trans hK)
    have he : C * (K / C) = K := by field_simp
    exact (not_le.mpr hs) ((hb _ hx s h trivial).trans_eq he)

/-- At x = √K log K / D the lower bound x ≥ √K pays for the logarithm. -/
private lemma quadratic_scale {K D C X : ℝ}
    (hK : 1 < K) (hD : 0 < D) (hC : 0 < C) (hCD : 4 * C ≤ D ^ 2)
    (hX : X ^ 2 ≤ K) (hL : D ≤ Real.log K) :
    let x := D⁻¹ * (Real.sqrt K * Real.log K)
    X ≤ x ∧ C * (x / Real.log x) ^ 2 ≤ K := by
  intro x
  have hk := zero_lt_one.trans hK
  have hr := Real.sqrt_pos.mpr hk
  have hl := hD.trans_le hL
  have hx : Real.sqrt K ≤ x := by
    dsimp [x]
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hD).mpr (mul_le_mul_of_nonneg_left hL hr.le)
  refine ⟨(Real.le_sqrt_of_sq_le hX).trans hx, ?_⟩
  have hlog := Real.log_le_log hr hx
  rw [Real.log_sqrt hk.le] at hlog
  have hxlog : 0 < Real.log x := by linarith
  have hu : x / Real.log x ≤ 2 * Real.sqrt K / D := by
    apply (div_le_iff₀ hxlog).mpr
    calc
      x = 2 * Real.sqrt K / D * (Real.log K / 2) := by dsimp [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  calc
    _ ≤ C * (2 * Real.sqrt K / D) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (hr.le.trans hx) hxlog.le) hu 2) hC.le
    _ = 4 * C * K / D ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hk.le]
      ring
    _ ≤ K := (div_le_iff₀ (sq_pos_of_pos hD)).mpr (by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hCD hk.le)

theorem general_of_bound : QuadraticBound → GeneralGood := by
  rintro ⟨C, hC, X, hb⟩
  let D := C + 1
  have hD : 0 < D := by dsimp [D]; linarith
  have hCD : 4 * C ≤ D ^ 2 := by dsimp [D]; nlinarith [sq_nonneg (C - 1)]
  let T := max 2 (max (X ^ 2) (Real.exp D))
  have hT : 1 < T := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  have aux := extend_tail (fun K => Real.sqrt K * Real.log K)
    (fun K h => mul_pos (Real.sqrt_pos.mpr (zero_lt_one.trans h)) (Real.log_pos h))
    (fun K U h hu => mul_le_mul (Real.sqrt_le_sqrt hu)
      (Real.log_le_log (zero_lt_one.trans h) hu) (Real.log_pos h).le (Real.sqrt_nonneg U))
    D⁻¹ T (inv_pos.mpr hD) hT
  have ht : ∀ K, T ≤ K → ∀ s, K < mass s →
      Good (D⁻¹ * (Real.sqrt K * Real.log K)) s := by
    intro K hK s hs
    have hp : max (X ^ 2) (Real.exp D) ≤ K := (le_max_right _ _).trans hK
    have hX : X ^ 2 ≤ K := (le_max_left _ _).trans hp
    have hL := Real.log_le_log (Real.exp_pos D) ((le_max_right _ _).trans hp)
    rw [Real.log_exp] at hL
    obtain ⟨hx, hu⟩ := quadratic_scale (hT.trans_le hK) hD hC hCD hX hL
    by_contra h
    exact (not_le.mpr hs) ((hb _ hx s h).trans hu)
  obtain ⟨c, hc, hg⟩ := aux ht
  refine ⟨c, hc, ?_⟩
  intro K hK s hs
  simpa only [mul_assoc] using hg K hK s hs

end P312
