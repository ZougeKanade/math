module
public import P312II.SampleModel

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section

lemma star_exp_theta (t : ℝ) :
    star (Complex.exp (Complex.ofReal t * Complex.I)) =
      Complex.exp (Complex.ofReal (-t) * Complex.I) := by
  change starRingEnd ℂ (Complex.exp (Complex.ofReal t * Complex.I)) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [Complex.ofReal_neg]
  ring

lemma sum_exp_incDelta_eq_normSq (h : ℕ) (θ : ℝ) :
    (∑ z : Inc h, Complex.exp (Complex.ofReal (θ * (incDelta h z : ℝ)) * Complex.I)) =
      Complex.normSq (∑ j : Fin (h + 1),
        Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
  let E : Fin (h + 1) → ℂ := fun j =>
    Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hterm : ∀ a b : Fin (h + 1),
      Complex.exp (Complex.ofReal (θ * (incDelta h (a, b) : ℝ)) * Complex.I) =
        E a * star (E b) := by
    intro a b
    rw [incDelta_cast]
    change _ = Complex.exp ((((a : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
      star (Complex.exp ((((b : ℝ) * θ : ℝ) : ℂ) * Complex.I))
    rw [star_exp_theta, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (∑ z : Inc h, Complex.exp (Complex.ofReal (θ * (incDelta h z : ℝ)) * Complex.I))
        = ∑ a : Fin (h + 1), ∑ b : Fin (h + 1), E a * star (E b) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          exact hterm a b
    _ = (∑ a : Fin (h + 1), E a) * (∑ b : Fin (h + 1), star (E b)) := by
          rw [Finset.sum_mul_sum]
    _ = (∑ a : Fin (h + 1), E a) * star (∑ b : Fin (h + 1), E b) := by
          rw [star_sum]
    _ = (Complex.normSq (∑ a : Fin (h + 1), E a) : ℂ) := by
          rw [mul_comm]
          change starRingEnd ℂ (∑ b : Fin (h + 1), E b) * (∑ a : Fin (h + 1), E a) = _
          rw [Complex.normSq_eq_conj_mul_self]

lemma sum_exp_incDelta_eq (h : ℕ) (θ : ℝ) :
    (∑ z : Inc h, Complex.exp (Complex.ofReal (θ * (incDelta h z : ℝ)) * Complex.I)) =
      ((h + 1 : ℕ) : ℝ) ^ 2 * Complex.normSq (osc h (θ / (2 * Real.pi))) := by
  rw [sum_exp_incDelta_eq_normSq, normSq_sum_exp_fin, norm_sq_osc_eq_average]
  have hx : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
  simp_rw [hx]
  have hN : ((h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma sum_PCols (P : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p : PCols P, f p.val) = ∑ p ∈ P, f p := by
  classical
  rw [← Finset.sum_attach (s := P) (f := f), Finset.attach_eq_univ]

lemma sampleX_decomp (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (ω : SampleDom P x T m J) :
    sampleX P x T m J S ω = 1 + sampleDelta P T m (embRange P S) +
      ∑ p : PCols P, (sampleEta P x T m J S ω p : ℝ) / (p.val : ℝ) := by
  unfold sampleX sampleCount sampleDelta
  have hB : (∑ p : PCols P, (sampleB T m (embRange P S) p.val : ℝ) / (p.val : ℝ)) =
      ∑ p ∈ P, (sampleB T m (embRange P S) p : ℝ) / (p : ℝ) := by
    exact sum_PCols P (fun n : ℕ => (sampleB T m (embRange P S) n : ℝ) / (n : ℝ))
  simp only [Int.cast_add, Int.cast_natCast, add_div]
  rw [Finset.sum_add_distrib, hB]
  ring

lemma sum_exp_sum_incDelta (h J : ℕ) (θ : ℝ) :
    (∑ w : Fin J → Inc h,
      Complex.exp (Complex.ofReal (θ * (∑ j : Fin J, (incDelta h (w j) : ℝ))) * Complex.I)) =
      ((((h + 1 : ℕ) : ℝ) ^ 2 * Complex.normSq (osc h (θ / (2 * Real.pi)))) ^ J) := by
  let f : Fin J → Inc h → ℂ := fun j z =>
    Complex.exp (Complex.ofReal (θ * (incDelta h z : ℝ)) * Complex.I)
  have hsplit : (∑ w : Fin J → Inc h,
      Complex.exp (Complex.ofReal (θ * (∑ j : Fin J, (incDelta h (w j) : ℝ))) * Complex.I)) =
      ∑ w : Fin J → Inc h, ∏ j : Fin J, f j (w j) := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Complex.ofReal_mul]
  calc
    (∑ w : Fin J → Inc h,
      Complex.exp (Complex.ofReal (θ * (∑ j : Fin J, (incDelta h (w j) : ℝ))) * Complex.I))
        = ∑ w : Fin J → Inc h, ∏ j : Fin J, f j (w j) := hsplit
    _ = ∏ j : Fin J, ∑ z : Inc h, f j z := by
          rw [Fintype.prod_sum]
    _ = ∏ _j : Fin J,
      (((((h + 1 : ℕ) : ℝ) ^ 2 *
        Complex.normSq (osc h (θ / (2 * Real.pi)))) : ℝ) : ℂ) := by
          apply Finset.prod_congr rfl
          intro j hj
          dsimp only [f]
          rw [Complex.ofReal_mul]
          simpa only [Complex.ofReal_pow] using sum_exp_incDelta_eq h θ
    _ = ((((h + 1 : ℕ) : ℝ) ^ 2 * Complex.normSq (osc h (θ / (2 * Real.pi)))) ^ J) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          push_cast
          rfl

lemma sum_exp_eta0_eq (P : Finset ℕ) (x : ℝ) (T J : ℕ) (t : ℝ)
    (_hp0 : ∀ p ∈ P, 0 < p) :
    (∑ ω : Π p : PCols P, Fin J → Inc (sampleH0 x T p.val),
      Complex.exp (Complex.ofReal
        (t * (∑ p : PCols P, (sampleEta0 P x T J ω p : ℝ) / (p.val : ℝ))) * Complex.I)) =
      ∏ p : PCols P,
        ((((sampleH0 x T p.val + 1 : ℕ) : ℝ) ^ 2 *
          Complex.normSq (osc (sampleH0 x T p.val) (t / (2 * Real.pi * (p.val : ℝ))))) ^ J) := by
  have harg : ∀ ω : Π p : PCols P, Fin J → Inc (sampleH0 x T p.val),
      Complex.ofReal (t * (∑ p : PCols P,
          (sampleEta0 P x T J ω p : ℝ) / (p.val : ℝ))) * Complex.I =
        ∑ p : PCols P, Complex.ofReal ((t / (p.val : ℝ)) *
          (sampleEta0 P x T J ω p : ℝ)) * Complex.I := by
    intro ω
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    congr 2
    push_cast
    field_simp [_hp0 p p.2]
  have hterm : ∀ ω : Π p : PCols P, Fin J → Inc (sampleH0 x T p.val),
      Complex.exp (Complex.ofReal
        (t * (∑ p : PCols P, (sampleEta0 P x T J ω p : ℝ) / (p.val : ℝ))) * Complex.I) =
        ∏ p : PCols P, Complex.exp (Complex.ofReal
          ((t / (p.val : ℝ)) * (sampleEta0 P x T J ω p : ℝ)) * Complex.I) := by
    intro ω
    rw [harg ω, ← Complex.exp_sum]
  calc
    (∑ ω : Π p : PCols P, Fin J → Inc (sampleH0 x T p.val),
      Complex.exp (Complex.ofReal
        (t * (∑ p : PCols P, (sampleEta0 P x T J ω p : ℝ) / (p.val : ℝ))) * Complex.I))
        = ∑ ω : Π p : PCols P, Fin J → Inc (sampleH0 x T p.val),
            ∏ p : PCols P, Complex.exp (Complex.ofReal
              ((t / (p.val : ℝ)) * (sampleEta0 P x T J ω p : ℝ)) * Complex.I) := by
          apply Finset.sum_congr rfl; intro ω hω; exact hterm ω
    _ = ∏ p : PCols P, ∑ ωp : Fin J → Inc (sampleH0 x T p.val),
          Complex.exp (Complex.ofReal
            ((t / (p.val : ℝ)) * (∑ j : Fin J,
              (incDelta (sampleH0 x T p.val) (ωp j) : ℝ))) * Complex.I) := by
          rw [Fintype.prod_sum]
          apply Finset.sum_congr rfl
          intro ω hω
          apply Finset.prod_congr rfl
          intro p hp
          simp only [sampleEta0]
          push_cast
          rfl
    _ = (∏ p : PCols P,
        ((((sampleH0 x T p.val + 1 : ℕ) : ℝ) ^ 2 *
          Complex.normSq (osc (sampleH0 x T p.val)
            (t / (2 * Real.pi * (p.val : ℝ))))) ^ J)) := by
          rw [Complex.ofReal_prod]
          apply Finset.prod_congr rfl
          intro p hp
          rw [sum_exp_sum_incDelta (h := sampleH0 x T p.val) (J := J) (θ := t / (p.val : ℝ))]
          have ht : (t / (p.val : ℝ)) / (2 * Real.pi) =
              t / (2 * Real.pi * (p.val : ℝ)) := by
            field_simp
          rw [ht]
          push_cast
          rfl

lemma sum_exp_eta1_eq (P : Finset ℕ) (_x : ℝ) (_T m _J : ℕ) (S : Fin m ↪ PCols P)
    (t : ℝ) (_hp0 : ∀ p ∈ P, 0 < p) :
    (∑ ω1 : Π p : PCols P, Inc (sampleH1 m p.val),
      Complex.exp (Complex.ofReal (t * (∑ p : PCols P,
        if p.val ∈ embRange P S then (sampleEta1 P m ω1 p : ℝ) / (p.val : ℝ) else 0))
        * Complex.I)) =
      (Fintype.card (Π p : PCols P, Inc (sampleH1 m p.val)) : ℂ) *
        ∏ i : Fin m, sampleExtra m t (S i).val := by
  let C : PCols P → ℝ := fun p => ((sampleH1 m p.val + 1 : ℕ) : ℝ) ^ 2
  have harg : ∀ ω1 : Π p : PCols P, Inc (sampleH1 m p.val),
      Complex.ofReal (t * (∑ p : PCols P,
        if p.val ∈ embRange P S then (sampleEta1 P m ω1 p : ℝ) / (p.val : ℝ) else 0))
        * Complex.I =
      ∑ p : PCols P, Complex.ofReal ((t / (p.val : ℝ)) *
        (if p.val ∈ embRange P S then (sampleEta1 P m ω1 p : ℝ) else 0)) * Complex.I := by
    intro ω1
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hs : p.val ∈ embRange P S
    · simp only [hs, ite_true]
      congr 2
      push_cast
      field_simp [_hp0 p p.2]
    · simp [hs]
  have hterm : ∀ ω1 : Π p : PCols P, Inc (sampleH1 m p.val),
      Complex.exp (Complex.ofReal (t * (∑ p : PCols P,
        if p.val ∈ embRange P S then (sampleEta1 P m ω1 p : ℝ) / (p.val : ℝ) else 0))
        * Complex.I) =
      ∏ p : PCols P, Complex.exp (Complex.ofReal ((t / (p.val : ℝ)) *
        (if p.val ∈ embRange P S then (sampleEta1 P m ω1 p : ℝ) else 0))
        * Complex.I) := by
    intro ω1
    rw [harg ω1, ← Complex.exp_sum]
  have hinner : ∀ p : PCols P,
      (∑ z : Inc (sampleH1 m p.val),
        Complex.exp (Complex.ofReal ((t / (p.val : ℝ)) *
          (if p.val ∈ embRange P S then (incDelta (sampleH1 m p.val) z : ℝ) else 0))
          * Complex.I)) =
      C p * (if p.val ∈ embRange P S then sampleExtra m t p.val else 1) := by
    intro p
    by_cases hs : p.val ∈ embRange P S
    · simp only [hs, ite_true]
      rw [sum_exp_incDelta_eq]
      have ht : (t / (p.val : ℝ)) / (2 * Real.pi) =
          t / (2 * Real.pi * (p.val : ℝ)) := by field_simp
      rw [ht]
      simp [C, sampleExtra]
    · simp [hs, C, Fintype.card_prod, pow_two]
  calc
    (∑ ω1 : Π p : PCols P, Inc (sampleH1 m p.val),
      Complex.exp (Complex.ofReal (t * (∑ p : PCols P,
        if p.val ∈ embRange P S then (sampleEta1 P m ω1 p : ℝ) / (p.val : ℝ) else 0))
        * Complex.I)) =
      ∑ ω1 : Π p : PCols P, Inc (sampleH1 m p.val),
        ∏ p : PCols P, Complex.exp (Complex.ofReal ((t / (p.val : ℝ)) *
          (if p.val ∈ embRange P S then (sampleEta1 P m ω1 p : ℝ) else 0))
          * Complex.I) := by
        apply Finset.sum_congr rfl; intro ω1 hω1; exact hterm ω1
    _ = ∏ p : PCols P, ∑ z : Inc (sampleH1 m p.val),
          Complex.exp (Complex.ofReal ((t / (p.val : ℝ)) *
            (if p.val ∈ embRange P S then (incDelta (sampleH1 m p.val) z : ℝ) else 0))
            * Complex.I) := by
          rw [Fintype.prod_sum]
          apply Finset.sum_congr rfl
          intro ω hω
          apply Finset.prod_congr rfl
          intro p hp
          simp only [sampleEta1]
    _ = ∏ p : PCols P,
          ((C p : ℂ) *
            ((if p.val ∈ embRange P S then sampleExtra m t p.val else 1) : ℂ)) := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [hinner p]
          by_cases hs : p.val ∈ embRange P S <;> simp [hs]
    _ = (∏ p : PCols P, (C p : ℂ)) *
          (∏ p : PCols P,
            ((if p.val ∈ embRange P S then sampleExtra m t p.val else 1) : ℂ)) := by
          rw [Finset.prod_mul_distrib]
    _ = (Fintype.card (Π p : PCols P, Inc (sampleH1 m p.val)) : ℂ) *
          ((∏ i : Fin m, sampleExtra m t (S i).val : ℝ) : ℂ) := by
          congr 1
          · rw [Fintype.card_pi]
            push_cast
            apply Finset.prod_congr rfl
            intro p hp
            simp [C, Fintype.card_prod]
            ring
          · push_cast
            rw [← Finset.prod_filter]
            have hset : (Finset.univ.filter (fun p : PCols P =>
                p.val ∈ embRange P S)) = Finset.univ.image S := by
              ext p
              simp [embRange, eq_comm]
            rw [hset, Finset.prod_image]
            intro i _ j _ h
            exact S.injective h

lemma sum_exp_eta0_eq_card (P : Finset ℕ) (x : ℝ) (T J : ℕ) (t : ℝ)
    (hp0 : ∀ p ∈ P, 0 < p) :
    (∑ ω : Π p : PCols P, Fin J → Inc (sampleH0 x T p.val),
      Complex.exp (Complex.ofReal
        (t * (∑ p : PCols P, (sampleEta0 P x T J ω p : ℝ) / (p.val : ℝ))) * Complex.I)) =
      (Fintype.card (Π p : PCols P, Fin J → Inc (sampleH0 x T p.val)) : ℂ) *
        (sampleBase P x T J t : ℂ) := by
  rw [sum_exp_eta0_eq P x T J t hp0]
  have hcastbase : (Fintype.card (Π p : PCols P, Fin J → Inc (sampleH0 x T p.val)) : ℂ) *
      (sampleBase P x T J t : ℂ) =
      (((Fintype.card (Π p : PCols P, Fin J → Inc (sampleH0 x T p.val)) : ℝ) *
        sampleBase P x T J t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcastbase]
  rw [Complex.ofReal_injective.eq_iff]
  calc
    (∏ p : PCols P,
        ((((sampleH0 x T p.val + 1 : ℕ) : ℝ) ^ 2 *
          Complex.normSq (osc (sampleH0 x T p.val) (t / (2 * Real.pi * (p.val : ℝ))))) ^ J))
      = (∏ p : PCols P, ((((sampleH0 x T p.val + 1 : ℕ) : ℝ) ^ 2) ^ J)) *
          (∏ p : PCols P,
            Complex.normSq (osc (sampleH0 x T p.val)
              (t / (2 * Real.pi * (p.val : ℝ)))) ^ J) := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro p hp
          rw [mul_pow]
    _ = (Fintype.card (Π p : PCols P, Fin J → Inc (sampleH0 x T p.val)) : ℝ) *
          sampleBase P x T J t := by
          congr 1
          · rw [Fintype.card_pi]
            push_cast
            apply Finset.prod_congr rfl
            intro p hp
            have hc : Fintype.card (Fin J → Inc (sampleH0 x T p.val)) =
                (((sampleH0 x T p.val + 1 : ℕ) ^ 2) ^ J) := by
              simp [Fintype.card_pi, Fintype.card_prod]
              ring
            rw [hc]
            push_cast
            rw [pow_two]

lemma sum_exp_sampleX_eq (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (t : ℝ) (hp0 : ∀ p ∈ P, 0 < p) :
    (∑ ω : SampleDom P x T m J,
      Complex.exp (Complex.ofReal (t * (sampleX P x T m J S ω - 1)) * Complex.I)) =
      (Fintype.card (SampleDom P x T m J) : ℂ) *
        (Complex.exp (Complex.ofReal
          (t * sampleDelta P T m (embRange P S)) * Complex.I) *
          (sampleFS P x T m J S t : ℂ)) := by
  let A0 := Π p : PCols P, Fin J → Inc (sampleH0 x T p.val)
  let A1 := Π p : PCols P, Inc (sampleH1 m p.val)
  let D : ℂ := Complex.exp (Complex.ofReal
    (t * sampleDelta P T m (embRange P S)) * Complex.I)
  let E0 : A0 → ℂ := fun ω0 => Complex.exp (Complex.ofReal
    (t * (∑ p : PCols P, (sampleEta0 P x T J ω0 p : ℝ) / (p.val : ℝ))) * Complex.I)
  let E1 : A1 → ℂ := fun ω1 => Complex.exp (Complex.ofReal
    (t * (∑ p : PCols P,
      if p.val ∈ embRange P S then (sampleEta1 P m ω1 p : ℝ) / (p.val : ℝ) else 0))
      * Complex.I)
  have hfactor : ∀ ω : SampleDom P x T m J,
      Complex.exp (Complex.ofReal (t * (sampleX P x T m J S ω - 1)) * Complex.I) =
        D * E0 ω.1 * E1 ω.2 := by
    intro ω
    have hsum : (∑ p : PCols P, (sampleEta P x T m J S ω p : ℝ) / (p.val : ℝ)) =
        (∑ p : PCols P, (sampleEta0 P x T J ω.1 p : ℝ) / (p.val : ℝ)) +
          (∑ p : PCols P, if p.val ∈ embRange P S then
            (sampleEta1 P m ω.2 p : ℝ) / (p.val : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rw [sampleEta]
      simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, add_div]
      split_ifs <;> simp
    have hreal : t * (sampleX P x T m J S ω - 1) =
        t * sampleDelta P T m (embRange P S) +
        t * (∑ p : PCols P, (sampleEta0 P x T J ω.1 p : ℝ) / (p.val : ℝ)) +
        t * (∑ p : PCols P, if p.val ∈ embRange P S then
          (sampleEta1 P m ω.2 p : ℝ) / (p.val : ℝ) else 0) := by
      rw [sampleX_decomp P x T m J S ω, hsum]
      ring
    have hcast : Complex.ofReal (t * (sampleX P x T m J S ω - 1)) * Complex.I =
        Complex.ofReal (t * sampleDelta P T m (embRange P S)) * Complex.I +
          (Complex.ofReal (t * (∑ p : PCols P,
            (sampleEta0 P x T J ω.1 p : ℝ) / (p.val : ℝ))) * Complex.I +
            Complex.ofReal (t * (∑ p : PCols P, if p.val ∈ embRange P S then
              (sampleEta1 P m ω.2 p : ℝ) / (p.val : ℝ) else 0)) * Complex.I) := by
      rw [hreal]
      push_cast
      ring
    change Complex.exp _ = D * E0 ω.1 * E1 ω.2
    rw [hcast, Complex.exp_add, Complex.exp_add]
    dsimp only [D, E0, E1]
    rw [mul_assoc]
  calc
    (∑ ω : SampleDom P x T m J,
      Complex.exp (Complex.ofReal (t * (sampleX P x T m J S ω - 1)) * Complex.I))
        = ∑ ω0 : A0, ∑ ω1 : A1, D * E0 ω0 * E1 ω1 := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro ω0 hω0
          apply Finset.sum_congr rfl; intro ω1 hω1
          exact hfactor (ω0, ω1)
    _ = D * (∑ ω0 : A0, E0 ω0) * (∑ ω1 : A1, E1 ω1) := by
          calc
            (∑ ω0 : A0, ∑ ω1 : A1, D * E0 ω0 * E1 ω1)
                = ∑ ω0 : A0, (D * E0 ω0) * (∑ ω1 : A1, E1 ω1) := by
                  apply Finset.sum_congr rfl; intro ω0 hω0
                  rw [Finset.mul_sum]
            _ = (∑ ω0 : A0, D * E0 ω0) * (∑ ω1 : A1, E1 ω1) := by
                  rw [Finset.sum_mul]
            _ = D * (∑ ω0 : A0, E0 ω0) * (∑ ω1 : A1, E1 ω1) := by
                  rw [← Finset.mul_sum]
    _ = (Fintype.card (SampleDom P x T m J) : ℂ) *
          (Complex.exp (Complex.ofReal
            (t * sampleDelta P T m (embRange P S)) * Complex.I) *
            (sampleFS P x T m J S t : ℂ)) := by
          rw [sum_exp_eta0_eq_card P x T J t hp0,
            sum_exp_eta1_eq P x T m J S t hp0]
          dsimp only [D]
          change (Complex.exp _ * ((Fintype.card A0 : ℂ) * (sampleBase P x T J t : ℂ)) *
              ((Fintype.card A1 : ℂ) * ∏ i : Fin m, sampleExtra m t (S i).val)) = _
          rw [sampleFS]
          rw [Fintype.card_prod]
          push_cast
          ring

end
end P312II
