module

public import P312II.Parity
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Evaluation and modular-indicator properties of the truncated parity polynomial. -/

@[expose] public section

open scoped BigOperators Classical
set_option linter.style.haveILetI false

namespace P312II
noncomputable section

def oddCoeffInt (j : ℕ) : ℤ :=
  if j = 0 then 0 else (-1 : ℤ) ^ (j - 1) * 2 ^ (j - 1)

def parityCoeffInt (b j : ℕ) : ℤ :=
  if b = 1 then oddCoeffInt j else (if j = 0 then 1 else 0) - oddCoeffInt j

lemma cast_parityCoeffInt (b j : ℕ) : ((parityCoeffInt b j : ℤ) : ℚ) = parityCoeff b j := by
  unfold parityCoeffInt parityCoeff oddCoeffInt oddCoeff
  split_ifs <;> push_cast <;> ring

lemma pow_dvd_parityCoeffInt {b j : ℕ} (hj : 1 ≤ j) :
    (2 : ℤ) ^ (j - 1) ∣ parityCoeffInt b j := by
  unfold parityCoeffInt oddCoeffInt
  by_cases hb : b = 1
  · simp only [hb, ↓reduceIte, show j ≠ 0 by omega]
    exact ⟨(-1 : ℤ) ^ (j - 1), by ring⟩
  · simp only [hb, ite_false, show j ≠ 0 by omega, zero_sub]
    exact ⟨-((-1 : ℤ) ^ (j - 1)), by ring⟩

lemma sum_choose_parityCoeff_of_lt_two (n b : ℕ) (hb : b < 2) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * parityCoeff b j) =
      if b = 1 then ((n % 2 : ℕ) : ℚ) else 1 - ((n % 2 : ℕ) : ℚ) := by
  interval_cases b <;> simp [sum_choose_parityCoeff_one, sum_choose_parityCoeff_zero]

lemma bit_factor (n b : ℕ) (hb : b < 2) :
    (if b = 1 then ((n % 2 : ℕ) : ℚ) else 1 - ((n % 2 : ℕ) : ℚ)) =
      if b = n % 2 then 1 else 0 := by
  interval_cases b
  · have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h with h | h <;> simp [h]
  · have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h with h | h <;> simp [h]

def parityTerm {u : ℕ} (n b : Fin u → ℕ) (j : Fin u → ℕ) : ℚ :=
  ∏ i : Fin u, (Nat.choose (n i) (j i) : ℚ) * parityCoeff (b i) (j i)

def parityTermInt {u : ℕ} (n b : Fin u → ℕ) (j : Fin u → ℕ) : ℤ :=
  ∏ i : Fin u, (Nat.choose (n i) (j i) : ℤ) * parityCoeffInt (b i) (j i)

lemma cast_parityTermInt {u : ℕ} (n b : Fin u → ℕ) (j : Fin u → ℕ) :
    ((parityTermInt n b j : ℤ) : ℚ) = parityTerm n b j := by
  unfold parityTermInt parityTerm
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  rw [cast_parityCoeffInt]

lemma evalAt_parityG_term (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    {u : ℕ} (c : Fin u → T.Q → ZMod 2) (s : Fin u → ZMod 2) (M : ℕ)
    {p : ℕ} (hp : p ∈ T.P) (j : Fin u → Fin (2 * (M + u))) :
    evalAt T p (MvPolynomial.C (∏ i : Fin u, parityCoeff (s i).val (j i).val) *
        ∏ i : Fin u, chooseForm (hashLinForm T c x i) (j i).val) =
      parityTerm (fun i => (hashVal T c x i p).toNat) (fun i => (s i).val)
        (fun i => (j i).val) := by
  classical
  have hval : ∀ i, (((hashVal T c x i p).toNat : ℕ) : ℚ) = (hashVal T c x i p : ℚ) := by
    intro i
    have hnn := hashVal_nonneg T hAdm c i hp
    have hz : ((hashVal T c x i p).toNat : ℤ) = hashVal T c x i p := by omega
    exact_mod_cast hz
  have hchoose : ∀ i : Fin u,
      evalAt T p (chooseForm (hashLinForm T c x i) (j i).val) =
        (Nat.choose (hashVal T c x i p).toNat (j i).val : ℚ) := by
    intro i
    apply evalAt_chooseForm_eq T p _ _ _ _
    rw [evalAt_hashLinForm]
    exact (hval i).symm
  have hchooseEval : ∀ i : Fin u,
      MvPolynomial.eval (fun q : T.Q => (T.v p q.val : ℚ))
          (chooseForm (hashLinForm T c x i) (j i).val) =
        (Nat.choose (hashVal T c x i p).toNat (j i).val : ℚ) := by
    intro i
    simpa [evalAt] using hchoose i
  unfold evalAt
  simp only [map_mul, map_prod, MvPolynomial.eval_C]
  simp only [hchooseEval]
  unfold parityTerm
  rw [Finset.prod_mul_distrib]
  exact mul_comm _ _

lemma pow_dvd_prod_parityCoeffInt {u M : ℕ} (b j : Fin u → ℕ)
    (hsum : 2 * (M + u) ≤ ∑ i : Fin u, j i) :
    (2 : ℤ) ^ M ∣ ∏ i : Fin u, parityCoeffInt (b i) (j i) := by
  classical
  have hdvd : ∀ i : Fin u,
      (if j i = 0 then (1 : ℤ) else (2 : ℤ) ^ (j i - 1)) ∣
        parityCoeffInt (b i) (j i) := by
    intro i
    by_cases hji : j i = 0
    · simp [hji, parityCoeffInt, oddCoeffInt]
    · have hj : 1 ≤ j i := by omega
      simpa [hji] using pow_dvd_parityCoeffInt (b := b i) hj
  have hprod : (∏ i : Fin u, (if j i = 0 then (1 : ℤ) else (2 : ℤ) ^ (j i - 1))) ∣
      ∏ i : Fin u, parityCoeffInt (b i) (j i) := by
    exact Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
      (f := fun i => if j i = 0 then (1 : ℤ) else (2 : ℤ) ^ (j i - 1))
      (g := fun i => parityCoeffInt (b i) (j i)) (by intro i _; exact hdvd i)
  have hprodEq : (∏ i : Fin u, (if j i = 0 then (1 : ℤ) else (2 : ℤ) ^ (j i - 1))) =
      (2 : ℤ) ^ ∑ i : Fin u, (if j i = 0 then 0 else j i - 1) := by
    calc
      (∏ i : Fin u, (if j i = 0 then (1 : ℤ) else (2 : ℤ) ^ (j i - 1)))
          = ∏ i : Fin u, (2 : ℤ) ^ (if j i = 0 then 0 else j i - 1) := by
            apply Finset.prod_congr rfl
            intro i _
            split_ifs with hji
            · simp
            · rfl
      _ = (2 : ℤ) ^ ∑ i : Fin u, (if j i = 0 then 0 else j i - 1) := by
            rw [Finset.prod_pow_eq_pow_sum]
  have hexp : M ≤ ∑ i : Fin u, (if j i = 0 then 0 else j i - 1) := by
    have hle : ∑ i : Fin u, j i ≤
        (∑ i : Fin u, (if j i = 0 then 0 else j i - 1)) + u := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin u)))
        (f := fun i : Fin u => j i)
        (g := fun i : Fin u => (if j i = 0 then 0 else j i - 1) + 1) ?_
      · simpa [Finset.sum_add_distrib] using h
      · intro i _
        by_cases hji : j i = 0
        · simp [hji]
        · simp [hji]
          omega
    omega
  have hprodPow : (2 : ℤ) ^ ∑ i : Fin u, (if j i = 0 then 0 else j i - 1) ∣
      ∏ i : Fin u, parityCoeffInt (b i) (j i) := by
    rw [← hprodEq]
    exact hprod
  exact dvd_trans (pow_dvd_pow (2 : ℤ) hexp) hprodPow

lemma pow_dvd_parityTermInt {u M : ℕ} (n b j : Fin u → ℕ)
    (hsum : 2 * (M + u) ≤ ∑ i : Fin u, j i) :
    (2 : ℤ) ^ M ∣ parityTermInt n b j := by
  unfold parityTermInt
  rw [Finset.prod_mul_distrib]
  exact dvd_mul_of_dvd_right (pow_dvd_prod_parityCoeffInt b j hsum) _

lemma evalAt_parityG_eq_sum (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    {u : ℕ} (c : Fin u → T.Q → ZMod 2) (s : Fin u → ZMod 2) (M : ℕ)
    {p : ℕ} (hp : p ∈ T.P) :
    evalAt T p (parityG T c x s M) =
      ∑ j ∈ truncIndex u (2 * (M + u)),
        parityTerm (fun i => (hashVal T c x i p).toNat) (fun i => (s i).val)
          (fun i => (j i).val) := by
  classical
  rw [parityG, evalAt, map_sum]
  exact Finset.sum_congr rfl (fun j _ => evalAt_parityG_term T hAdm c s M hp j)

lemma sum_choose_parityCoeff_bit (n b : ℕ) (hb : b < 2) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * parityCoeff b j) =
      if b = n % 2 then 1 else 0 := by
  rw [sum_choose_parityCoeff_of_lt_two n b hb]
  exact bit_factor n b hb

lemma sum_fin_box_bit (n b B : ℕ) (hb : b < 2) (hB : n < B) :
    (∑ a : Fin B, (Nat.choose n a.val : ℚ) * parityCoeff b a.val) =
      if b = n % 2 then 1 else 0 := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun a => (Nat.choose n a : ℚ) * parityCoeff b a)]
  have hsub : Finset.range (n + 1) ⊆ Finset.range B := Finset.range_subset_range.mpr (by omega)
  have hzero : ∀ a ∈ Finset.range B, a ∉ Finset.range (n + 1) →
      (Nat.choose n a : ℚ) * parityCoeff b a = 0 := by
    intro a ha hna
    have han : n < a := by
      simp only [Finset.mem_range] at ha hna
      omega
    simp [Nat.choose_eq_zero_of_lt han]
  have hsum : (∑ a ∈ Finset.range B, (Nat.choose n a : ℚ) * parityCoeff b a) =
      ∑ a ∈ Finset.range (n + 1), (Nat.choose n a : ℚ) * parityCoeff b a :=
    (Finset.sum_subset hsub hzero).symm
  rw [hsum, sum_choose_parityCoeff_bit n b hb]

lemma sum_box_parityTerm_eq_indicator {u : ℕ} (n b : Fin u → ℕ)
    (hb : ∀ i, b i < 2) (B : ℕ) (hB : ∀ i, n i < B) :
    (∑ j : Fin u → Fin B, parityTerm n b (fun i => (j i).val)) =
      if ∀ i, b i = n i % 2 then 1 else 0 := by
  classical
  let f : Fin u → Fin B → ℚ := fun i a =>
    (Nat.choose (n i) a.val : ℚ) * parityCoeff (b i) a.val
  have hprod : (∑ j : Fin u → Fin B, parityTerm n b (fun i => (j i).val)) =
      ∏ i : Fin u, ∑ a : Fin B, f i a := by
    have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin B)))
      (g := fun i a => f i a)
    simpa [parityTerm, f] using h
  have hfac : ∀ i : Fin u, ∑ a : Fin B, f i a = if b i = n i % 2 then 1 else 0 := by
    intro i
    exact sum_fin_box_bit (n i) (b i) B (hb i) (hB i)
  rw [hprod]
  simp only [hfac]
  by_cases h : ∀ i, b i = n i % 2
  · simp [h]
  · let hex : ∃ i, b i ≠ n i % 2 := by
      by_contra hc
      apply h
      intro i
      by_contra hi
      exact hc ⟨i, hi⟩
    obtain ⟨i0, hi0⟩ := hex
    have hz : (∏ i : Fin u, (if b i = n i % 2 then (1 : ℚ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
    simp [h, hz]

lemma hashSig_eq_iff_toNat_mod (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    {u : ℕ} (c : Fin u → T.Q → ZMod 2) (s : Fin u → ZMod 2) {p : ℕ} (hp : p ∈ T.P) :
    hashSig T c x p = s ↔ ∀ i, (hashVal T c x i p).toNat % 2 = (s i).val := by
  constructor
  · intro h i
    have hto : ((hashVal T c x i p).toNat : ℤ) = hashVal T c x i p :=
      Int.toNat_of_nonneg (hashVal_nonneg T hAdm c i hp)
    have hcast : hashSig T c x p i = ((hashVal T c x i p).toNat : ZMod 2) := by
      unfold hashSig
      rw [← hto]
      exact Int.cast_natCast _
    have hval := congrArg ZMod.val (congrFun h i)
    rw [hcast, ZMod.val_natCast] at hval
    exact hval
  · intro hbits
    funext i
    apply ZMod.val_injective 2
    have hto : ((hashVal T c x i p).toNat : ℤ) = hashVal T c x i p :=
      Int.toNat_of_nonneg (hashVal_nonneg T hAdm c i hp)
    have hcast : hashSig T c x p i = ((hashVal T c x i p).toNat : ZMod 2) := by
      unfold hashSig
      rw [← hto]
      exact Int.cast_natCast _
    rw [hcast, ZMod.val_natCast]
    exact hbits i

lemma evalAt_parityG_mod (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    {u : ℕ} (c : Fin u → T.Q → ZMod 2) (s : Fin u → ZMod 2) (M : ℕ) {p : ℕ} (hp : p ∈ T.P) :
    ∃ z : ℤ, evalAt T p (parityG T c x s M) =
      (if hashSig T c x p = s then (1 : ℚ) else 0) + (2 : ℚ) ^ M * (z : ℚ) := by
  classical
  let n : Fin u → ℕ := fun i => (hashVal T c x i p).toNat
  let b : Fin u → ℕ := fun i => (s i).val
  let L0 : ℕ := 2 * (M + u)
  let B : ℕ := L0 + (∑ i, n i) + 1
  have hLB : L0 ≤ B := by
    simp only [B]
    omega
  have hBmax : ∀ i, n i < B := by
    intro i
    have hle : n i ≤ ∑ j, n j :=
      Finset.single_le_sum (f := n) (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
    simp only [B]
    omega
  have hb : ∀ i, b i < 2 := fun i => ZMod.val_lt (s i)
  let embed : (Fin u → Fin L0) → (Fin u → Fin B) := fun j i => Fin.castLE hLB (j i)
  have hemb_inj : Function.Injective embed := by
    intro a b hab
    funext i
    apply Fin.ext
    simpa [embed] using congrArg Fin.val (congrFun hab i)
  have himage : (truncIndex u L0).image embed =
      Finset.univ.filter (fun j : Fin u → Fin B => (∑ i, (j i).val) < L0) := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := (Finset.mem_filter.mp ha).2
      simpa [embed] using h
    · intro hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      let a : Fin u → Fin L0 := fun i => ⟨(j i).val, by
        have hle : (j i).val ≤ ∑ k, (j k).val :=
          Finset.single_le_sum (fun k _ => Nat.zero_le (j k).val) (Finset.mem_univ i)
        omega⟩
      refine Finset.mem_image.mpr ⟨a, ?_, ?_⟩
      · simpa [truncIndex] using hj
      · funext i
        exact Fin.ext rfl
  have htruncEq :
      (∑ j ∈ truncIndex u L0, parityTerm n b (fun i => (j i).val)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin u → Fin B => (∑ i, (j i).val) < L0),
          parityTerm n b (fun i => (j i).val) := by
    rw [← himage, Finset.sum_image (g := embed) (fun a _ b _ h => hemb_inj h)]
    simp [embed]
  have hfull := sum_box_parityTerm_eq_indicator n b hb B hBmax
  have hbit_iff : (∀ i, b i = n i % 2) ↔ hashSig T c x p = s := by
    constructor
    · intro h
      exact (hashSig_eq_iff_toNat_mod T hAdm c s hp).mpr (by intro i; exact (h i).symm)
    · intro h i
      exact ((hashSig_eq_iff_toNat_mod T hAdm c s hp).mp h i).symm
  have hfullInd :
      (∑ j : Fin u → Fin B, parityTerm n b (fun i => (j i).val)) =
        if hashSig T c x p = s then 1 else 0 := by
    simpa [hbit_iff] using hfull
  let rest : ℚ := ∑ j ∈ Finset.univ.filter
      (fun j : Fin u → Fin B => ¬ (∑ i, (j i).val) < L0),
      parityTerm n b (fun i => (j i).val)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin u → Fin B => (∑ i, (j i).val) < L0)
      (f := fun j => parityTerm n b (fun i => (j i).val))
  have hrestInt : ∃ Z : ℤ, rest = (2 : ℚ) ^ M * (Z : ℚ) := by
    have hdvd : (2 : ℤ) ^ M ∣ ∑ j ∈ Finset.univ.filter
        (fun j : Fin u → Fin B => ¬ (∑ i, (j i).val) < L0),
        parityTermInt n b (fun i => (j i).val) := by
      apply Finset.dvd_sum
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hsum : 2 * (M + u) ≤ ∑ i, (j i).val := by omega
      exact pow_dvd_parityTermInt n b (fun i => (j i).val) hsum
    rcases hdvd with ⟨Z, hZ⟩
    refine ⟨Z, ?_⟩
    have hcast : rest = (((∑ j ∈ Finset.univ.filter
        (fun j : Fin u → Fin B => ¬ (∑ i, (j i).val) < L0),
        parityTermInt n b (fun i => (j i).val)) : ℤ) : ℚ) := by
      dsimp only [rest]
      push_cast
      apply Finset.sum_congr rfl
      intro j hj
      rw [cast_parityTermInt]
    rw [hcast, hZ]
    push_cast
    ring
  rcases hrestInt with ⟨Z, hZ⟩
  have htruncEval : evalAt T p (parityG T c x s M) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin u → Fin B => (∑ i, (j i).val) < L0),
        parityTerm n b (fun i => (j i).val) := by
    rw [evalAt_parityG_eq_sum T hAdm c s M hp, htruncEq]
  rw [htruncEval]
  rw [hfullInd] at hsplit
  have hsum_rest : (∑ j ∈ Finset.univ.filter
      (fun j : Fin u → Fin B => ¬ (∑ i, (j i).val) < L0),
      parityTerm n b (fun i => (j i).val)) = (2 : ℚ) ^ M * (Z : ℚ) := by
    simpa only [rest] using hZ
  rw [hsum_rest] at hsplit
  refine ⟨-Z, ?_⟩
  have hco : ((-Z : ℤ) : ℚ) = -(Z : ℚ) := by push_cast; ring
  rw [hco, mul_neg]
  linarith

end
end P312II
