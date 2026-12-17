module

public import P312II.ParityHash
public import P312II.RankBound
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Polynomial parity indicators and the sum-of-local-ranks estimate. -/

@[expose] public section

open scoped BigOperators Classical
set_option linter.style.haveILetI false

namespace P312II
noncomputable section

/-- The `j`-th Newton coefficient of the odd indicator. -/
def oddCoeff (j : ℕ) : ℚ :=
  if j = 0 then 0 else (-1 : ℚ) ^ (j - 1) * (2 : ℚ) ^ (j - 1)

/-- Coefficients for `b=1` (odd indicator) and `b=0` (even indicator). -/
def parityCoeff (b : ℕ) (j : ℕ) : ℚ :=
  if b = 1 then oddCoeff j else (if j = 0 then 1 else 0) - oddCoeff j

lemma mod_two_cast_eq (n : ℕ) :
    ((n % 2 : ℕ) : ℚ) = (1 - (-1 : ℚ) ^ n) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : n % 2 = 0
    · have h2 : (n + 1) % 2 = 1 := by omega
      rw [h] at ih
      norm_num at ih
      have hp : (-1 : ℚ) ^ n = 1 := by linarith
      simp [h2, pow_succ, hp]
    · have hn : n % 2 = 1 := by omega
      have h2 : (n + 1) % 2 = 0 := by omega
      rw [hn] at ih
      norm_num at ih
      have hp : (-1 : ℚ) ^ n = -1 := by linarith
      simp [h2, pow_succ, hp]

lemma sum_choose_oddCoeff (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * oddCoeff j) = ((n % 2 : ℕ) : ℚ) := by
  let E : ℚ := ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * (-2 : ℚ) ^ j
  have hE : E = (-1 : ℚ) ^ n := by
    have hb := add_pow (-2 : ℚ) 1 n
    calc
      E = ∑ j ∈ Finset.range (n + 1),
          ((-2 : ℚ) ^ j * (1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ)) := by
        dsimp [E]
        apply Finset.sum_congr rfl
        intro j _
        simp [mul_comm]
      _ = (-1 : ℚ) ^ n := by rw [← hb]; norm_num
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (Nat.choose n j : ℚ) * oddCoeff j =
        (1 / 2 : ℚ) * ((if j = 0 then 1 else 0) - (Nat.choose n j : ℚ) * (-2 : ℚ) ^ j) := by
    intro j _
    by_cases h : j = 0
    · subst h
      norm_num [oddCoeff]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp only [oddCoeff, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      have hpow : (-1 : ℚ) ^ k * (2 : ℚ) ^ k = (-2 : ℚ) ^ k := by
        rw [← mul_pow]
        norm_num
      rw [hpow]
      rw [pow_succ (-2 : ℚ) k]
      ring
  calc
    (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * oddCoeff j)
        = ∑ j ∈ Finset.range (n + 1),
            (1 / 2 : ℚ) * ((if j = 0 then 1 else 0) -
              (Nat.choose n j : ℚ) * (-2 : ℚ) ^ j) := Finset.sum_congr rfl hterm
    _ = (1 / 2 : ℚ) * (1 - E) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [E]
    _ = ((n % 2 : ℕ) : ℚ) := by
      rw [hE, mod_two_cast_eq n]
      ring

lemma sum_choose_parityCoeff_one (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * parityCoeff 1 j) = ((n % 2 : ℕ) : ℚ) := by
  simpa [parityCoeff] using sum_choose_oddCoeff n

lemma sum_choose_parityCoeff_zero (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * parityCoeff 0 j) =
      1 - ((n % 2 : ℕ) : ℚ) := by
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (Nat.choose n j : ℚ) * parityCoeff 0 j =
        (if j = 0 then 1 else 0) - (Nat.choose n j : ℚ) * oddCoeff j := by
    intro j _
    by_cases h : j = 0
    · subst j
      simp [parityCoeff]
    · simp [parityCoeff, h]
  calc
    (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * parityCoeff 0 j)
        = ∑ j ∈ Finset.range (n + 1),
            ((if j = 0 then 1 else 0) - (Nat.choose n j : ℚ) * oddCoeff j) := by
          exact Finset.sum_congr rfl hterm
    _ = 1 - ((n % 2 : ℕ) : ℚ) := by
      rw [Finset.sum_sub_distrib, sum_choose_oddCoeff]
      simp


/-- The rational binomial polynomial binom(L,j) in a multivariate linear form. -/
def chooseForm {σ : Type*} [CommSemiring (MvPolynomial σ ℚ)] (L : MvPolynomial σ ℚ) (j : ℕ) :
    MvPolynomial σ ℚ :=
  MvPolynomial.C ((j.factorial : ℚ)⁻¹) *
    ∏ r ∈ Finset.range j, (L - MvPolynomial.C (r : ℚ))

lemma evalAt_chooseForm_eq (T : TableData) (p : ℕ) (L : MvPolynomial T.Q ℚ) (j n : ℕ)
    (hL : evalAt T p L = (n : ℚ)) :
    evalAt T p (chooseForm L j) = (Nat.choose n j : ℚ) := by
  classical
  have hLeval : MvPolynomial.eval (fun q : T.Q => (T.v p q.val : ℚ)) L = (n : ℚ) := by
    simpa [evalAt] using hL
  have hprod :
      MvPolynomial.eval (fun q : T.Q => (T.v p q.val : ℚ))
        (∏ r ∈ Finset.range j, (L - MvPolynomial.C (r : ℚ))) =
      ∏ r ∈ Finset.range j, ((n : ℚ) - r) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro r _
    simp [hLeval]
  have hdesc : (∏ r ∈ Finset.range j, ((n : ℚ) - r)) =
      (descPochhammer ℚ j).eval (n : ℚ) := by
    exact (descPochhammer_eval_eq_prod_range j (n : ℚ)).symm
  have hchoose := Nat.cast_choose_eq_descPochhammer_div (K := ℚ) n j
  rw [evalAt, chooseForm, map_mul, hprod, hdesc]
  simp only [MvPolynomial.eval_C, hchoose, div_eq_mul_inv]
  ring
lemma totalDegree_chooseForm (T : TableData) (L : MvPolynomial T.Q ℚ) (hL : L.totalDegree ≤ 1) (j : ℕ) :
    (chooseForm L j).totalDegree ≤ j := by
  classical
  rw [chooseForm]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hsum : ∑ r ∈ Finset.range j, (L - MvPolynomial.C (r : ℚ)).totalDegree ≤
      ∑ _r ∈ Finset.range j, (1 : ℕ) := by
    apply Finset.sum_le_sum
    intro r _
    exact (MvPolynomial.totalDegree_sub_C_le L (r : ℚ)).trans hL
  simpa using hsum

/-- Size of the even lift added to the parity hash. -/
def hashK (T : TableData) (x : ℝ) : ℕ := T.Q.card * ⌊x ^ 4⌋₊

/-- The integer value of the i-th linear parity hash at column p. -/
def hashVal (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2) (x : ℝ) (i : Fin u) (p : ℕ) : ℤ :=
  ∑ q : T.Q, ((c i q).val : ℤ) * T.v p q.val + 2 * (hashK T x : ℤ)

/-- A rational linear form with the same value as the integer hash. -/
def hashLinForm (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2) (x : ℝ) (i : Fin u) :
    MvPolynomial T.Q ℚ :=
  MvPolynomial.C ((2 * hashK T x : ℕ) : ℚ) +
    ∑ q : T.Q, MvPolynomial.C ((c i q).val : ℚ) * MvPolynomial.X q

lemma evalAt_hashLinForm (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2) (x : ℝ)
    (i : Fin u) (p : ℕ) :
    evalAt T p (hashLinForm T c x i) = (hashVal T c x i p : ℚ) := by
  classical
  simp [evalAt, hashLinForm, hashVal]
  ring

lemma totalDegree_hashLinForm (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2) (x : ℝ)
    (i : Fin u) : (hashLinForm T c x i).totalDegree ≤ 1 := by
  classical
  rw [hashLinForm]
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_C]
  refine max_le (by omega) ?_
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro q _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

lemma hashVal_nonneg (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (i : Fin u) {p : ℕ} (hp : p ∈ T.P) :
    0 ≤ hashVal T c x i p := by
  classical
  have hterm : ∀ q : T.Q, -((⌊x ^ 4⌋₊ : ℤ)) ≤
      ((c i q).val : ℤ) * T.v p q.val := by
    intro q
    have hq := TableData.admissible_entry hAdm hp q.property
    have hlt : (c i q).val < 2 := ZMod.val_lt _
    have hvcases : (c i q).val = 0 ∨ (c i q).val = 1 := by omega
    have hvlow : -((⌊x ^ 4⌋₊ : ℕ) : ℤ) ≤ T.v p q.val := by omega
    rcases hvcases with h0 | h1
    · simp [h0]
    · simpa [h1] using hvlow
  have hsum := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hterm q)
  have hsum' : (∑ q : T.Q, -((⌊x ^ 4⌋₊ : ℕ) : ℤ)) ≤
      ∑ q : T.Q, ((c i q).val : ℤ) * T.v p q.val := by
    simpa using hsum
  rw [hashVal]
  have hcard : (∑ q : T.Q, -((⌊x ^ 4⌋₊ : ℕ) : ℤ)) =
      -((hashK T x : ℕ) : ℤ) := by
    simp [hashK, Finset.sum_const]
  have hKnonneg : (0 : ℤ) ≤ hashK T x := by positivity
  linarith


/-- The vector of row entries reduced modulo two. -/
def parityVec (T : TableData) (p : ℕ) : T.Q → ZMod 2 :=
  fun q => (T.v p q.val : ZMod 2)

/-- The vector of the u parity-hash bits at a column. -/
def hashSig (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2) (x : ℝ) (p : ℕ) :
    Fin u → ZMod 2 :=
  fun i => (hashVal T c x i p : ZMod 2)

lemma hashSig_eq_dot2 (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2) (x : ℝ)
    (i : Fin u) (p : ℕ) : hashSig T c x p i = dot2 (c i) (parityVec T p) := by
  classical
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [hashSig, hashVal, parityVec, dot2, h2]

lemma hashSig_injective (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2) (x : ℝ)
    (hsep : ∀ z ∈ T.P.image (parityVec T), ∀ z' ∈ T.P.image (parityVec T),
      (∀ i, dot2 (c i) z = dot2 (c i) z') → z = z') :
    ∀ p ∈ T.P, ∀ p' ∈ T.P, hashSig T c x p = hashSig T c x p' →
      parityVec T p = parityVec T p' := by
  intro p hp p' hp' h
  apply hsep (parityVec T p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    (parityVec T p') (Finset.mem_image.mpr ⟨p', hp', rfl⟩)
  intro i
  have hi := congrFun h i
  simpa [hashSig_eq_dot2] using hi

/-- Indices of the truncated multivariate binomial expansion. -/
def truncIndex (u L0 : ℕ) : Finset (Fin u → Fin L0) :=
  Finset.univ.filter (fun j => (∑ i : Fin u, (j i).val) < L0)

/-- The degree-truncated Newton polynomial that indicates a parity signature. -/
def parityG (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2) (x : ℝ)
    (s : Fin u → ZMod 2) (M : ℕ) : MvPolynomial T.Q ℚ :=
  ∑ j ∈ truncIndex u (2 * (M + u)),
    MvPolynomial.C (∏ i : Fin u, parityCoeff (s i).val (j i).val) *
      ∏ i : Fin u, chooseForm (hashLinForm T c x i) (j i).val

lemma totalDegree_parityG_lt (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2) (x : ℝ)
    (s : Fin u → ZMod 2) (M : ℕ) (hL0 : 0 < 2 * (M + u)) :
    (parityG T c x s M).totalDegree < 2 * (M + u) := by
  classical
  unfold parityG
  have hle : (∑ j ∈ truncIndex u (2 * (M + u)),
      MvPolynomial.C (∏ i : Fin u, parityCoeff (s i).val (j i).val) *
        ∏ i : Fin u, chooseForm (hashLinForm T c x i) (j i).val).totalDegree ≤
      2 * (M + u) - 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro j hj
    have hjsum : (∑ i : Fin u, (j i).val) < 2 * (M + u) := (Finset.mem_filter.mp hj).2
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hC : (MvPolynomial.C (σ := T.Q) (∏ i : Fin u, parityCoeff (s i).val (j i).val)).totalDegree = 0 := by
      exact MvPolynomial.totalDegree_C _
    have hprod : (∏ i : Fin u, chooseForm (hashLinForm T c x i) (j i).val).totalDegree ≤
        ∑ i : Fin u, (chooseForm (hashLinForm T c x i) (j i).val).totalDegree := by
      exact MvPolynomial.totalDegree_finsetProd _ _
    have hterm : ∑ i : Fin u, (chooseForm (hashLinForm T c x i) (j i).val).totalDegree ≤
        ∑ i : Fin u, (j i).val := by
      apply Finset.sum_le_sum
      intro i _
      exact totalDegree_chooseForm T (hashLinForm T c x i) (totalDegree_hashLinForm T c x i) (j i).val
    rw [hC]
    omega
  omega

end
end P312II