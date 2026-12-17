module

public import P312II.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Pi

/-! Monomial counting proof of Lemma 3.2. -/

@[expose] public section

open scoped BigOperators Classical
set_option linter.style.haveILetI false

namespace P312II
noncomputable section

/-- Evaluation of the monomial with exponent `s` at column `p`. -/
def monoEval (T : TableData) (p : ℕ) (s : T.Q →₀ ℕ) : ℚ :=
  ∏ q : T.Q, (T.v p q.val : ℚ) ^ s q

lemma evalAt_monomial (T : TableData) (p : ℕ) (s : T.Q →₀ ℕ) :
    evalAt T p (MvPolynomial.monomial s 1) = monoEval T p s := by
  simp [evalAt, monoEval, MvPolynomial.eval_monomial, Finsupp.prod_fintype]

lemma span_monoEval_eq_range (T : TableData) (I : Finset ℕ) (d : ℕ) :
    Submodule.span ℚ (Set.range (fun s : {s : T.Q →₀ ℕ // s.sum (fun _ e => e) ≤ d} =>
      fun p : I => monoEval T p.val s.1)) = LinearMap.range (evalMap T I d) := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨s, rfl⟩
    have hdeg : (MvPolynomial.monomial s.1 (1 : ℚ)).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_monomial_le s.1 1).trans s.2
    refine ⟨⟨MvPolynomial.monomial s.1 1,
      (MvPolynomial.mem_restrictTotalDegree (m := d) (p := MvPolynomial.monomial s.1 1)).2 hdeg⟩, ?_⟩
    funext p
    rw [evalMap_apply_apply, evalAt_monomial]
  · intro x hx
    obtain ⟨f, rfl⟩ := hx
    have hsum : (evalMap T I d f : I → ℚ) =
        ∑ s ∈ f.1.support, (f.1.coeff s : ℚ) •
          (fun p : I => monoEval T p.val s) := by
      funext p
      rw [evalMap_apply_apply]
      have hmono : ∀ s : T.Q →₀ ℕ,
          evalAt T p (MvPolynomial.monomial s (f.1.coeff s)) =
            (f.1.coeff s : ℚ) * monoEval T p s := by
        intro s
        have hsm : MvPolynomial.monomial s (f.1.coeff s) =
            MvPolynomial.C (f.1.coeff s) * MvPolynomial.monomial s 1 := by
          rw [MvPolynomial.C_mul_monomial, mul_one]
        calc evalAt T p (MvPolynomial.monomial s (f.1.coeff s))
            = evalAt T p (MvPolynomial.C (f.1.coeff s) * MvPolynomial.monomial s 1) := by
                rw [hsm]
          _ = evalAt T p (MvPolynomial.C (f.1.coeff s)) * evalAt T p (MvPolynomial.monomial s 1) := by
                simp [evalAt]
          _ = (f.1.coeff s : ℚ) * monoEval T p s := by
                rw [evalAt_monomial]
                simp [evalAt]
      calc evalAt T p f.1
          = evalAt T p (∑ s ∈ f.1.support, MvPolynomial.monomial s (f.1.coeff s)) := by
              conv_lhs => rw [MvPolynomial.as_sum f.1]
        _ = ∑ s ∈ f.1.support, evalAt T p (MvPolynomial.monomial s (f.1.coeff s)) := by
              simp only [evalAt]
              rw [map_sum]
        _ = ∑ s ∈ f.1.support, (f.1.coeff s : ℚ) * monoEval T p s := by
              simp only [hmono]
        _ = ∑ s ∈ f.1.support, (f.1.coeff s : ℚ) • monoEval T p s := by
              exact Finset.sum_congr rfl (fun _ _ => (smul_eq_mul _ _).symm)
        _ = (∑ s ∈ f.1.support, (f.1.coeff s : ℚ) •
              (fun r : I => monoEval T r.val s)) p := by
              exact (Finset.sum_apply (α := I) (M := fun _ => ℚ) p f.1.support
                (fun s r => (f.1.coeff s : ℚ) • monoEval T r.val s)).symm
    rw [hsum]
    refine Submodule.sum_mem _ (fun s hs => Submodule.smul_mem _ _ ?_)
    have hdeg : s.sum (fun _ e => e) ≤ d :=
      (MvPolynomial.le_totalDegree hs).trans
        ((MvPolynomial.mem_restrictTotalDegree (m := d) (p := f.1)).mp f.2)
    exact Submodule.subset_span ⟨⟨s, hdeg⟩, rfl⟩


lemma finsupp_apply_le_sum (T : TableData) {s : T.Q →₀ ℕ} {d : ℕ}
    (h : s.sum (fun _ e => e) ≤ d) (q : T.Q) : s q ≤ d := by
  by_cases hq : q ∈ s.support
  · have hle : s q ≤ ∑ a ∈ s.support, s a :=
      Finset.single_le_sum (f := fun a => s a) (fun _ _ => Nat.zero_le _) hq
    have hsum : s.sum (fun _ e => e) = ∑ a ∈ s.support, s a := by
      simp [Finsupp.sum]
    omega
  · have h0 : s q = 0 := by
      simpa [Finsupp.mem_support_iff] using hq
    omega

/-- Monomials of total degree at most `d`, independent on the columns `I`. -/
lemma exists_mono_basis (T : TableData) (I : Finset ℕ) (d : ℕ) :
    ∃ a : Fin (Hd T I d) → {s : T.Q →₀ ℕ // s.sum (fun _ e => e) ≤ d},
      LinearIndependent ℚ (fun k => fun p : I => monoEval T p.val (a k).1) := by
  classical
  let E := {s : T.Q →₀ ℕ // s.sum (fun _ e => e) ≤ d}
  haveI hEfin : Fintype E := by
    let f : E → (T.Q → Fin (d + 1)) := fun s q =>
      ⟨s.1 q, Nat.lt_succ_of_le (finsupp_apply_le_sum T s.2 q)⟩
    refine Fintype.ofInjective f ?_
    intro x y hxy
    apply Subtype.ext
    apply Finsupp.ext
    intro q
    have hq := congrFun hxy q
    exact congrArg Fin.val hq
  let v : E → (I → ℚ) := fun s p => monoEval T p.val s.1
  have hspan : Submodule.span ℚ (Set.range v) = LinearMap.range (evalMap T I d) :=
    span_monoEval_eq_range T I d
  obtain ⟨κ, b, hb_inj, hb_span, hb_li⟩ := exists_linearIndependent' ℚ v
  letI : Finite κ := Finite.of_injective b hb_inj
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Hd T I d := by
    have h := finrank_span_eq_card hb_li
    rw [hb_span, hspan] at h
    exact h.symm
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun k => b (e.symm k), ?_⟩
  have hcomp := hb_li.comp e.symm e.symm.injective
  simpa [Function.comp_def, v] using hcomp

/-- The integer monomial with exponent vector `s`, with coefficient one. -/
def monomialInt (T : TableData) (s : T.Q →₀ ℕ) : MvPolynomial T.Q ℤ :=
  MvPolynomial.monomial s 1

@[simp] lemma eval_monomialInt (T : TableData) (z : T.Q → ℤ) (s : T.Q →₀ ℕ) :
    MvPolynomial.eval z (monomialInt T s) = ∏ q : T.Q, z q ^ s q := by
  classical
  simp [monomialInt, MvPolynomial.eval_monomial, Finsupp.prod_fintype]

/-- Evaluation of an integer monomial at the row labels is nonnegative and
bounded by the row-label ceiling and its total degree. -/
lemma eval_monomialInt_label_le (T : TableData) {x : ℝ}
    (hrow : ∀ q ∈ T.Q, 0 ≤ q ∧ (q : ℝ) ≤ Real.exp (4 * x)) (s : T.Q →₀ ℕ) :
    0 ≤ MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (monomialInt T s) ∧
      (MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (monomialInt T s) : ℝ) ≤
        Real.exp (4 * x * (s.sum (fun _ e => e) : ℕ)) := by
  constructor
  · rw [eval_monomialInt]
    exact Finset.prod_nonneg (fun q _ => pow_nonneg (Nat.cast_nonneg _) _)
  · rw [eval_monomialInt]
    have hcast : ((∏ q : T.Q, (q.val : ℤ) ^ s q : ℤ) : ℝ) =
        ∏ q : T.Q, ((q.val : ℝ) ^ s q) := by
      push_cast
      rfl
    rw [hcast]
    calc ∏ q : T.Q, (q.val : ℝ) ^ s q
        ≤ ∏ q : T.Q, (Real.exp (4 * x)) ^ s q := by
          apply Finset.prod_le_prod₀
          · intro q _
            exact pow_nonneg (Nat.cast_nonneg _) _
          · intro q _
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hrow q.val q.property).2 _
      _ = ∏ q : T.Q, Real.exp (4 * x * (s q : ℕ)) := by
          apply Finset.prod_congr rfl
          intro q _
          rw [← Real.exp_nat_mul]
          ring_nf
      _ = Real.exp (∑ q : T.Q, 4 * x * (s q : ℕ)) := by
          rw [Real.exp_sum]
      _ = Real.exp (4 * x * (s.sum (fun _ e => e) : ℕ)) := by
          congr 1
          have hsumdeg : (∑ q : T.Q, (s q : ℕ)) = s.sum (fun _ e => e) := by
            rw [Finsupp.sum]
            exact (Finset.sum_subset (Finset.subset_univ s.support) (by
              intro q _ hq
              simpa [Finsupp.mem_support_iff] using hq)).symm
          have hsumdegR : (∑ q : T.Q, ((s q : ℕ) : ℝ)) =
              ((s.sum (fun _ e => e) : ℕ) : ℝ) := by
            exact_mod_cast hsumdeg
          rw [← hsumdegR]
          rw [Finset.mul_sum]


/-- A nonnegative integral linear combination of integer monomials. -/
def intCombo (T : TableData) {r : ℕ} (a : Fin r → T.Q →₀ ℕ) (b : Fin r → ℕ) :
    MvPolynomial T.Q ℤ :=
  ∑ k, MvPolynomial.C (b k : ℤ) * monomialInt T (a k)

lemma eval_intCombo_label (T : TableData) {r : ℕ} (a : Fin r → T.Q →₀ ℕ)
    (b : Fin r → ℕ) :
    MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b) =
      ∑ k, (b k : ℤ) *
        MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (monomialInt T (a k)) := by
  simp [intCombo, map_sum]

lemma eval_intCombo_column (T : TableData) {r : ℕ} (a : Fin r → T.Q →₀ ℕ)
    (b : Fin r → ℕ) (p : ℕ) :
    MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b) =
      ∑ k, (b k : ℤ) *
        MvPolynomial.eval (fun q : T.Q => T.v p q.val) (monomialInt T (a k)) := by
  simp [intCombo, map_sum]

/-- Casting an integer-valued polynomial evaluation to `ZMod p` commutes with
evaluation at the cast of its input. -/
lemma zmod_eval_comp {T : TableData} {p : ℕ} (P : MvPolynomial T.Q ℤ) (g : T.Q → ℤ) :
    ((MvPolynomial.eval g P : ℤ) : ZMod p) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod p))
        (fun q : T.Q => ((g q : ℤ) : ZMod p)) P := by
  have h := MvPolynomial.eval₂_comp_right (k := Int.castRingHom (ZMod p))
    (f := RingHom.id ℤ) (g := g) (p := P)
  change ((MvPolynomial.eval₂ (RingHom.id ℤ) g P : ℤ) : ZMod p) =
    MvPolynomial.eval₂ (Int.castRingHom (ZMod p))
      (fun q : T.Q => ((g q : ℤ) : ZMod p)) P
  rw [MvPolynomial.map_id] at h
  simpa [Function.comp_def] using h

/-- At an admissible column, the integer column value is congruent to the
integer value at the row-label vector. -/
lemma intCombo_column_modEq_label {T : TableData} {x y : ℝ}
    (hAdm : T.Admissible x y) {p : ℕ} (hp : p ∈ T.P)
    {r : ℕ} (a : Fin r → T.Q →₀ ℕ) (b : Fin r → ℕ) :
    MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b) ≡
      MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b) [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff _ _ p]
  rw [show (((MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b) : ℤ) : ZMod p)) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod p))
        (fun q : T.Q => ((T.v p q.val : ℤ) : ZMod p)) (intCombo T a b) from
    zmod_eval_comp (p := p) (intCombo T a b) (fun q : T.Q => T.v p q.val)]
  rw [show (((MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b) : ℤ) : ZMod p)) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod p))
        (fun q : T.Q => ((q.val : ℤ) : ZMod p)) (intCombo T a b) from
    zmod_eval_comp (p := p) (intCombo T a b) (fun q : T.Q => (q.val : ℤ))]
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  have hmod := (TableData.admissible_entry hAdm hp i.property).1
  exact (ZMod.intCast_eq_intCast_iff _ _ p).2 hmod


lemma x_pow_four_pow_eq_exp {x : ℝ} (hx : 1 ≤ x) (d : ℕ) :
    (x ^ 4) ^ d = Real.exp (4 * (d : ℝ) * L x) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hxexp : x = Real.exp (L x) := by
    rw [L]
    exact (Real.exp_log hx0).symm
  calc
    (x ^ 4) ^ d = x ^ (4 * d) := by rw [pow_mul]
    _ = (Real.exp (L x)) ^ (4 * d) := by conv_lhs => rw [hxexp]
    _ = Real.exp ((4 * d : ℕ) * L x) := (Real.exp_nat_mul (L x) (4 * d)).symm
    _ = Real.exp (4 * (d : ℝ) * L x) := by
      congr 1
      push_cast
      ring

/-- Each column value of an integer monomial of total degree at most `d` is
bounded by `x^{4d}` (written as an exponential). -/
lemma abs_eval_monomialInt_column_le (T : TableData) {x y : ℝ}
    (hAdm : T.Admissible x y) (hx : 1 ≤ x) {p : ℕ} (hp : p ∈ T.P)
    {d : ℕ} (s : T.Q →₀ ℕ) (hs : s.sum (fun _ e => e) ≤ d) :
    |(MvPolynomial.eval (fun q : T.Q => T.v p q.val) (monomialInt T s) : ℝ)| ≤
      Real.exp (4 * (d : ℝ) * L x) := by
  classical
  rw [eval_monomialInt]
  have hcast : ((∏ q : T.Q, (T.v p q.val : ℤ) ^ s q : ℤ) : ℝ) =
      ∏ q : T.Q, (T.v p q.val : ℝ) ^ s q := by
    push_cast
    rfl
  rw [hcast, Finset.abs_prod]
  simp_rw [abs_pow]
  have hbase : ∀ q : T.Q, |(T.v p q.val : ℝ)| ≤ x ^ 4 := by
    intro q
    have h := (TableData.admissible_entry hAdm hp q.property).2
    have hle' : ((T.v p q.val).natAbs : ℝ) ≤ ((⌊x ^ 4⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast h
    have hfloor : ((⌊x ^ 4⌋₊ : ℕ) : ℝ) ≤ x ^ 4 :=
      Nat.floor_le (by positivity)
    have habs : |(T.v p q.val : ℝ)| = ((T.v p q.val).natAbs : ℝ) := by
      simp [Int.cast_abs]
    rw [habs]
    exact hle'.trans hfloor
  have hpow : ∀ q : T.Q, |(T.v p q.val : ℝ)| ^ s q ≤ (x ^ 4) ^ s q := by
    intro q
    exact pow_le_pow_left₀ (abs_nonneg _) (hbase q) _
  have hsum : (∑ q : T.Q, s q) = s.sum (fun _ e => e) := by
    rw [Finsupp.sum]
    exact (Finset.sum_subset (Finset.subset_univ s.support) (by
      intro q _ hq
      simpa [Finsupp.mem_support_iff] using hq)).symm
  calc
    ∏ q : T.Q, |(T.v p q.val : ℝ)| ^ s q ≤
        ∏ q : T.Q, (x ^ 4) ^ s q := by
      exact Finset.prod_le_prod₀ (fun q _ => by positivity) (fun q _ => hpow q)
    _ = (x ^ 4) ^ (∑ q : T.Q, s q) := by
      rw [Finset.prod_pow_eq_pow_sum]
    _ = (x ^ 4) ^ (s.sum (fun _ e => e)) := by rw [hsum]
    _ ≤ (x ^ 4) ^ d := by
      apply pow_le_pow_right₀
      · simpa using pow_le_pow_left₀ zero_le_one hx 4
      · exact hs
    _ = Real.exp (4 * (d : ℝ) * L x) := x_pow_four_pow_eq_exp hx d

lemma eval_intCombo_label_bounds (T : TableData) {x : ℝ}
    (hrow : ∀ q ∈ T.Q, 0 ≤ q ∧ (q : ℝ) ≤ Real.exp (4 * x))
    (hx0 : 0 ≤ x) {r d N : ℕ} {a : Fin r → T.Q →₀ ℕ} {b : Fin r → ℕ}
    (hdeg : ∀ k, (a k).sum (fun _ e => e) ≤ d) (hb : ∀ k, b k ≤ N) :
    0 ≤ MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b) ∧
      (MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b) : ℝ) ≤
        (r : ℝ) * (N : ℝ) * Real.exp (4 * x * (d : ℝ)) := by
  constructor
  · rw [eval_intCombo_label]
    exact Finset.sum_nonneg (fun k _ =>
      mul_nonneg (Nat.cast_nonneg _) (eval_monomialInt_label_le T hrow (a k)).1)
  · rw [eval_intCombo_label]
    push_cast
    calc
      (∑ k : Fin r, (b k : ℝ) *
          (MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (monomialInt T (a k)) : ℝ)) ≤
        ∑ k : Fin r, (N : ℝ) * Real.exp (4 * x * (d : ℝ)) := by
          apply Finset.sum_le_sum
          intro k _
          have h1 := (eval_monomialInt_label_le T hrow (a k)).2
          have h2 : Real.exp (4 * x * (((a k).sum (fun _ e => e) : ℕ) : ℝ)) ≤
              Real.exp (4 * x * (d : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hdk : (((a k).sum (fun _ e => e) : ℕ) : ℝ) ≤ (d : ℝ) :=
              by exact_mod_cast hdeg k
            nlinarith
          exact mul_le_mul (by exact_mod_cast hb k) (h1.trans h2)
            (by exact_mod_cast (eval_monomialInt_label_le T hrow (a k)).1) (Nat.cast_nonneg N)
      _ = (r : ℝ) * (N : ℝ) * Real.exp (4 * x * (d : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring


/-- The same bound for a nonnegative integer linear combination. -/
lemma abs_eval_intCombo_column_le (T : TableData) {x y : ℝ}
    (hAdm : T.Admissible x y) (hx : 1 ≤ x) {r d N : ℕ}
    {a : Fin r → T.Q →₀ ℕ} {b : Fin r → ℕ}
    (hdeg : ∀ k, (a k).sum (fun _ e => e) ≤ d) (hb : ∀ k, b k ≤ N) :
    ∀ p ∈ T.P,
      |(MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b) : ℝ)| ≤
        (r : ℝ) * (N : ℝ) * Real.exp (4 * (d : ℝ) * L x) := by
  intro p hp
  rw [eval_intCombo_column]
  push_cast
  calc
    |∑ k : Fin r, (b k : ℝ) *
        (MvPolynomial.eval (fun q : T.Q => T.v p q.val) (monomialInt T (a k)) : ℝ)| ≤
      ∑ k : Fin r, |(b k : ℝ) *
        (MvPolynomial.eval (fun q : T.Q => T.v p q.val) (monomialInt T (a k)) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin r, (N : ℝ) * Real.exp (4 * (d : ℝ) * L x) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (by exact_mod_cast hb k)
          (abs_eval_monomialInt_column_le T hAdm hx hp (a k) (hdeg k))
          (abs_nonneg _) (Nat.cast_nonneg N)
    _ = (r : ℝ) * (N : ℝ) * Real.exp (4 * (d : ℝ) * L x) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring


end
end P312II
