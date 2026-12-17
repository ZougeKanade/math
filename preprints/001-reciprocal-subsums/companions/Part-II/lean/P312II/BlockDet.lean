module

public import P312II.ParityIndicator
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-! Determinant lower-bound input for parity-class rank sum. -/

@[expose] public section

open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

/-- Integer representative of a monomial value at a table column. -/
def monoEvalInt (T : TableData) (p : ℕ) (a : T.Q →₀ ℕ) : ℤ :=
  MvPolynomial.eval (fun q : T.Q => T.v p q.val) (MvPolynomial.monomial a 1)

lemma cast_monoEvalInt (T : TableData) (p : ℕ) (a : T.Q →₀ ℕ) :
    (monoEvalInt T p a : ℚ) = monoEval T p a := by
  simpa [monoEvalInt, monomialInt] using cast_eval_monomialInt_column T p a

/-- The square matrix formed by one chosen monomial basis and one chosen column basis
has nonzero determinant. -/
lemma det_block_ne_zero (T : TableData) (I : Finset ℕ) (d : ℕ)
    (a : Fin (Hd T I d) → {s : T.Q →₀ ℕ // s.sum (fun _ e => e) ≤ d})
    (ha : LinearIndependent ℚ (fun k => fun p : I => monoEval T p.val (a k).1))
    (S : Finset ℕ)
    (hspan : ∀ f : MvPolynomial.restrictTotalDegree T.Q ℚ d,
      (∀ p ∈ S, evalAt T p f.1 = 0) → ∀ p ∈ I, evalAt T p f.1 = 0)
    (eS : Fin (Hd T I d) ≃ S) :
    (Matrix.of (fun i j : Fin (Hd T I d) => monoEvalInt T (eS j).1 (a i).1)).det ≠ 0 := by
  classical
  let r := Hd T I d
  let M : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of (fun i j : Fin r => monoEvalInt T (eS j).1 (a i).1)
  intro hdet
  have hdetT : M.transpose.det = 0 := by
    rw [Matrix.det_transpose]
    exact hdet
  obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M.transpose)).mpr hdetT
  let f : MvPolynomial T.Q ℚ :=
    ∑ i : Fin r, MvPolynomial.C (v i : ℚ) * MvPolynomial.monomial (a i).1 (1 : ℚ)
  have hdeg : f.totalDegree ≤ d := by
    refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro i hi
    have hC : (MvPolynomial.C (σ := T.Q) (R := ℚ) (v i : ℚ)).totalDegree ≤ 0 := by rw [MvPolynomial.totalDegree_C]
    have hm : (MvPolynomial.monomial (a i).1 (1 : ℚ)).totalDegree ≤ d :=
      (MvPolynomial.totalDegree_monomial_le _ _).trans (a i).2
    have hsum : (MvPolynomial.C (σ := T.Q) (R := ℚ) (v i : ℚ)).totalDegree +
        (MvPolynomial.monomial (a i).1 (1 : ℚ)).totalDegree ≤ d := by omega
    exact (MvPolynomial.totalDegree_mul (MvPolynomial.C (v i : ℚ))
      (MvPolynomial.monomial (a i).1 (1 : ℚ))).trans hsum
  let fsub : MvPolynomial.restrictTotalDegree T.Q ℚ d :=
    ⟨f, (MvPolynomial.mem_restrictTotalDegree (p := f) (m := d)).mpr hdeg⟩
  have heval : ∀ p : ℕ, evalAt T p f =
      ∑ i : Fin r, (v i : ℚ) * monoEval T p (a i).1 := by
    intro p
    simp [f, evalAt, map_sum, monoEval, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  have hSzero : ∀ p ∈ S, evalAt T p f = 0 := by
    intro p hp
    let x : S := ⟨p, hp⟩
    let j : Fin r := eS.symm x
    have hcol : (eS j).1 = p := by
      simp [j, x]
    have hMj := congrFun hMv j
    have hz : ∑ i : Fin r, monoEvalInt T p (a i).1 * v i = 0 := by
      simpa [M, Matrix.mulVec, dotProduct, hcol] using hMj
    have hzQ : ∑ i : Fin r, (v i : ℚ) * monoEval T p (a i).1 = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ℚ) hz
      simpa [Int.cast_sum, Int.cast_mul, cast_monoEvalInt, mul_comm] using hcast
    rw [heval p]
    exact hzQ
  have hIzero : ∀ p ∈ I, evalAt T p f = 0 := hspan fsub hSzero
  have hcoef := (Fintype.linearIndependent_iff.mp ha) (fun i => (v i : ℚ)) ?_
  · apply hv
    funext i
    exact_mod_cast hcoef i
  · funext p
    have hp := hIzero p.val p.2
    rw [heval p.val] at hp
    simpa [Finset.sum_apply, smul_eq_mul] using hp


lemma natAbs_monoEvalInt_le (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    {d : ℕ} {p : ℕ} (hp : p ∈ T.P) {a : T.Q →₀ ℕ}
    (ha : a.sum (fun _ e => e) ≤ d) :
    (monoEvalInt T p a).natAbs ≤ (⌊x ^ 4⌋₊ + 1) ^ d := by
  classical
  let U := ⌊x ^ 4⌋₊
  have hval : monoEvalInt T p a = ∏ q : T.Q, (T.v p q.val) ^ a q := by
    simpa [monoEvalInt, monomialInt] using
      eval_monomialInt T (fun q : T.Q => T.v p q.val) a
  have hprod : (∏ q : T.Q, (T.v p q.val) ^ a q).natAbs =
      ∏ q : T.Q, (T.v p q.val).natAbs ^ a q := by
    simp [Int.natAbs_pow]
  rw [hval, hprod]
  have hle : ∀ q : T.Q, (T.v p q.val).natAbs ^ a q ≤ (U + 1) ^ a q := by
    intro q
    exact Nat.pow_le_pow_left (Nat.le_succ_of_le (TableData.admissible_entry hAdm hp q.2).2) _
  calc
    (∏ q : T.Q, (T.v p q.val).natAbs ^ a q) ≤ ∏ q : T.Q, (U + 1) ^ a q :=
      Finset.prod_le_prod (fun q _ => hle q)
    _ = (U + 1) ^ (∑ q : T.Q, a q) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ (U + 1) ^ d := by
      apply Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le U))
      rw [show (∑ q : T.Q, a q) = a.sum (fun _ e => e) by rw [Finsupp.sum]; exact (Finset.sum_subset (Finset.subset_univ a.support) (fun q _ hq => by simpa [Finsupp.mem_support_iff] using hq)).symm]
      exact ha

lemma det_block_natAbs_le (r : ℕ)
    (A : Matrix (Fin r) (Fin r) ℤ) (B : ℕ)
    (hB : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ Nat.factorial r * B ^ r := by
  classical
  have habs : ∀ i j, |A i j| ≤ (B : ℤ) := by
    intro i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hB i j
  have h := Matrix.det_le (A := A) (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ))
    (x := (B : ℤ)) habs
  change |A.det| ≤ _ at h
  have h2 : (A.det.natAbs : ℤ) ≤ (Nat.factorial r * B ^ r : ℕ) := by
    rw [← Int.abs_eq_natAbs]
    simpa [Fintype.card_fin, smul_eq_mul] using h
  exact_mod_cast h2

end
end P312II
