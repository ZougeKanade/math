module

public import P312II.ParityClass
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Chosen parity blocks and the stacked global matrix. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

noncomputable def parityBlockCols (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (d : ℕ) (s : Fin u → ZMod 2) : Finset ℕ :=
  Classical.choose (exists_basis_cols T (parityClass T c x s) d)

lemma parityBlockCols_subset (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (d : ℕ) (s : Fin u → ZMod 2) :
    parityBlockCols T c x d s ⊆ parityClass T c x s :=
  (Classical.choose_spec (exists_basis_cols T (parityClass T c x s) d)).1

lemma parityBlockCols_card (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (d : ℕ) (s : Fin u → ZMod 2) :
    (parityBlockCols T c x d s).card = Hd T (parityClass T c x s) d :=
  (Classical.choose_spec (exists_basis_cols T (parityClass T c x s) d)).2.1

lemma parityBlockCols_span (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (d : ℕ) (s : Fin u → ZMod 2) :
    ∀ f : MvPolynomial.restrictTotalDegree T.Q ℚ d,
      (∀ p ∈ parityBlockCols T c x d s, evalAt T p f.1 = 0) →
        ∀ p ∈ parityClass T c x s, evalAt T p f.1 = 0 :=
  (Classical.choose_spec (exists_basis_cols T (parityClass T c x s) d)).2.2

noncomputable def parityBlockBasis (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (d : ℕ) (s : Fin u → ZMod 2) :
    Fin (Hd T (parityClass T c x s) d) → {m : T.Q →₀ ℕ // m.sum (fun _ e => e) ≤ d} :=
  Classical.choose (exists_mono_basis T (parityClass T c x s) d)

lemma parityBlockBasis_li (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (d : ℕ) (s : Fin u → ZMod 2) :
    LinearIndependent ℚ (fun k => fun p : parityClass T c x s =>
      monoEval T p.val (parityBlockBasis T c x d s k).1) :=
  Classical.choose_spec (exists_mono_basis T (parityClass T c x s) d)

noncomputable def parityBlockEquiv (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d : ℕ) (s : Fin u → ZMod 2) :
    Fin (Hd T (parityClass T c x s) d) ≃ parityBlockCols T c x d s := by
  classical
  exact (Fintype.equivFinOfCardEq (by simpa using parityBlockCols_card T c x d s)).symm

noncomputable def parityBlockMatrix (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d : ℕ) (s : Fin u → ZMod 2) :
    Matrix (Fin (Hd T (parityClass T c x s) d))
      (Fin (Hd T (parityClass T c x s) d)) ℤ :=
  Matrix.of (fun i j => monoEvalInt T (parityBlockEquiv T c x d s j).1
    (parityBlockBasis T c x d s i).1)

lemma parityBlockMatrix_det_ne_zero (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d : ℕ) (s : Fin u → ZMod 2) :
    (parityBlockMatrix T c x d s).det ≠ 0 := by
  exact det_block_ne_zero T (parityClass T c x s) d
    (parityBlockBasis T c x d s) (parityBlockBasis_li T c x d s)
    (parityBlockCols T c x d s) (parityBlockCols_span T c x d s)
    (parityBlockEquiv T c x d s)

lemma parityBlockMatrix_det_natAbs_le (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d : ℕ) (s : Fin u → ZMod 2)
    {y : ℝ} (hAdm : T.Admissible x y) :
    (parityBlockMatrix T c x d s).det.natAbs ≤
      Nat.factorial (Hd T (parityClass T c x s) d) *
        ((⌊x ^ 4⌋₊ + 1) ^ d) ^ Hd T (parityClass T c x s) d := by
  classical
  apply det_block_natAbs_le
  intro i j
  apply natAbs_monoEvalInt_le T hAdm
  · exact parityClass_subset T c x s (parityBlockCols_subset T c x d s
      (parityBlockEquiv T c x d s j).2)
  · exact (parityBlockBasis T c x d s i).2

abbrev parityIndex (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (d : ℕ) : Type :=
  Σ s : Fin u → ZMod 2, Fin (Hd T (parityClass T c x s) d)

noncomputable def parityFinEquiv (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d : ℕ) :
    parityIndex T c x d ≃ Fin (Fintype.card (parityIndex T c x d)) :=
  Fintype.equivFin (parityIndex T c x d)

noncomputable def parityStackEntry (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d : ℕ) (M : ℕ)
    {y : ℝ} (hAdm : T.Admissible x y) (i j : parityIndex T c x d) : ℤ :=
  let p := (parityBlockEquiv T c x d j.1 j.2).1
  (if hashSig T c x p = i.1 then
      monoEvalInt T p (parityBlockBasis T c x d i.1 i.2).1 else 0) +
    ((2 : ℕ) ^ M) * Classical.choose
      (evalAt_parityG_mul_monomial T hAdm c i.1 M
        (parityClass_subset T c x j.1 (parityBlockCols_subset T c x d j.1
          (parityBlockEquiv T c x d j.1 j.2).2))
        (parityBlockBasis T c x d i.1 i.2).1)

noncomputable def parityStackMatrix (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d : ℕ) (M : ℕ)
    {y : ℝ} (hAdm : T.Admissible x y) :
    Matrix (parityIndex T c x d) (parityIndex T c x d) ℤ :=
  Matrix.of (parityStackEntry T c x d M hAdm)

noncomputable def parityStackFinMatrix (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d : ℕ) (M : ℕ)
    {y : ℝ} (hAdm : T.Admissible x y) :
    Matrix (Fin (Fintype.card (parityIndex T c x d)))
      (Fin (Fintype.card (parityIndex T c x d))) ℤ :=
  Matrix.of (fun I J => parityStackMatrix T c x d M hAdm
    ((parityFinEquiv T c x d).symm I) ((parityFinEquiv T c x d).symm J))

end
end P312II
