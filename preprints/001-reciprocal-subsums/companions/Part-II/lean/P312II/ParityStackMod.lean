module

public import P312II.ParityStackData

/-! Elementary reductions of the stacked matrix modulo `2^M`. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

lemma parityStackEntry_cast (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (d M : ℕ) {y : ℝ} (hAdm : T.Admissible x y)
    (i j : parityIndex T c x d) :
    (parityStackEntry T c x d M hAdm i j : ℚ) =
      evalAt T (parityBlockEquiv T c x d j.1 j.2).1
        (parityG T c x i.1 M *
          MvPolynomial.monomial (parityBlockBasis T c x d i.1 i.2).1 1) := by
  classical
  let p := (parityBlockEquiv T c x d j.1 j.2).1
  let a := (parityBlockBasis T c x d i.1 i.2).1
  have hp : p ∈ T.P := parityClass_subset T c x j.1
    (parityBlockCols_subset T c x d j.1 (parityBlockEquiv T c x d j.1 j.2).2)
  have hz := Classical.choose_spec (evalAt_parityG_mul_monomial T hAdm c i.1 M hp a)
  unfold parityStackEntry
  change ((((if hashSig T c x p = i.1 then monoEvalInt T p a else 0) +
      ((2 : ℕ) ^ M) * Classical.choose (evalAt_parityG_mul_monomial T hAdm c i.1 M hp a) : ℤ) : ℚ) =
    evalAt T p (parityG T c x i.1 M * MvPolynomial.monomial a 1))
  push_cast
  simp only [cast_monoEvalInt]
  exact hz.symm

lemma parityStackEntry_cast_zmod_diag (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d M : ℕ) {y : ℝ}
    (hAdm : T.Admissible x y) (s : Fin u → ZMod 2)
    (k l : Fin (Hd T (parityClass T c x s) d)) :
    (parityStackEntry T c x d M hAdm ⟨s, k⟩ ⟨s, l⟩ : ZMod (2 ^ M)) =
      (parityBlockMatrix T c x d s k l : ZMod (2 ^ M)) := by
  classical
  have hqzero : ((2 : ℕ) ^ M : ZMod (2 ^ M)) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have hhash : hashSig T c x (parityBlockEquiv T c x d s l).1 = s := by
    have hmem := parityBlockCols_subset T c x d s (parityBlockEquiv T c x d s l).2
    exact (mem_parityClass T c x s _).mp hmem |>.2
  unfold parityStackEntry parityBlockMatrix
  simp only [Matrix.of_apply]
  push_cast
  have hbase : (2 : ZMod (2 ^ M)) ^ M = 0 := by
    change (((2 : ℕ) : ZMod (2 ^ M)) ^ M) = 0
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have hzq : (2 : ZMod (2 ^ M)) ^ M *
      ((Classical.choose (evalAt_parityG_mul_monomial T hAdm c s M
        (parityClass_subset T c x s (parityBlockCols_subset T c x d s
          (parityBlockEquiv T c x d s l).2))
        (parityBlockBasis T c x d s k).1) : ℤ) : ZMod (2 ^ M)) = 0 := by
    rw [hbase, zero_mul]
  rw [hzq, add_zero]
  simp [hhash]

lemma parityStackEntry_cast_zmod_off (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d M : ℕ) {y : ℝ}
    (hAdm : T.Admissible x y) {s t : Fin u → ZMod 2} (hst : s ≠ t)
    (k : Fin (Hd T (parityClass T c x s) d))
    (l : Fin (Hd T (parityClass T c x t) d)) :
    (parityStackEntry T c x d M hAdm ⟨s, k⟩ ⟨t, l⟩ : ZMod (2 ^ M)) = 0 := by
  classical
  have hqzero : ((2 : ℕ) ^ M : ZMod (2 ^ M)) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have hhash : hashSig T c x (parityBlockEquiv T c x d t l).1 = t := by
    have hmem := parityBlockCols_subset T c x d t (parityBlockEquiv T c x d t l).2
    exact (mem_parityClass T c x t _).mp hmem |>.2
  have hts : t ≠ s := Ne.symm hst
  unfold parityStackEntry
  push_cast
  have hbase : (2 : ZMod (2 ^ M)) ^ M = 0 := by
    change (((2 : ℕ) : ZMod (2 ^ M)) ^ M) = 0
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have hzq : (2 : ZMod (2 ^ M)) ^ M *
      ((Classical.choose (evalAt_parityG_mul_monomial T hAdm c s M
        (parityClass_subset T c x t (parityBlockCols_subset T c x d t
          (parityBlockEquiv T c x d t l).2))
        (parityBlockBasis T c x d s k).1) : ℤ) : ZMod (2 ^ M)) = 0 := by
    rw [hbase, zero_mul]
  rw [hzq, add_zero]
  simp [hhash, hts]

end
end P312II
