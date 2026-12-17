module

public import P312II.ParityEval
public import P312II.ParityHash
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

lemma exists_hash_separating (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    {u : ℕ} (hu : 4 * (x ^ 2) ^ 2 < (2 : ℝ) ^ u) :
    ∃ c : Fin u → T.Q → ZMod 2,
      ∀ p ∈ T.P, ∀ p' ∈ T.P,
        (hashSig T c x p = hashSig T c x p' ↔ parityVec T p = parityVec T p') := by
  classical
  let S : Finset (T.Q → ZMod 2) := T.P.image (parityVec T)
  have hScard : (S.card : ℝ) ≤ x ^ 2 := by
    have hcard : S.card ≤ T.P.card := Finset.card_image_le
    have hle : (S.card : ℝ) ≤ (T.P.card : ℝ) := by exact_mod_cast hcard
    exact hle.trans hAdm.2.2.1
  have hSreal : 4 * (S.card : ℝ) ^ 2 < (2 : ℝ) ^ u := by
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hc : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg ((S.card : ℝ) - x ^ 2), hScard, hx2, hc, hu]
  have hSNat : 4 * S.card ^ 2 < 2 ^ u := by exact_mod_cast hSreal
  obtain ⟨c, hc⟩ := exists_dot2_separating (Q := T.Q) S u hSNat
  refine ⟨c, ?_⟩
  intro p hp p' hp'
  constructor
  · intro h
    apply hc (parityVec T p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      (parityVec T p') (Finset.mem_image.mpr ⟨p', hp', rfl⟩)
    intro i
    have hi := congrFun h i
    rw [hashSig_eq_dot2 T c x i p, hashSig_eq_dot2 T c x i p'] at hi
    exact hi
  · intro h
    funext i
    rw [hashSig_eq_dot2 T c x i p, hashSig_eq_dot2 T c x i p', h]

lemma exists_int_monoEval (T : TableData) (p : ℕ) (a : T.Q →₀ ℕ) :
    ∃ z : ℤ, monoEval T p a = (z : ℚ) := by
  exact ⟨_, (cast_eval_monomialInt_column T p a).symm⟩

lemma evalAt_parityG_exists_int (T : TableData) {x y : ℝ}
    (hAdm : T.Admissible x y) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (s : Fin u → ZMod 2) (M : ℕ) {p : ℕ} (hp : p ∈ T.P) :
    ∃ z : ℤ, evalAt T p (parityG T c x s M) = (z : ℚ) := by
  obtain ⟨z, hz⟩ := evalAt_parityG_mod T hAdm c s M hp
  refine ⟨(if hashSig T c x p = s then (1 : ℤ) else 0) + (2 : ℤ) ^ M * z, ?_⟩
  rw [hz]
  split_ifs <;> push_cast <;> ring

lemma evalAt_parityG_mul_monomial (T : TableData) {x y : ℝ}
    (hAdm : T.Admissible x y) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (s : Fin u → ZMod 2) (M : ℕ) {p : ℕ} (hp : p ∈ T.P) (a : T.Q →₀ ℕ) :
    ∃ z : ℤ, evalAt T p (parityG T c x s M * MvPolynomial.monomial a 1) =
      (if hashSig T c x p = s then monoEval T p a else 0) + (2 : ℚ) ^ M * (z : ℚ) := by
  obtain ⟨zg, hzg⟩ := evalAt_parityG_mod T hAdm c s M hp
  obtain ⟨zm, hzm⟩ := exists_int_monoEval T p a
  refine ⟨zg * zm, ?_⟩
  have hmul : evalAt T p (parityG T c x s M * MvPolynomial.monomial a 1) =
      evalAt T p (parityG T c x s M) * evalAt T p (MvPolynomial.monomial a 1) := by
    simp [evalAt]
  rw [hmul, hzg, evalAt_monomial, hzm]
  split_ifs <;> push_cast <;> ring

end

end P312II
