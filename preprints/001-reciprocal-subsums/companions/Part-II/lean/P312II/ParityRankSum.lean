module

public import P312II.ParityStackMod
public import P312II.ModImageRank
public import P312II.RankLattice
public import P312II.DetSize

/-! Lemma 4.2: the sum of the parity-class ranks is bounded by twice the high-degree rank. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

lemma exists_coeffs_of_mem_modImage {r q : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {y : Fin r → ZMod q} (hy : y ∈ modImage r q A) :
    ∃ c : Fin r → ℤ, intModHom r q (A.mulVec c) = y := by
  classical
  unfold modImage at hy
  rw [AddSubgroup.mem_map] at hy
  obtain ⟨x, hx, hxe⟩ := hy
  have hxspan : x ∈ Submodule.span ℤ
      (Set.range (fun j : Fin r => fun i : Fin r => A i j)) := hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hxspan
  obtain ⟨c, hc⟩ := hxspan
  refine ⟨c, ?_⟩
  rw [← hxe]
  congr 1
  rw [← hc]
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

lemma mulVec_mem_columnLattice {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (c : Fin r → ℤ) : A.mulVec c ∈ columnLattice A := by
  classical
  unfold columnLattice
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨c, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

lemma parityStack_mulVec_cast_zmod (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d M : ℕ) {y : ℝ}
    (hAdm : T.Admissible x y) (s : Fin u → ZMod 2)
    (k : Fin (Hd T (parityClass T c x s) d))
    (z : parityIndex T c x d → ℤ) :
    (((parityStackMatrix T c x d M hAdm).mulVec z ⟨s, k⟩ : ℤ) : ZMod (2 ^ M)) =
      ∑ l : Fin (Hd T (parityClass T c x s) d),
        (parityBlockMatrix T c x d s k l : ZMod (2 ^ M)) *
          ((z ⟨s, l⟩ : ℤ) : ZMod (2 ^ M)) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  push_cast
  rw [Fintype.sum_sigma]
  simp only [parityStackMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro l _
    rw [parityStackEntry_cast_zmod_diag]
  · intro t ht hts
    apply Finset.sum_eq_zero
    intro l _
    rw [parityStackEntry_cast_zmod_off T c x d M hAdm (Ne.symm hts)]
    simp
  · intro h
    simp at h

lemma parityStackFinMatrix_mulVec (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d M : ℕ) {y : ℝ}
    (hAdm : T.Admissible x y) (z : parityIndex T c x d → ℤ)
    (I : Fin (Fintype.card (parityIndex T c x d))) :
    (parityStackFinMatrix T c x d M hAdm).mulVec
        (fun I => z ((parityFinEquiv T c x d).symm I)) I =
      (parityStackMatrix T c x d M hAdm).mulVec z
        ((parityFinEquiv T c x d).symm I) := by
  classical
  simp only [Matrix.mulVec, dotProduct, parityStackFinMatrix, Matrix.of_apply]
  let e := (parityFinEquiv T c x d).symm
  change (∑ J, parityStackMatrix T c x d M hAdm (e I) (e J) * z (e J)) = _
  rw [← Equiv.sum_comp e]


lemma mulVec_cast_zmod {r M : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (c : Fin r → ℤ) (k : Fin r) :
    (((A.mulVec c) k : ℤ) : ZMod (2 ^ M)) =
      ∑ l, (A k l : ZMod (2 ^ M)) * ((c l : ℤ) : ZMod (2 ^ M)) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  push_cast
  rfl

lemma parityStack_modImage_card_lower (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d M : ℕ) {y : ℝ}
    (hAdm : T.Admissible x y) (hx : 1 ≤ x) (hL : 1 ≤ Real.log x)
    (hd : 1 ≤ d) (hM : 100 * (d : ℝ) * Real.log x ≤ (M : ℝ)) :
    (2 ^ M) ^ Fintype.card (parityIndex T c x d) ≤
      (Nat.card (modImage (Fintype.card (parityIndex T c x d)) (2 ^ M)
        (parityStackFinMatrix T c x d M hAdm))) ^ 2 := by
  classical
  let q : ℕ := 2 ^ M
  let κ := parityIndex T c x d
  let e := parityFinEquiv T c x d
  let R := Fintype.card κ
  let G := parityStackFinMatrix T c x d M hAdm
  let Y : (Fin u → ZMod 2) → Type :=
    fun s => modImage (Hd T (parityClass T c x s) d) q
      (parityBlockMatrix T c x d s)
  let coeff : ∀ s, Y s → (Fin (Hd T (parityClass T c x s) d) → ℤ) :=
    fun s ys => Classical.choose
      (exists_coeffs_of_mem_modImage (parityBlockMatrix T c x d s) ys.2)
  have hcoeff : ∀ s (ys : Y s),
      intModHom (Hd T (parityClass T c x s) d) q
        ((parityBlockMatrix T c x d s).mulVec (coeff s ys)) = ys.1 := by
    intro s ys
    exact Classical.choose_spec
      (exists_coeffs_of_mem_modImage (parityBlockMatrix T c x d s) ys.2)
  let F : (∀ s, Y s) → modImage R q G := fun ys =>
    ⟨fun I => (ys (e.symm I).1).1 (e.symm I).2, by
      let cf : κ → ℤ := fun i => coeff i.1 (ys i.1) i.2
      rw [modImage, AddSubgroup.mem_map]
      refine ⟨G.mulVec (fun I : Fin R => cf (e.symm I)), ?_, ?_⟩
      · exact mulVec_mem_columnLattice G _
      · funext I
        let i : κ := e.symm I
        have hre := parityStackFinMatrix_mulVec T c x d M hAdm cf I
        have hblk := parityStack_mulVec_cast_zmod T c x d M hAdm i.1 i.2 cf
        change (((G.mulVec (fun I => cf (e.symm I))) I : ℤ) : ZMod q) =
          (ys i.1).1 i.2
        rw [hre, hblk]
        have hk := congrFun (hcoeff i.1 (ys i.1)) i.2
        have hcast := mulVec_cast_zmod (M := M)
          (parityBlockMatrix T c x d i.1) (coeff i.1 (ys i.1)) i.2
        change (∑ l, (parityBlockMatrix T c x d i.1 i.2 l : ZMod q) *
          ((coeff i.1 (ys i.1) l : ℤ) : ZMod q)) = (ys i.1).1 i.2
        rw [← hcast]
        exact hk⟩
  have hF : Function.Injective F := by
    intro ys zs h
    funext s
    apply Subtype.ext
    funext k
    have hh := congrFun (congrArg Subtype.val h) (e ⟨s, k⟩)
    simp only [F] at hh
    have hsym : e.symm (e ⟨s, k⟩) = ⟨s, k⟩ := Equiv.symm_apply_apply e ⟨s, k⟩
    rw [hsym] at hh
    exact hh
  have hle : Nat.card (∀ s, Y s) ≤ Nat.card (modImage R q G) :=
    Nat.card_le_card_of_injective F hF
  have hle2 : (Nat.card (∀ s, Y s)) ^ 2 ≤
      (Nat.card (modImage R q G)) ^ 2 := Nat.pow_le_pow_left hle 2
  have hpi : Nat.card (∀ s, Y s) = ∏ s, Nat.card (Y s) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro s hs
    rw [Nat.card_eq_fintype_card]
  have hlocs : ∀ s, q ^ Hd T (parityClass T c x s) d ≤
      (Nat.card (Y s)) ^ 2 := by
    intro s
    let r := Hd T (parityClass T c x s) d
    let A := parityBlockMatrix T c x d s
    have hdet : A.det ≠ 0 := parityBlockMatrix_det_ne_zero T c x d s
    by_cases hr : r = 0
    · have hpos : 0 < Nat.card (Y s) := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr
          ⟨⟨0, (modImage (Hd T (parityClass T c x s) d) q
            (parityBlockMatrix T c x d s)).zero_mem⟩⟩
      change q ^ r ≤ (Nat.card (Y s)) ^ 2
      rw [hr]
      simp only [pow_zero]
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.ne_of_gt hpos))
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
      have hrleNat : r ≤ T.P.card := (Hd_le_card T _ d).trans
        (parityClass_card_le T c x s)
      have hrleR : (r : ℝ) ≤ (T.P.card : ℝ) := by exact_mod_cast hrleNat
      have hrle : (r : ℝ) ≤ x ^ 2 := hrleR.trans hAdm.2.2.1
      have hDpos : 0 < A.det.natAbs := Int.natAbs_pos.mpr hdet
      have hDle := parityBlockMatrix_det_natAbs_le T c x d s hAdm
      have hlt := det_block_sq_lt_two_pow hx hL hd hrpos hrle hM
        A.det.natAbs hDpos hDle
      have h := modImage_card_sq_ge_two_pow A hdet hlt
      simpa [q, r, A] using h
  have hprod : (∏ s, q ^ Hd T (parityClass T c x s) d) ≤
      (∏ s, Nat.card (Y s)) ^ 2 := by
    calc ∏ s, q ^ Hd T (parityClass T c x s) d
        ≤ ∏ s, (Nat.card (Y s)) ^ 2 := Finset.prod_le_prod (fun s _ => hlocs s)
      _ = (∏ s, Nat.card (Y s)) ^ 2 := by rw [Finset.prod_pow]
  have hqR : (∏ s, q ^ Hd T (parityClass T c x s) d) = q ^ R := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simp [R, κ]
  have hcalc : q ^ R ≤ (Nat.card (modImage R q G)) ^ 2 := by
    calc q ^ R = ∏ s, q ^ Hd T (parityClass T c x s) d := hqR.symm
      _ ≤ (∏ s, Nat.card (Y s)) ^ 2 := hprod
      _ = (Nat.card (∀ s, Y s)) ^ 2 := by rw [hpi]
      _ ≤ (Nat.card (modImage R q G)) ^ 2 := hle2
  simpa [q, R, κ, G] using hcalc


noncomputable def parityColumn (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d : ℕ)
    (I : Fin (Fintype.card (parityIndex T c x d))) : T.P :=
  let i := (parityFinEquiv T c x d).symm I
  ⟨(parityBlockEquiv T c x d i.1 i.2).1,
    parityClass_subset T c x i.1
      (parityBlockCols_subset T c x d i.1
        (parityBlockEquiv T c x d i.1 i.2).2)⟩

lemma parityColumn_val (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d : ℕ)
    (I : Fin (Fintype.card (parityIndex T c x d))) :
    (parityColumn T c x d I).1 =
      (parityBlockEquiv T c x d
        ((parityFinEquiv T c x d).symm I).1
        ((parityFinEquiv T c x d).symm I).2).1 := rfl

lemma parityStackFinMatrix_rank_le (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d M D : ℕ) {y : ℝ}
    (hAdm : T.Admissible x y) (hMu : 0 < 2 * (M + u))
    (hDdeg : d + 2 * (M + u) ≤ D) :
    ((parityStackFinMatrix T c x d M hAdm).map (Int.cast : ℤ → ℚ)).rank ≤
      Hd T T.P D := by
  classical
  let e := parityFinEquiv T c x d
  let R := Fintype.card (parityIndex T c x d)
  let G := parityStackFinMatrix T c x d M hAdm
  let B : Matrix (Fin R) (Fin R) ℚ := G.map (Int.cast : ℤ → ℚ)
  let rho : (T.P → ℚ) →ₗ[ℚ] (Fin R → ℚ) :=
    { toFun := fun f I => f (parityColumn T c x d I)
      map_add' := by intro f g; rfl
      map_smul' := by intro a f; rfl }
  let ψ : MvPolynomial.restrictTotalDegree T.Q ℚ D →ₗ[ℚ] (Fin R → ℚ) :=
    rho.comp (evalMap T T.P D)
  have hrow : ∀ i : Fin R, B.row i ∈ LinearMap.range ψ := by
    intro i
    let a := e.symm i
    let mon := (parityBlockBasis T c x d a.1 a.2).1
    let F0 : MvPolynomial T.Q ℚ :=
      parityG T c x a.1 M * MvPolynomial.monomial mon 1
    have hdeg : F0.totalDegree ≤ D := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_parityG_lt T c x a.1 M hMu
      have h2 : (MvPolynomial.monomial mon (1 : ℚ)).totalDegree ≤ d :=
        (MvPolynomial.totalDegree_monomial_le _ _).trans
          (parityBlockBasis T c x d a.1 a.2).2
      omega
    let F : MvPolynomial.restrictTotalDegree T.Q ℚ D :=
      ⟨F0, (MvPolynomial.mem_restrictTotalDegree (p := F0) (m := D)).mpr hdeg⟩
    refine ⟨F, ?_⟩
    funext J
    change evalMap T T.P D F (parityColumn T c x d J) = B i J
    rw [evalMap_apply_apply]
    have hcast := parityStackEntry_cast T c x d M hAdm a (e.symm J)
    simp only [B, G, parityStackFinMatrix, Matrix.map_apply, Matrix.of_apply]
    change evalAt T (parityColumn T c x d J).1 F0 =
      (parityStackEntry T c x d M hAdm a (e.symm J) : ℚ)
    rw [hcast]
    rfl
  have hspan : Submodule.span ℚ (Set.range B.row) ≤ LinearMap.range ψ :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hrow i)
  have hrange : LinearMap.range ψ =
      (LinearMap.range (evalMap T T.P D)).map rho := by
    change LinearMap.range (rho.comp (evalMap T T.P D)) = _
    rw [LinearMap.range_comp]
  have hfinψ : Module.finrank ℚ (LinearMap.range ψ) ≤ Hd T T.P D := by
    have hmap := Submodule.finrank_map_le rho (LinearMap.range (evalMap T T.P D))
    calc Module.finrank ℚ (LinearMap.range ψ)
        = Module.finrank ℚ ((LinearMap.range (evalMap T T.P D)).map rho) := by rw [hrange]
      _ ≤ Module.finrank ℚ (LinearMap.range (evalMap T T.P D)) := hmap
      _ = Hd T T.P D := rfl
  have hmain : B.rank ≤ Hd T T.P D := by
    rw [Matrix.rank_eq_finrank_span_row B]
    exact (Submodule.finrank_mono hspan).trans hfinψ
  simpa [B, G, R] using hmain


lemma parityStack_modImage_card_upper (T : TableData) {u : ℕ}
    (c : Fin u → T.Q → ZMod 2) (x : ℝ) (d M D : ℕ) {y : ℝ}
    (hAdm : T.Admissible x y) (hMu : 0 < 2 * (M + u))
    (hDdeg : d + 2 * (M + u) ≤ D) :
    Nat.card (modImage (Fintype.card (parityIndex T c x d)) (2 ^ M)
      (parityStackFinMatrix T c x d M hAdm)) ≤
      (2 ^ M) ^ Hd T T.P D := by
  classical
  let R := Fintype.card (parityIndex T c x d)
  let G := parityStackFinMatrix T c x d M hAdm
  let B : Matrix (Fin R) (Fin R) ℚ := G.map (Int.cast : ℤ → ℚ)
  have hq : 0 < 2 ^ M := by positivity
  have h1 := modImage_card_le_finrank (columnLattice G) (2 ^ M) hq
  have h2 : Module.finrank ℤ (columnLattice G) ≤ B.rank :=
    finrank_columnLattice_le_matrix_rank G
  have h3 : B.rank ≤ Hd T T.P D :=
    parityStackFinMatrix_rank_le T c x d M D hAdm hMu hDdeg
  have hpow : (2 ^ M) ^ Module.finrank ℤ (columnLattice G) ≤
      (2 ^ M) ^ Hd T T.P D := Nat.pow_le_pow_right hq (h2.trans h3)
  exact h1.trans (by simpa [R, G] using hpow)

lemma sum_Hd_parityClass_le (T : TableData) {x y : ℝ}
    (hAdm : T.Admissible x y) (hx : 1 ≤ x) (hL : 1 ≤ Real.log x)
    (d M D u : ℕ) (hd : 1 ≤ d)
    (hM : 100 * (d : ℝ) * Real.log x ≤ (M : ℝ))
    (hMu : 0 < 2 * (M + u)) (hDdeg : d + 2 * (M + u) ≤ D)
    (c : Fin u → T.Q → ZMod 2) :
    (∑ s : Fin u → ZMod 2, Hd T (parityClass T c x s) d) ≤
      2 * Hd T T.P D := by
  classical
  let R := Fintype.card (parityIndex T c x d)
  let G := parityStackFinMatrix T c x d M hAdm
  let q := 2 ^ M
  have hlo : q ^ R ≤ (Nat.card (modImage R q G)) ^ 2 :=
    parityStack_modImage_card_lower T c x d M hAdm hx hL hd hM
  have hhi : Nat.card (modImage R q G) ≤ q ^ Hd T T.P D :=
    parityStack_modImage_card_upper T c x d M D hAdm hMu hDdeg
  have hcard2 : (Nat.card (modImage R q G)) ^ 2 ≤ (q ^ Hd T T.P D) ^ 2 :=
    Nat.pow_le_pow_left hhi 2
  have hle' : q ^ R ≤ q ^ (Hd T T.P D * 2) := by
    calc q ^ R ≤ (Nat.card (modImage R q G)) ^ 2 := hlo
      _ ≤ (q ^ Hd T T.P D) ^ 2 := hcard2
      _ = q ^ (Hd T T.P D * 2) := by rw [← pow_mul]
  have hle : q ^ R ≤ q ^ (2 * Hd T T.P D) := by
    simpa [Nat.mul_comm] using hle'
  have hMpos : 0 < M := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hr1 : 0 ≤ (d : ℝ) - 1 := by linarith
    have hr2 : 0 ≤ Real.log x - 1 := by linarith
    have hprod : (1 : ℝ) ≤ (d : ℝ) * Real.log x := by
      nlinarith [mul_nonneg hr1 hr2]
    have h100 : (100 : ℝ) ≤ 100 * ((d : ℝ) * Real.log x) := by
      have hmul := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 100 by norm_num)
      linarith
    have hMr : (0 : ℝ) < (M : ℝ) := by nlinarith [h100, hM]
    exact_mod_cast hMr
  have hqgt : 1 < q := by
    have hpow : (2 : ℕ) ^ 1 ≤ 2 ^ M :=
      Nat.pow_le_pow_right (by norm_num) hMpos
    simpa [q] using (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2 ^ 1) hpow)
  have hRle : R ≤ 2 * Hd T T.P D :=
    (Nat.pow_le_pow_iff_right hqgt).mp hle
  have hRsum : R = ∑ s : Fin u → ZMod 2, Hd T (parityClass T c x s) d := by
    dsimp only [R, parityIndex]
    rw [Fintype.card_sigma]
    simp
  rw [hRsum] at hRle
  exact hRle

end
end P312II
