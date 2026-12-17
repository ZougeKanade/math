module

public import P312II.Tables
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Coprime.Lemmas

/-! Column basis and the first rank lower bound for Part II tables. -/

@[expose] public section

open scoped BigOperators Classical
set_option linter.style.haveILetI false

namespace P312II
noncomputable section

lemma evalMap_apply_apply (T : TableData) (I : Finset ℕ) (d : ℕ)
    (f : MvPolynomial.restrictTotalDegree T.Q ℚ d) (p : I) :
    evalMap T I d f p = evalAt T p.val f.1 := by
  simp [evalMap, evalAt]

@[simp] lemma evalAt_one (T : TableData) (p : ℕ) :
    evalAt T p (1 : MvPolynomial T.Q ℚ) = 1 := by
  simp [evalAt]

@[simp] lemma evalAt_X (T : TableData) (p : ℕ) (q : T.Q) :
    evalAt T p (MvPolynomial.X q) = (T.v p q.val : ℚ) := by
  simp [evalAt]

lemma evalAt_sub (T : TableData) (p : ℕ) (f g : MvPolynomial T.Q ℚ) :
    evalAt T p (f - g) = evalAt T p f - evalAt T p g := by
  simp [evalAt]

lemma Hd_le_card (T : TableData) (I : Finset ℕ) (d : ℕ) :
    Hd T I d ≤ I.card := by
  unfold Hd
  calc Module.finrank ℚ (LinearMap.range (evalMap T I d))
      ≤ Module.finrank ℚ (I → ℚ) := Submodule.finrank_le _
    _ = Fintype.card I := by simp
    _ = I.card := by simp

/-- Coordinate evaluation functionals span the whole dual of the range of the
evaluation map. They contain a basis of that dual. -/
lemma exists_basis_cols (T : TableData) (I : Finset ℕ) (d : ℕ) :
    ∃ S : Finset ℕ, S ⊆ I ∧ S.card = Hd T I d ∧
      ∀ f : MvPolynomial.restrictTotalDegree T.Q ℚ d,
        (∀ p ∈ S, evalAt T p f.1 = 0) → ∀ p ∈ I, evalAt T p f.1 = 0 := by
  classical
  let V := LinearMap.range (evalMap T I d)
  let φ : I → Module.Dual ℚ V := fun p =>
    { toFun := fun v => v.1 p
      map_add' := by intro x y; simp
      map_smul' := by intro a x; simp }
  have hker : (⨅ p : I, LinearMap.ker (φ p)) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro v hv
    apply Subtype.ext
    funext p
    have hp := (Submodule.mem_iInf _).1 hv p
    simpa [φ, LinearMap.mem_ker] using hp
  have hspan : Submodule.span ℚ (Set.range φ) = ⊤ := by
    rw [eq_top_iff]
    intro K _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := φ) (K := K)
    rw [hker]
    exact bot_le
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℚ φ
  letI : Finite κ := Finite.of_injective a ha_inj
  letI : Fintype κ := Fintype.ofFinite κ
  let S : Finset ℕ := Finset.univ.image (fun k => (a k).val)
  have hSP : S ⊆ I := by
    intro s hs
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hs
    exact (a k).2
  have hScard : S.card = Fintype.card κ := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (fun i j h => ha_inj (Subtype.ext h))]
    simp
  have hκr : Fintype.card κ = Hd T I d := by
    have h := finrank_span_eq_card ha_li
    rw [ha_span, hspan, finrank_top, Subspace.dual_finrank_eq] at h
    exact h.symm
  refine ⟨S, hSP, ?_, ?_⟩
  · rw [hScard, hκr]
  · intro f hf p hp
    let q : I := ⟨p, hp⟩
    let v : V := ⟨evalMap T I d f, LinearMap.mem_range_self _ f⟩
    have hv0 : (φ q) v = 0 := by
      have hm : (φ q) ∈ Submodule.span ℚ (Set.range (φ ∘ a)) := by
        rw [ha_span, hspan]
        exact Submodule.mem_top
      have hzero : ∀ w : Module.Dual ℚ V,
          w ∈ Submodule.span ℚ (Set.range (φ ∘ a)) → w v = 0 := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem w hw =>
            obtain ⟨k, rfl⟩ := hw
            have hks : (a k).val ∈ S := by
              dsimp [S]
              exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
            simpa [v, φ, evalMap_apply_apply] using hf (a k).val hks
        | zero => simp
        | add x y hx hy ix iy =>
            rw [LinearMap.add_apply, ix, iy, add_zero]
        | smul c x hx ix =>
            rw [LinearMap.smul_apply, ix, smul_zero]
      exact hzero (φ q) hm
    simpa [q, v, φ, evalMap_apply_apply] using hv0


/-- Lemma 3.1: a table with at least 7g columns has
a(T) ≤ 5 L x · H₁(T). -/
lemma tableA_le_five_mul_H {T : TableData} {x y : ℝ} (hAdm : T.Admissible x y)
    (hx : 1 < x) (hy : 0 < y) (hlog : Real.log 3 ≤ L x)
    (hcard : 7 * (x / y) ≤ (T.P.card : ℝ)) :
    tableA T ≤ 5 * L x * (H T 1 : ℝ) := by
  classical
  obtain ⟨S, hSP, hSrank, hSker⟩ := exists_basis_cols T T.P 1
  let U : ℕ := ⌊x ^ 4⌋₊
  let V : ℕ := ⌊Real.exp (4 * x)⌋₊
  let B : Finset ℤ := Finset.Icc (-(U : ℤ)) U
  let g : T.Q → (S → B) := fun q s =>
    ⟨T.v s.val q.val, by
      rw [Finset.mem_Icc]
      have hz := (TableData.admissible_entry hAdm (hSP s.2) q.2).2
      have habs : |T.v s.val q.val| ≤ (U : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hz
      exact abs_le.mp habs⟩
  have hginj : Function.Injective g := by
    intro q q' hq
    have hEq : ∀ s : S, T.v s.val q.val = T.v s.val q'.val := by
      intro s
      exact congrArg Subtype.val (congrFun hq s)
    let pol : MvPolynomial T.Q ℚ := MvPolynomial.X q - MvPolynomial.X q'
    have hdeg : pol ∈ MvPolynomial.restrictTotalDegree T.Q ℚ 1 := by
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    let polr : MvPolynomial.restrictTotalDegree T.Q ℚ 1 := ⟨pol, hdeg⟩
    have hzeroS : ∀ s ∈ S, evalAt T s polr.1 = 0 := by
      intro s hs
      have hEqQ : (T.v s q.val : ℚ) = (T.v s q'.val : ℚ) := by
        exact_mod_cast hEq ⟨s, hs⟩
      simp [polr, pol, evalAt_sub, hEqQ]
    have hzeroP := hSker polr hzeroS
    have hveq : ∀ p ∈ T.P, T.v p q.val = T.v p q'.val := by
      intro p hp
      have hz := hzeroP p hp
      have hzq' : (T.v p q.val : ℚ) - (T.v p q'.val : ℚ) = 0 := by
        simpa [polr, pol, evalAt_sub] using hz
      have hzq : (T.v p q.val : ℚ) = (T.v p q'.val : ℚ) := sub_eq_zero.mp hzq'
      exact_mod_cast hzq
    apply Subtype.ext
    by_contra hvalne
    have hdvd : ∀ p ∈ T.P, (p : ℤ) ∣ ((q.val : ℤ) - (q'.val : ℤ)) := by
      intro p hp
      have ha := (TableData.admissible_entry hAdm hp q.2).1
      have hb := (TableData.admissible_entry hAdm hp q'.2).1
      have hc := ha.sub hb
      have hc0 : (0 : ℤ) ≡ ((q.val : ℤ) - (q'.val : ℤ)) [ZMOD (p : ℤ)] := by
        simpa [hveq p hp] using hc
      exact Int.modEq_zero_iff_dvd.mp hc0.symm
    have hcop : (T.P : Set ℕ).Pairwise (fun a b : ℕ => IsCoprime (a : ℤ) (b : ℤ)) := by
      intro a ha b hb hab
      have hpa := TableData.admissible_prime hAdm ha
      have hpb := TableData.admissible_prime hAdm hb
      apply Nat.Coprime.isCoprime
      exact hpa.coprime_iff_not_dvd.mpr (by
        intro hdiv
        exact hab ((Nat.prime_dvd_prime_iff_eq hpa hpb).mp hdiv))
    have hprod_dvd : (∏ p ∈ T.P, (p : ℤ)) ∣ ((q.val : ℤ) - (q'.val : ℤ)) :=
      Finset.prod_dvd_of_coprime hcop hdvd
    have hneint : ((q.val : ℤ) - (q'.val : ℤ)) ≠ 0 := by omega
    have hprod_nat : ((∏ p ∈ T.P, (p : ℤ)).natAbs) = ∏ p ∈ T.P, p := by
      induction T.P using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
          simp
    have hle := Int.natAbs_le_of_dvd_ne_zero hprod_dvd hneint
    rw [hprod_nat] at hle
    have hqV : q.val ≤ V := (Nat.le_floor_iff (by positivity : 0 ≤ Real.exp (4 * x))).2
      (TableData.admissible_row hAdm q.2).2
    have hqV' : q'.val ≤ V := (Nat.le_floor_iff (by positivity : 0 ≤ Real.exp (4 * x))).2
      (TableData.admissible_row hAdm q'.2).2
    have hdiffV : ((q.val : ℤ) - (q'.val : ℤ)).natAbs ≤ V := by omega
    have hprodNatLeV : (∏ p ∈ T.P, p) ≤ V := hle.trans hdiffV
    have hVexp : (V : ℝ) ≤ Real.exp (4 * x) := Nat.floor_le (by positivity)
    have hprodRealLe : (∏ p ∈ T.P, (p : ℝ)) ≤ Real.exp (4 * x) := by
      have hcast := (Nat.cast_le.mpr hprodNatLeV).trans hVexp
      simpa using hcast
    have hyx : 7 * x ≤ y * (T.P.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hcard hy.le
      have hcancel : 7 * (x / y) * y = 7 * x := by field_simp
      nlinarith
    have hprod_ge : Real.exp (7 * x) ≤ (∏ p ∈ T.P, (p : ℝ)) := by
      calc Real.exp (7 * x) ≤ Real.exp (y * (T.P.card : ℝ)) := Real.exp_le_exp.mpr hyx
        _ = (Real.exp y) ^ T.P.card := by
          rw [mul_comm y (T.P.card : ℝ)]
          exact Real.exp_nat_mul y T.P.card
        _ = ∏ _p ∈ T.P, Real.exp y := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ T.P, (p : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            positivity
          · intro p hp
            exact TableData.admissible_col hAdm hp
    have hleexp : Real.exp (7 * x) ≤ Real.exp (4 * x) := hprod_ge.trans hprodRealLe
    have hlt : Real.exp (4 * x) < Real.exp (7 * x) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact (lt_irrefl _ (hlt.trans_le hleexp)).elim
  have hcardQ : T.Q.card ≤ (2 * U + 1) ^ S.card := by
    have h := Fintype.card_le_of_injective g hginj
    have hBcard : Fintype.card B = 2 * U + 1 := by
      rw [Fintype.card_coe]
      dsimp [B]
      rw [Int.card_Icc]
      have hz : (U : ℤ) + 1 - (-(U : ℤ)) = (2 * (U : ℤ) + 1) := by omega
      rw [hz]
      have hto : ((2 * (U : ℤ) + 1).toNat : ℤ) = (2 * U + 1 : ℕ) := by
        rw [Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      exact Nat.cast_injective hto
    rw [Fintype.card_coe, Fintype.card_fun, hBcard] at h
    simpa using h
  have hUle : (U : ℝ) ≤ x ^ 4 := Nat.floor_le (by positivity)
  have hbasepos : (0 : ℝ) < 2 * (U : ℝ) + 1 := by positivity
  have hlogbase : Real.log (2 * (U : ℝ) + 1) ≤ 5 * L x := by
    have hle3 : 2 * (U : ℝ) + 1 ≤ 3 * x ^ 4 := by
      have hx4 : (1 : ℝ) ≤ x ^ 4 := by
        have hx1 : 1 ≤ x := le_of_lt hx
        exact one_le_pow₀ hx1
      nlinarith [hUle]
    have hlelog := Real.log_le_log hbasepos hle3
    have hrhs : Real.log (3 * x ^ 4) = Real.log 3 + 4 * L x := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      simp [L]
    rw [hrhs] at hlelog
    linarith
  have hQpos : (0 : ℝ) < (T.Q.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (TableData.admissible_Q hAdm)
  calc tableA T = Real.log (T.Q.card : ℝ) := rfl
    _ ≤ Real.log (((2 * U + 1) ^ S.card : ℕ) : ℝ) := by
      apply Real.log_le_log hQpos
      exact_mod_cast hcardQ
    _ = (S.card : ℝ) * Real.log (2 * (U : ℝ) + 1) := by
      rw [Nat.cast_pow, Real.log_pow]
      simp
    _ ≤ (S.card : ℝ) * (5 * L x) := by
      apply mul_le_mul_of_nonneg_left hlogbase
      positivity
    _ = 5 * L x * (H T 1 : ℝ) := by rw [hSrank]; simp only [H]; ring

end
end P312II
