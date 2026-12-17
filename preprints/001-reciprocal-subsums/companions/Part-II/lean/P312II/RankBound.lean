module

public import P312II.RankCount

/-! Counting proof of Lemma 3.2. -/

@[expose] public section

open scoped BigOperators Classical
set_option linter.style.haveILetI false

namespace P312II
noncomputable section

/-- Casting the integer column evaluation of a monomial to `ℚ` gives its
`monoEval`. -/
lemma cast_eval_monomialInt_column (T : TableData) (p : ℕ) (s : T.Q →₀ ℕ) :
    ((MvPolynomial.eval (fun q : T.Q => T.v p q.val) (monomialInt T s) : ℤ) : ℚ) =
      monoEval T p s := by
  rw [eval_monomialInt]
  simp [monoEval]

lemma eval_intCombo_column_cast (T : TableData) {r : ℕ}
    (a : Fin r → T.Q →₀ ℕ) (b : Fin r → ℕ) (p : ℕ) :
    ((MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b) : ℤ) : ℚ) =
      ∑ k, (b k : ℚ) * monoEval T p (a k) := by
  rw [eval_intCombo_column]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [cast_eval_monomialInt_column]

/-- Equal column evaluations of an integer combination force equal coefficients
when the monomials are independent on those columns. -/
lemma eq_of_eval_intCombo_column_eq (T : TableData) {r : ℕ}
    {a : Fin r → T.Q →₀ ℕ}
    (hli : LinearIndependent ℚ (fun k => fun p : T.P => monoEval T p.val (a k)))
    {b b' : Fin r → ℕ}
    (heq : ∀ p ∈ T.P,
      MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b) =
        MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b')) :
    b = b' := by
  let c : Fin r → ℚ := fun k => (b k : ℚ) - (b' k : ℚ)
  have hzero : ∑ k, c k • (fun p : T.P => monoEval T p.val (a k)) = 0 := by
    funext p
    have hp : ((MvPolynomial.eval (fun q : T.Q => T.v p.val q.val)
        (intCombo T a b) : ℤ) : ℚ) =
        ((MvPolynomial.eval (fun q : T.Q => T.v p.val q.val)
          (intCombo T a b') : ℤ) : ℚ) := by
      exact congrArg (fun z : ℤ => (z : ℚ)) (heq p.val p.property)
    rw [eval_intCombo_column_cast, eval_intCombo_column_cast] at hp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [c]
    have hdiff : (∑ x, ((b x : ℚ) - (b' x : ℚ)) *
        monoEval T p.val (a x)) =
        (∑ k, (b k : ℚ) * monoEval T p.val (a k)) -
          ∑ k, (b' k : ℚ) * monoEval T p.val (a k) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hdiff, hp, sub_self]
  have hc0 : ∀ k, c k = 0 := by
    intro k
    exact (Fintype.linearIndependent_iff.mp hli) c hzero k
  funext k
  have hk : (b k : ℚ) = (b' k : ℚ) := sub_eq_zero.mp (hc0 k)
  exact_mod_cast hk

/-- Two integers with the same residue modulo a positive modulus and both
strictly inside the centered interval must be equal. -/
lemma int_eq_of_modEq_of_abs_lt {p : ℕ} {a b : ℤ}
    (h : a ≡ b [ZMOD p]) (_hp : 0 < p)
    (ha : |(a : ℝ)| < (p : ℝ) / 2) (hb : |(b : ℝ)| < (p : ℝ) / 2) : a = b := by
  by_contra hne
  have hdvd : (p : ℤ) ∣ b - a := h.dvd
  have hne_int : b - a ≠ 0 := by omega
  have hnat : p ≤ (b - a).natAbs := by
    have h0 := Int.natAbs_le_of_dvd_ne_zero hdvd hne_int
    simpa using h0
  have hreal : (p : ℝ) ≤ ((b - a).natAbs : ℝ) := by exact_mod_cast hnat
  have habs : ((b - a).natAbs : ℝ) = |(b : ℝ) - (a : ℝ)| := by
    have h1 : |((b - a : ℤ) : ℝ)| = ((b - a).natAbs : ℝ) := by
      simp [Int.cast_abs]
    rw [← h1]
    push_cast
    rfl
  rw [habs] at hreal
  have htri : |(b : ℝ) - (a : ℝ)| ≤ |(b : ℝ)| + |(a : ℝ)| := abs_sub _ _
  nlinarith

/-- On the coefficient box, an equality of the integer label values forces
the two coefficient vectors to be equal, because the corresponding column
values are centered and determine the rational coefficient vector. -/
lemma coeff_eq_of_label_eq (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    (hx : 1 ≤ x) {r d N : ℕ} {a : Fin r → T.Q →₀ ℕ}
    (hdeg : ∀ k, (a k).sum (fun _ e => e) ≤ d)
    (hli : LinearIndependent ℚ (fun k => fun p : T.P => monoEval T p.val (a k)))
    (hbound : ∀ p ∈ T.P,
      2 * ((r : ℝ) * (N : ℝ) * Real.exp (4 * (d : ℝ) * L x)) < (p : ℝ))
    {b b' : Fin r → ℕ} (hb : ∀ k, b k ≤ N) (hb' : ∀ k, b' k ≤ N)
    (hlabel : MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b) =
      MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b')) :
    b = b' := by
  apply eq_of_eval_intCombo_column_eq T hli
  intro p hp
  have hpkind := TableData.admissible_prime hAdm hp
  have h1 := intCombo_column_modEq_label hAdm hp a b
  have h2 := intCombo_column_modEq_label hAdm hp a b'
  have hmod : MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b) ≡
      MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b') [ZMOD p] := by
    exact h1.trans (hlabel ▸ h2.symm)
  have hbnd1 := abs_eval_intCombo_column_le T hAdm hx hdeg hb p hp
  have hbnd2 := abs_eval_intCombo_column_le T hAdm hx hdeg hb' p hp
  apply int_eq_of_modEq_of_abs_lt hmod hpkind.pos
  · exact lt_of_le_of_lt hbnd1 (by linarith [hbound p hp])
  · exact lt_of_le_of_lt hbnd2 (by linarith [hbound p hp])


lemma x_sq_eq_exp_twoL {x : ℝ} (hx : 1 ≤ x) :
    x ^ 2 = Real.exp (2 * L x) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hxexp : x = Real.exp (L x) := by
    rw [L]
    exact (Real.exp_log hx0).symm
  calc
    x ^ 2 = (Real.exp (L x)) ^ 2 := by conv_lhs => rw [hxexp]
    _ = Real.exp ((2 : ℕ) * L x) := (Real.exp_nat_mul (L x) 2).symm
    _ = Real.exp (2 * L x) := by norm_num

/-- Lemma 3.2, upper bound: in the parameter range, the rank on all columns
is at most 12 d g.  The last two hypotheses are the two numerical comparisons
used to center the residues and count the possible labels. -/
lemma Hd_le_twelve_dg (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    (hx : 1 ≤ x) (hy : 0 < y) (d : ℕ) (_hd : 1 ≤ d)
    (hexp : 2 * L x + y / 2 + 4 * x * (d : ℝ) ≤ 5 * (d : ℝ) * x)
    (hcenter : ∀ p ∈ T.P,
      2 * ((Hd T T.P d : ℝ) * (⌊Real.exp (y / 2)⌋₊ : ℝ) *
        Real.exp (4 * (d : ℝ) * L x)) < (p : ℝ))
    (hcount : Real.log (((⌊Real.exp (5 * (d : ℝ) * x)⌋₊ : ℕ) : ℝ) + 1) ≤
      6 * (d : ℝ) * x) :
    (Hd T T.P d : ℝ) ≤ 12 * (d : ℝ) * (x / y) := by
  classical
  let N := ⌊Real.exp (y / 2)⌋₊
  let E := Real.exp (5 * (d : ℝ) * x)
  obtain ⟨a, hli⟩ := exists_mono_basis T T.P d
  let ar : Fin (Hd T T.P d) → T.Q →₀ ℕ := fun k => (a k).1
  have hdeg : ∀ k, (ar k).sum (fun _ e => e) ≤ d := fun k => (a k).2
  have hrow : ∀ q ∈ T.Q, 0 ≤ q ∧ (q : ℝ) ≤ Real.exp (4 * x) :=
    fun q hq => TableData.admissible_row hAdm hq
  have hbounds : ∀ b : Fin (Hd T T.P d) → Fin (N + 1),
      0 ≤ MvPolynomial.eval (fun q : T.Q => (q.val : ℤ))
        (intCombo T ar (fun k => (b k).val)) ∧
      (MvPolynomial.eval (fun q : T.Q => (q.val : ℤ))
        (intCombo T ar (fun k => (b k).val)) : ℝ) ≤ E := by
    intro b
    have hb : ∀ k, (b k).val ≤ N := fun k => Nat.le_of_lt_succ (b k).isLt
    have h0 := eval_intCombo_label_bounds T hrow (by linarith) hdeg hb
    refine ⟨h0.1, ?_⟩
    have hrx : ((Hd T T.P d) : ℝ) ≤ x ^ 2 := by
      calc ((Hd T T.P d) : ℝ) ≤ (T.P.card : ℝ) := by exact_mod_cast Hd_le_card T T.P d
        _ ≤ x ^ 2 := TableData.admissible_cardP hAdm
    have hNle : (N : ℝ) ≤ Real.exp (y / 2) :=
      Nat.floor_le (Real.exp_pos (y / 2)).le
    calc
      (MvPolynomial.eval (fun q : T.Q => (q.val : ℤ))
        (intCombo T ar (fun k => (b k).val)) : ℝ) ≤
          ((Hd T T.P d) : ℝ) * (N : ℝ) * Real.exp (4 * x * (d : ℝ)) := h0.2
      _ ≤ (x ^ 2 * Real.exp (y / 2)) * Real.exp (4 * x * (d : ℝ)) := by
        gcongr
      _ = Real.exp (2 * L x + y / 2 + 4 * x * (d : ℝ)) := by
        rw [x_sq_eq_exp_twoL hx]
        rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ E := by
        apply Real.exp_le_exp.mpr
        nlinarith [hexp]
  let f : (Fin (Hd T T.P d) → Fin (N + 1)) → Fin (⌊E⌋₊ + 1) := fun b =>
    ⟨(MvPolynomial.eval (fun q : T.Q => (q.val : ℤ))
        (intCombo T ar (fun k => (b k).val))).toNat, by
      let z : ℤ := MvPolynomial.eval (fun q : T.Q => (q.val : ℤ))
          (intCombo T ar (fun k => (b k).val))
      have hz : 0 ≤ z ∧ (z : ℝ) ≤ E := hbounds b
      have htoNat : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hz.1)
      have hnat : ((z.toNat : ℕ) : ℝ) ≤ E := by
        rw [htoNat]
        exact hz.2
      exact Nat.lt_succ_of_le ((Nat.le_floor_iff (Real.exp_pos _).le).2 hnat)⟩
  have hfinj : Function.Injective f := by
    intro b b' hb
    have hto : (MvPolynomial.eval (fun q : T.Q => (q.val : ℤ))
        (intCombo T ar (fun k => (b k).val))).toNat =
        (MvPolynomial.eval (fun q : T.Q => (q.val : ℤ))
        (intCombo T ar (fun k => (b' k).val))).toNat :=
      congrArg Fin.val hb
    have hz1 := (hbounds b).1
    have hz2 := (hbounds b').1
    let zb : ℤ := MvPolynomial.eval (fun q : T.Q => (q.val : ℤ))
        (intCombo T ar (fun k => (b k).val))
    let zb' : ℤ := MvPolynomial.eval (fun q : T.Q => (q.val : ℤ))
        (intCombo T ar (fun k => (b' k).val))
    have hlabel : zb = zb' := by
      have h1 : (zb.toNat : ℤ) = zb := Int.toNat_of_nonneg hz1
      have h2 : (zb'.toNat : ℤ) = zb' := Int.toNat_of_nonneg hz2
      have hto' : zb.toNat = zb'.toNat := hto
      rw [← h1, ← h2, hto']
    have hval := coeff_eq_of_label_eq T hAdm hx hdeg hli (fun p hp => hcenter p hp)
      (fun k => Nat.le_of_lt_succ (b k).isLt)
      (fun k => Nat.le_of_lt_succ (b' k).isLt) hlabel
    funext k
    exact Fin.ext (congrFun hval k)
  have hcard := Fintype.card_le_of_injective f hfinj
  have hcard' : (N + 1) ^ (Hd T T.P d) ≤ ⌊E⌋₊ + 1 := by
    simpa [Fintype.card_fun] using hcard
  have hNgt : Real.exp (y / 2) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlogN : y / 2 ≤ Real.log ((N : ℝ) + 1) := by
    calc y / 2 = Real.log (Real.exp (y / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log ((N : ℝ) + 1) :=
          Real.log_le_log (Real.exp_pos _) hNgt.le
  have hlogpow : (Hd T T.P d) * (y / 2) ≤ Real.log (((N + 1 : ℕ) : ℝ) ^ (Hd T T.P d)) := by
    rw [Real.log_pow]
    have hcastN : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
    rw [hcastN]
    exact mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg (Hd T T.P d))
  have hcardR : (((N + 1 : ℕ) : ℝ) ^ (Hd T T.P d)) ≤
      ((⌊E⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard'
  have hpospow : (0 : ℝ) < (((N + 1 : ℕ) : ℝ) ^ (Hd T T.P d)) := by positivity
  have hlogmono := Real.log_le_log hpospow hcardR
  have hchain : (Hd T T.P d) * (y / 2) ≤ 6 * (d : ℝ) * x := by
    have hnat : ((N + 1 : ℕ) : ℝ) ^ (Hd T T.P d) = ((N + 1 : ℕ) ^ (Hd T T.P d) : ℕ) := by
      push_cast
      rfl
    calc (Hd T T.P d) * (y / 2) ≤ Real.log (((N + 1 : ℕ) : ℝ) ^ (Hd T T.P d)) := hlogpow
      _ = Real.log (((N + 1 : ℕ) ^ (Hd T T.P d) : ℕ) : ℝ) := by rw [hnat]
      _ ≤ Real.log ((⌊E⌋₊ + 1 : ℕ) : ℝ) := by simpa [Nat.cast_pow] using hlogmono
      _ = Real.log (((⌊E⌋₊ : ℕ) : ℝ) + 1) := by norm_num
      _ ≤ 6 * (d : ℝ) * x := hcount
  rw [show 12 * (d : ℝ) * (x / y) = (12 * (d : ℝ) * x) / y by ring]
  rw [le_div_iff₀ hy]
  nlinarith

/-- The rational evaluation vector of a linear combination of monomials lies in
the range of the degree-d evaluation map. -/
lemma sum_monoEval_mem_range (T : TableData) (I : Finset ℕ) (d : ℕ)
    {r : ℕ} {a : Fin r → T.Q →₀ ℕ}
    (hdeg : ∀ k, (a k).sum (fun _ e => e) ≤ d) (b : Fin r → ℕ) :
    (fun p : I => ∑ k, (b k : ℚ) * monoEval T p.val (a k)) ∈
      LinearMap.range (evalMap T I d) := by
  classical
  have hmem : ∀ k, (fun p : I => monoEval T p.val (a k)) ∈
      LinearMap.range (evalMap T I d) := by
    intro k
    have h := Submodule.subset_span (R := ℚ) (M := I → ℚ) (s := Set.range
      (fun s : {s : T.Q →₀ ℕ // s.sum (fun _ e => e) ≤ d} =>
        fun p : I => monoEval T p.val s.1)) ⟨⟨a k, hdeg k⟩, rfl⟩
    rwa [span_monoEval_eq_range T I d] at h
  have hsum : (∑ k, (b k : ℚ) • (fun p : I => monoEval T p.val (a k))) ∈
      LinearMap.range (evalMap T I d) := by
    refine Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hmem k))
  have heq : (fun p : I => ∑ k, (b k : ℚ) * monoEval T p.val (a k)) =
      ∑ k, (b k : ℚ) • (fun p : I => monoEval T p.val (a k)) := by
    funext p
    simp [Finset.sum_apply]
  rw [heq]
  exact hsum

lemma natAbs_prod_int_cast (I : Finset ℕ) :
    ((∏ p ∈ I, (p : ℤ)).natAbs) = ∏ p ∈ I, p := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
      rw [Finset.prod_insert hu, Finset.prod_insert hu, Int.natAbs_mul, ih]
      simp

/-- If two coefficient-box combinations have the same integer column values
on a large set of columns, then their integer label values are equal. -/
lemma intCombo_label_eq_of_column_eq_on (T : TableData) {x y : ℝ}
    (hAdm : T.Admissible x y) (hx : 0 ≤ x) {r d N : ℕ}
    {a : Fin r → T.Q →₀ ℕ}
    (hdeg : ∀ k, (a k).sum (fun _ e => e) ≤ d)
    {b b' : Fin r → ℕ} (hb : ∀ k, b k ≤ N) (hb' : ∀ k, b' k ≤ N)
    (hbound5 : (r : ℝ) * (N : ℝ) * Real.exp (4 * x * (d : ℝ)) ≤
      Real.exp (5 * x * (d : ℝ)))
    {I : Finset ℕ} (hI : I ⊆ T.P)
    (hprod : Real.exp (5 * x * (d : ℝ)) < ∏ p ∈ I, (p : ℝ))
    (hcol : ∀ p ∈ I,
      MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b) =
      MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T a b')) :
    MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b) =
      MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b') := by
  classical
  let E := Real.exp (5 * x * (d : ℝ))
  let lb : ℤ := MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b)
  let lb' : ℤ := MvPolynomial.eval (fun q : T.Q => (q.val : ℤ)) (intCombo T a b')
  have hrow : ∀ q ∈ T.Q, 0 ≤ q ∧ (q : ℝ) ≤ Real.exp (4 * x) :=
    fun q hq => TableData.admissible_row hAdm hq
  have hz1 := eval_intCombo_label_bounds T hrow hx hdeg hb
  have hz2 := eval_intCombo_label_bounds T hrow hx hdeg hb'
  have hz1lo : 0 ≤ lb := hz1.1
  have hz1hi : (lb : ℝ) ≤ E := hz1.2.trans hbound5
  have hz2lo : 0 ≤ lb' := hz2.1
  have hz2hi : (lb' : ℝ) ≤ E := hz2.2.trans hbound5
  by_contra hne
  have hdvd : ∀ p ∈ I, (p : ℤ) ∣ (lb' - lb) := by
    intro p hp
    have h1 := intCombo_column_modEq_label hAdm (hI hp) a b
    have h2 := intCombo_column_modEq_label hAdm (hI hp) a b'
    have hmod : lb ≡ lb' [ZMOD (p : ℤ)] := by
      refine h1.symm.trans ?_
      rw [hcol p hp]
      exact h2
    exact hmod.dvd
  have hcop : (I : Set ℕ).Pairwise (fun u v : ℕ => IsCoprime (u : ℤ) (v : ℤ)) := by
    intro u hu v hv huv
    have hpu := TableData.admissible_prime hAdm (hI hu)
    have hpv := TableData.admissible_prime hAdm (hI hv)
    apply Nat.Coprime.isCoprime
    exact hpu.coprime_iff_not_dvd.mpr (by
      intro hdiv
      exact huv ((Nat.prime_dvd_prime_iff_eq hpu hpv).mp hdiv))
  have hprod_dvd : (∏ p ∈ I, (p : ℤ)) ∣ (lb' - lb) :=
    Finset.prod_dvd_of_coprime hcop hdvd
  have hne_int : lb' - lb ≠ 0 := by
    intro h0
    exact hne (sub_eq_zero.mp h0).symm
  have hnat := Int.natAbs_le_of_dvd_ne_zero hprod_dvd hne_int
  have hprod_nat := natAbs_prod_int_cast I
  rw [hprod_nat] at hnat
  have hdiffabs : (((lb' - lb).natAbs : ℕ) : ℝ) = |(lb' : ℝ) - (lb : ℝ)| := by
    have h1 : |((lb' - lb : ℤ) : ℝ)| = ((lb' - lb).natAbs : ℝ) := by
      simp [Int.cast_abs]
    rw [← h1]
    push_cast
    rfl
  have hz1loR : (0 : ℝ) ≤ (lb : ℝ) := by exact_mod_cast hz1lo
  have hz2loR : (0 : ℝ) ≤ (lb' : ℝ) := by exact_mod_cast hz2lo
  have hdiffle : |(lb' : ℝ) - (lb : ℝ)| ≤ E :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hnatR : (∏ p ∈ I, p : ℝ) ≤ E := by
    have hht := (Nat.cast_le.mpr hnat).trans hdiffabs.le
    simpa using hht.trans hdiffle
  linarith [hprod]

/-- Lemma 3.2, restriction half: the degree-d rank on any sufficiently large
column subset exceeds half the rank on all columns. -/
lemma Hd_restrict_gt_half (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    (hx : 1 ≤ x) (hy : 0 < y) (d : ℕ) (hd : 1 ≤ d)
    {I : Finset ℕ} (hI : I ⊆ T.P)
    (hIcard : 7 * (d : ℝ) * (x / y) ≤ (I.card : ℝ))
    (hexp : 2 * L x + y / 2 + 4 * x * (d : ℝ) ≤ 5 * (d : ℝ) * x)
    (hcenter : ∀ p ∈ T.P,
      2 * ((Hd T T.P d : ℝ) * (⌊Real.exp (y / 2)⌋₊ : ℝ) *
        Real.exp (4 * (d : ℝ) * L x)) < (p : ℝ))
    (hlogV : Real.log (2 * (⌊Real.exp (y / 2 + 4 * (d : ℝ) * L x + 2 * L x)⌋₊ : ℝ) + 1) ≤
      (3 / 5 : ℝ) * y) :
    (Hd T T.P d : ℝ) < 2 * (Hd T I d : ℝ) := by
  classical
  let N := ⌊Real.exp (y / 2)⌋₊
  let U := ⌊Real.exp (y / 2 + 4 * (d : ℝ) * L x + 2 * L x)⌋₊
  let E := Real.exp (5 * x * (d : ℝ))
  let V := Real.exp (y / 2 + 4 * (d : ℝ) * L x + 2 * L x)
  obtain ⟨a, hli⟩ := exists_mono_basis T T.P d
  let ar : Fin (Hd T T.P d) → T.Q →₀ ℕ := fun k => (a k).1
  have hdeg : ∀ k, (ar k).sum (fun _ e => e) ≤ d := fun k => (a k).2
  obtain ⟨S, hSsub, hSrank, hSker⟩ := exists_basis_cols T I d
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hrow : ∀ q ∈ T.Q, 0 ≤ q ∧ (q : ℝ) ≤ Real.exp (4 * x) :=
    fun q hq => TableData.admissible_row hAdm hq
  have hrx : (Hd T T.P d : ℝ) ≤ x ^ 2 := by
    calc (Hd T T.P d : ℝ) ≤ (T.P.card : ℝ) := by exact_mod_cast Hd_le_card T T.P d
      _ ≤ x ^ 2 := TableData.admissible_cardP hAdm
  have hNle : (N : ℝ) ≤ Real.exp (y / 2) :=
    Nat.floor_le (Real.exp_pos (y / 2)).le
  have hbound5 : (Hd T T.P d : ℝ) * (N : ℝ) * Real.exp (4 * x * (d : ℝ)) ≤ E := by
    calc
      (Hd T T.P d : ℝ) * (N : ℝ) * Real.exp (4 * x * (d : ℝ)) ≤
          (x ^ 2 * Real.exp (y / 2)) * Real.exp (4 * x * (d : ℝ)) := by
        gcongr
      _ = Real.exp (2 * L x + y / 2 + 4 * x * (d : ℝ)) := by
        rw [x_sq_eq_exp_twoL hx]
        rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ E := by
        apply Real.exp_le_exp.mpr
        have hswap : 5 * x * (d : ℝ) = 5 * (d : ℝ) * x := by ring
        rw [hswap]
        exact hexp
  have hprod_ge : Real.exp (7 * (d : ℝ) * x) ≤ ∏ p ∈ I, (p : ℝ) := by
    have hyI : 7 * (d : ℝ) * x ≤ y * (I.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hIcard hy.le
      have hcancel : 7 * (d : ℝ) * (x / y) * y = 7 * (d : ℝ) * x := by
        field_simp
      nlinarith
    calc Real.exp (7 * (d : ℝ) * x) ≤ Real.exp (y * (I.card : ℝ)) :=
          Real.exp_le_exp.mpr hyI
      _ = (Real.exp y) ^ I.card := by
          rw [mul_comm y (I.card : ℝ)]
          exact Real.exp_nat_mul y I.card
      _ = ∏ _p ∈ I, Real.exp y := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ I, (p : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro p _hp
            positivity
          · intro p hp
            exact TableData.admissible_col hAdm (hI hp)
  have hprod5 : Real.exp (5 * x * (d : ℝ)) < ∏ p ∈ I, (p : ℝ) := by
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlt : Real.exp (5 * x * (d : ℝ)) < Real.exp (7 * (d : ℝ) * x) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact hlt.trans_le hprod_ge
  have hcol_le : ∀ (b : Fin (Hd T T.P d) → ℕ), (∀ k, b k ≤ N) → ∀ p ∈ T.P,
      |(MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T ar b) : ℝ)| ≤ V := by
    intro b hb p hp
    have h0 := abs_eval_intCombo_column_le T hAdm hx hdeg hb p hp
    calc
      |(MvPolynomial.eval (fun q : T.Q => T.v p q.val) (intCombo T ar b) : ℝ)| ≤
          (Hd T T.P d : ℝ) * (N : ℝ) * Real.exp (4 * (d : ℝ) * L x) := h0
      _ ≤ (x ^ 2 * Real.exp (y / 2)) * Real.exp (4 * (d : ℝ) * L x) := by
        gcongr
      _ = V := by
        rw [x_sq_eq_exp_twoL hx]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  let B : Finset ℤ := Finset.Icc (-(U : ℤ)) U
  let g : (Fin (Hd T T.P d) → Fin (N + 1)) → (S → B) := fun b s =>
    ⟨MvPolynomial.eval (fun q : T.Q => T.v s.val q.val)
        (intCombo T ar (fun k => (b k).val)), by
      rw [Finset.mem_Icc]
      have hb : ∀ k, (b k).val ≤ N := fun k => Nat.le_of_lt_succ (b k).isLt
      have hle := hcol_le (fun k => (b k).val) hb s.val (hI (hSsub s.property))
      have hnat : (MvPolynomial.eval (fun q : T.Q => T.v s.val q.val)
          (intCombo T ar (fun k => (b k).val))).natAbs ≤ U := by
        apply Nat.le_floor
        simpa [Int.cast_abs] using hle
      have habs : |(MvPolynomial.eval (fun q : T.Q => T.v s.val q.val)
          (intCombo T ar (fun k => (b k).val)))| ≤ (U : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hnat
      exact abs_le.mp habs⟩
  have hginj : Function.Injective g := by
    intro b b' hgb
    have hb : ∀ k, (b k).val ≤ N := fun k => Nat.le_of_lt_succ (b k).isLt
    have hb' : ∀ k, (b' k).val ≤ N := fun k => Nat.le_of_lt_succ (b' k).isLt
    have hEqS : ∀ p ∈ S,
        MvPolynomial.eval (fun q : T.Q => T.v p q.val)
          (intCombo T ar (fun k => (b k).val)) =
        MvPolynomial.eval (fun q : T.Q => T.v p q.val)
          (intCombo T ar (fun k => (b' k).val)) := by
      intro p hp
      have hh := congrFun hgb ⟨p, hp⟩
      simpa [g] using congrArg Subtype.val hh
    let vb : I → ℚ := fun p =>
      ∑ k, ((b k).val : ℚ) * monoEval T p.val (ar k)
    let vb' : I → ℚ := fun p =>
      ∑ k, ((b' k).val : ℚ) * monoEval T p.val (ar k)
    have hmem_b : vb ∈ LinearMap.range (evalMap T I d) := by
      simpa [vb] using sum_monoEval_mem_range T I d hdeg (fun k => (b k).val)
    have hmem_b' : vb' ∈ LinearMap.range (evalMap T I d) := by
      simpa [vb'] using sum_monoEval_mem_range T I d hdeg (fun k => (b' k).val)
    have hmem_diff : vb - vb' ∈ LinearMap.range (evalMap T I d) :=
      Submodule.sub_mem (LinearMap.range (evalMap T I d)) hmem_b hmem_b'
    obtain ⟨f, hf⟩ := hmem_diff
    have hzeroS : ∀ p ∈ S, evalAt T p f.1 = 0 := by
      intro p hp
      have hcast : vb ⟨p, hSsub hp⟩ = vb' ⟨p, hSsub hp⟩ := by
        have hq : (((MvPolynomial.eval (fun q : T.Q => T.v p q.val)
            (intCombo T ar (fun k => (b k).val))) : ℤ) : ℚ) =
            (((MvPolynomial.eval (fun q : T.Q => T.v p q.val)
            (intCombo T ar (fun k => (b' k).val))) : ℤ) : ℚ) := by
          rw [hEqS p hp]
        dsimp [vb, vb']
        rw [← eval_intCombo_column_cast T ar (fun k => (b k).val) p]
        rw [← eval_intCombo_column_cast T ar (fun k => (b' k).val) p]
        exact hq
      have hh := congrFun hf ⟨p, hSsub hp⟩
      rw [evalMap_apply_apply] at hh
      simp only [Pi.sub_apply] at hh
      rw [hh]
      exact sub_eq_zero.mpr hcast
    have hzeroI := hSker f hzeroS
    have hcolI : ∀ p ∈ I,
        MvPolynomial.eval (fun q : T.Q => T.v p q.val)
          (intCombo T ar (fun k => (b k).val)) =
        MvPolynomial.eval (fun q : T.Q => T.v p q.val)
          (intCombo T ar (fun k => (b' k).val)) := by
      intro p hp
      have hh := congrFun hf ⟨p, hp⟩
      rw [evalMap_apply_apply] at hh
      simp only [Pi.sub_apply] at hh
      rw [hzeroI p hp] at hh
      have hq : vb ⟨p, hp⟩ = vb' ⟨p, hp⟩ := sub_eq_zero.mp hh.symm
      dsimp [vb, vb'] at hq
      have hqcast : (((MvPolynomial.eval (fun q : T.Q => T.v p q.val)
          (intCombo T ar (fun k => (b k).val))) : ℤ) : ℚ) =
          (((MvPolynomial.eval (fun q : T.Q => T.v p q.val)
          (intCombo T ar (fun k => (b' k).val))) : ℤ) : ℚ) := by
        rw [eval_intCombo_column_cast T ar (fun k => (b k).val) p]
        rw [eval_intCombo_column_cast T ar (fun k => (b' k).val) p]
        exact hq
      exact_mod_cast hqcast
    have hlab := intCombo_label_eq_of_column_eq_on T hAdm hx0 hdeg hb hb'
      hbound5 hI hprod5 hcolI
    have hcoeff := coeff_eq_of_label_eq T hAdm hx hdeg hli
      (fun p hp => hcenter p hp) hb hb' hlab
    funext k
    exact Fin.ext (congrFun hcoeff k)
  have hcard := Fintype.card_le_of_injective g hginj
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
  have hcard' : (N + 1) ^ (Hd T T.P d) ≤ (2 * U + 1) ^ (Hd T I d) := by
    simpa [Fintype.card_fun, Fintype.card_coe, hBcard, hSrank] using hcard
  have hNgt : Real.exp (y / 2) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlogN : y / 2 ≤ Real.log ((N : ℝ) + 1) := by
    calc y / 2 = Real.log (Real.exp (y / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log ((N : ℝ) + 1) :=
          Real.log_le_log (Real.exp_pos _) hNgt.le
  have hlogpow : (Hd T T.P d) * (y / 2) ≤
      Real.log (((N + 1 : ℕ) : ℝ) ^ (Hd T T.P d)) := by
    rw [Real.log_pow]
    have hcastN : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
    rw [hcastN]
    exact mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg (Hd T T.P d))
  have hcardR : (((N + 1 : ℕ) : ℝ) ^ (Hd T T.P d)) ≤
      (((2 * U + 1 : ℕ) : ℝ) ^ (Hd T I d)) := by exact_mod_cast hcard'
  have hpospow : (0 : ℝ) < (((N + 1 : ℕ) : ℝ) ^ (Hd T T.P d)) := by positivity
  have hlogmono := Real.log_le_log hpospow hcardR
  have hlogupper : Real.log ((((2 * U + 1 : ℕ) : ℝ) ^ (Hd T I d))) =
      (Hd T I d : ℝ) * Real.log (2 * (U : ℝ) + 1) := by
    rw [Real.log_pow]
    norm_num
  have hlogchain : (Hd T T.P d : ℝ) * (y / 2) ≤
      (Hd T I d : ℝ) * ((3 / 5 : ℝ) * y) := by
    calc (Hd T T.P d : ℝ) * (y / 2)
        ≤ Real.log (((N + 1 : ℕ) : ℝ) ^ (Hd T T.P d)) := hlogpow
      _ ≤ Real.log (((2 * U + 1 : ℕ) : ℝ) ^ (Hd T I d)) := hlogmono
      _ = (Hd T I d : ℝ) * Real.log (2 * (U : ℝ) + 1) := hlogupper
      _ ≤ (Hd T I d : ℝ) * ((3 / 5 : ℝ) * y) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact hlogV
  have hIpos_nat : 0 < I.card := by
    have hpos : 0 < 7 * (d : ℝ) * (x / y) := by
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    have hreal : (0 : ℝ) < (I.card : ℝ) := lt_of_lt_of_le hpos hIcard
    exact_mod_cast hreal
  have hs_pos : 0 < Hd T I d := by
    by_contra hzero0
    have hzero : Hd T I d = 0 := Nat.eq_zero_of_not_pos hzero0
    have hScard0 : S.card = 0 := by rw [hSrank, hzero]
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard0
    let one : MvPolynomial.restrictTotalDegree T.Q ℚ d :=
      ⟨1, by
        rw [MvPolynomial.mem_restrictTotalDegree]
        simp⟩
    have hzeroS : ∀ p ∈ S, evalAt T p one.1 = 0 := by
      intro p hp
      rw [hSempty] at hp
      exact (Finset.notMem_empty p hp).elim
    obtain ⟨p, hpI⟩ := Finset.card_pos.mp hIpos_nat
    have hzp := hSker one hzeroS p hpI
    simp [one] at hzp
  have hsposR : (0 : ℝ) < (Hd T I d : ℝ) := by exact_mod_cast hs_pos
  nlinarith [hlogchain, hy]


end
end P312II
