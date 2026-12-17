module

public import P312II.RankBound

/-! A table whose columns are constant on the rows has fewer than 7g columns. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section

lemma card_lt_of_constant_columns (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    (hx : 1 ≤ x) (hy : 0 < y) (hQ2 : 1 < T.Q.card)
    (hconst : ∀ p ∈ T.P, ∀ q ∈ T.Q, ∀ q' ∈ T.Q, T.v p q = T.v p q')
    (hcard : 7 * (x / y) ≤ (T.P.card : ℝ)) : False := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hQ2
  have hva : ∀ p ∈ T.P, T.v p a = T.v p b := fun p hp => hconst p hp a ha b hb
  have hdvd : ∀ p ∈ T.P, (p : ℤ) ∣ ((b : ℤ) - a) := by
    intro p hp
    have h1 := (TableData.admissible_entry hAdm hp ha).1
    have h2 := (TableData.admissible_entry hAdm hp hb).1
    have hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (p : ℤ)] := by
      have hv := hva p hp
      have h2' : T.v p a ≡ (b : ℤ) [ZMOD (p : ℤ)] := by rw [hv]; exact h2
      exact h1.symm.trans h2'
    exact hmod.dvd
  have hcop : (T.P : Set ℕ).Pairwise (fun u v : ℕ => IsCoprime (u : ℤ) (v : ℤ)) := by
    intro u hu v hv huv
    have hpu := TableData.admissible_prime hAdm hu
    have hpv := TableData.admissible_prime hAdm hv
    apply Nat.Coprime.isCoprime
    exact hpu.coprime_iff_not_dvd.mpr (by
      intro hdiv
      exact huv ((Nat.prime_dvd_prime_iff_eq hpu hpv).mp hdiv))
  have hprod_dvd : (∏ p ∈ T.P, (p : ℤ)) ∣ ((b : ℤ) - a) :=
    Finset.prod_dvd_of_coprime hcop hdvd
  have hne_int : (b : ℤ) - a ≠ 0 := by
    intro h0
    exact hab (Int.ofNat.inj (sub_eq_zero.mp h0).symm)
  have hnat := Int.natAbs_le_of_dvd_ne_zero hprod_dvd hne_int
  have hprod_nat := natAbs_prod_int_cast T.P
  rw [hprod_nat] at hnat
  have hdiffabs : ((((b : ℤ) - a).natAbs : ℕ) : ℝ) = |(b : ℝ) - a| := by
    have h1 : |(((b : ℤ) - a : ℤ) : ℝ)| = (((b : ℤ) - a).natAbs : ℝ) := by
      simp [Int.cast_abs]
    rw [← h1]
    push_cast
    rfl
  have habr := TableData.admissible_row hAdm ha
  have hbbr := TableData.admissible_row hAdm hb
  have hdiffle : |(b : ℝ) - a| ≤ Real.exp (4 * x) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hnatR : (∏ p ∈ T.P, p : ℝ) ≤ Real.exp (4 * x) := by
    have hht := (Nat.cast_le.mpr hnat).trans hdiffabs.le
    simpa using hht.trans hdiffle
  have hprod_ge : Real.exp (7 * x) ≤ ∏ p ∈ T.P, (p : ℝ) := by
    have hyI : 7 * x ≤ y * (T.P.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hcard hy.le
      have hcancel : 7 * (x / y) * y = 7 * x := by field_simp
      nlinarith
    calc Real.exp (7 * x) ≤ Real.exp (y * (T.P.card : ℝ)) := Real.exp_le_exp.mpr hyI
      _ = (Real.exp y) ^ T.P.card := by
          rw [mul_comm y (T.P.card : ℝ)]
          exact Real.exp_nat_mul y T.P.card
      _ = ∏ _p ∈ T.P, Real.exp y := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ T.P, (p : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro p _hp
            positivity
          · intro p hp
            exact TableData.admissible_col hAdm hp
  have hlt : Real.exp (4 * x) < Real.exp (7 * x) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  linarith

end
end P312II
