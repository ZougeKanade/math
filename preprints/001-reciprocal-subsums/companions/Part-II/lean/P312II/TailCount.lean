module

public import P312II.FourierAsymptotic
public import P312II.LightBound
public import P312II.TailSplit

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000

/-- The table-exclusion hypothesis used in Proposition 2.3. -/
def NoTables (x y W : ℝ) : Prop :=
  ∀ T : ℕ, W ≤ (T : ℝ) / (128 * (x / y)) →
    (T : ℝ) / (128 * (x / y)) ≤ 5 * (x / y) →
    (T : ℝ) ≤ x ^ 2 →
    ∀ tau : TableData, tau.Admissible x y → tau.P.card = T →
      ¬ tableCstar * ((T : ℝ) / (128 * (x / y))) ≤ tableA tau

/-- If `NoTables` holds, a weight band cannot contain as many as `T` primes when
the sampling threshold is `4 / alpha ≤ T / (128 g)`. -/
lemma card_lt_threshold_of_noTables
    {x y W α R : ℝ} {T : ℕ} {s : Multiset ℕ}
    (hno : NoTables x y W)
    (hRdef : R = (T : ℝ) / (128 * (x / y)))
    (hTle : (T : ℝ) ≤ x ^ 2)
    (hWle : W ≤ R)
    (hRle : R ≤ 5 * (x / y))
    (hα0 : 0 < α)
    (hTα : 4 / α ≤ R)
    (hnum : ∀ P : Finset ℕ, P.card = T → P ⊆ s.toFinset →
      FourierNumeric P x y R T)
    (hBad : P312.Bad x s)
    (hprime : ∀ p ∈ s, p.Prime)
    (hpexp : ∀ p ∈ s, Real.exp y ≤ (p : ℝ))
    (hslo : ∀ p ∈ s, α / 2 < weight s p) :
    s.toFinset.card < T := by
  classical
  by_contra hge
  have hTge : T ≤ s.toFinset.card := le_of_not_gt hge
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hTge
  have hPprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact hprime p (Multiset.mem_toFinset.mp (hPsub hp))
  have hPexp : ∀ p ∈ P, Real.exp y ≤ (p : ℝ) := by
    intro p hp
    exact hpexp p (Multiset.mem_toFinset.mp (hPsub hp))
  have hwt : ∀ p ∈ P, 2 / R ≤ (s.count p : ℝ) / (p : ℝ) := by
    intro p hp
    have hps : p ∈ s := Multiset.mem_toFinset.mp (hPsub hp)
    have h2R : 2 / R ≤ α / 2 := by
      have hRpos : 0 < R := by
        have h4 : (0 : ℝ) < 4 / α := by positivity
        exact lt_of_lt_of_le h4 hTα
      have hmul := mul_le_mul_of_nonneg_right hTα hα0.le
      have h4le : (4 : ℝ) ≤ R * α := by
        have hc : (4 : ℝ) / α * α = 4 := div_mul_cancel₀ 4 (ne_of_gt hα0)
        rwa [hc] at hmul
      rw [div_le_iff₀ hRpos]
      nlinarith
    change 2 / R ≤ weight s p
    exact h2R.trans (le_of_lt (hslo p hps))
  have hnumP : FourierNumeric P x y R T := hnum P hPcard hPsub
  obtain ⟨tau, htauP, htauAdm, htaua⟩ :=
    exists_admissible_table_of_fourierNumeric P s x y R T hnumP hBad hPcard hTle
      hPprime hPexp hwt hRdef
  have hcard : tau.P.card = T := by rw [htauP]; exact hPcard
  have hnoT := hno T (by rw [← hRdef]; exact hWle) (by rw [← hRdef]; exact hRle) hTle
    tau htauAdm hcard
  exact hnoT (by rw [← hRdef]; exact htaua)

end
end P312II
