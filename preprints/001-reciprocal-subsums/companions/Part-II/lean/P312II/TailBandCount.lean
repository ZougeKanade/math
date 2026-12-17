module

public import P312II.TailHeavy

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable def fourierThreshold : ℝ := Classical.choose exists_fourierNumeric

lemma fourierThreshold_spec :
    ∀ x : ℝ, fourierThreshold ≤ x → ∀ y R : ℝ, ∀ P : Finset ℕ, ∀ T : ℕ,
      (L x) ^ 2 ≤ y → y ≤ Real.sqrt x →
      P.card = T → (T : ℝ) ≤ x ^ 2 →
      R = (T : ℝ) / (128 * (x / y)) →
      tableR0 ≤ R → R ≤ 5 * (x / y) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Real.exp y ≤ (p : ℝ)) →
      FourierNumeric P x y R T := by
  unfold fourierThreshold
  exact Classical.choose_spec exists_fourierNumeric

lemma tailBand_card_lt {x y W : ℝ} {M : Multiset ℕ} {g : ℝ} {i : ℕ}
    (hno : NoTables x y W)
    (hx1000 : 1000 ≤ x) (hLX : 1000 ≤ L x)
    (hyL : (L x) ^ 2 ≤ y) (hyS : y ≤ Real.sqrt x)
    (hgx : g = x / y) (hg : 1 < g)
    (hWg : W ≤ g) (hWtab : tableR0 ≤ W)
    (hF : fourierThreshold ≤ x)
    (hi1 : 1 ≤ i) (hiK : i ≤ tailK g)
    (hB : P312.Bad x M)
    (hprime : ∀ p ∈ M, p.Prime) (hpexp : ∀ p ∈ M, Real.exp y ≤ (p : ℝ)) :
    (tailBand M g i).toFinset.card < tailT g W (tailAlpha g i) := by
  subst g
  have hgpos : 0 < x / y := by linarith
  let α : ℝ := tailAlpha (x / y) i
  let T : ℕ := tailT (x / y) W α
  let R : ℝ := (T : ℝ) / (128 * (x / y))
  have hαpos : 0 < α := tailAlpha_pos hgpos i
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le i))
  have hLxpos : 0 < L x := by linarith
  have hypos : 0 < y := lt_of_lt_of_le (pow_pos hLxpos 2) hyL
  have hmulα : (x / y) * α = (2 : ℝ) ^ i := by
    dsimp [α]
    unfold tailAlpha
    field_simp [hgpos.ne', hypos.ne']
  have hαinv : 1 / α ≤ x / y := by
    rw [div_le_iff₀ hαpos]
    rw [hmulα]
    exact hpow1
  have hW0 : 0 ≤ W := (le_of_lt tableR0_pos).trans hWtab
  have hprops := tailT_props (g := x / y) (W := W) (α := α) hg.le hW0 hWg hαpos hαinv
  have hTle : (T : ℝ) ≤ x ^ 2 :=
    tailT_le_xsq (x := x) (y := y) (W := W) (α := α) hx1000 hLX hyL hyS hWg hαpos hαinv
  have hBandSub : (tailBand M (x / y) i).toFinset ⊆ M.toFinset := by
    intro p hp
    rw [Multiset.mem_toFinset] at hp ⊢
    unfold tailBand at hp
    exact (Multiset.mem_filter.mp hp).1
  have hband_mem : ∀ {p : ℕ}, p ∈ (tailBand M (x / y) i).toFinset → p ∈ M :=
    fun {p} hp => Multiset.mem_toFinset.mp (hBandSub hp)
  have hBband : P312.Bad x (tailBand M (x / y) i) :=
    P312.Bad.sub hB (Multiset.filter_le _ _)
  have hprimeband : ∀ p ∈ tailBand M (x / y) i, p.Prime := by
    intro p hp
    exact hprime p (hband_mem (Multiset.mem_toFinset.mpr hp))
  have hpexpband : ∀ p ∈ tailBand M (x / y) i, Real.exp y ≤ (p : ℝ) := by
    intro p hp
    exact hpexp p (hband_mem (Multiset.mem_toFinset.mpr hp))
  have hslo : ∀ p ∈ tailBand M (x / y) i, α / 2 < weight (tailBand M (x / y) i) p := by
    intro p hp
    have hp' : p ∈ M.filter (fun q => tailAlpha (x / y) i / 2 < weight M q ∧
        weight M q ≤ tailAlpha (x / y) i) := by simpa [tailBand] using hp
    have hw : weight (tailBand M (x / y) i) p = weight M p := by
      change weight (M.filter (fun q => tailAlpha (x / y) i / 2 < weight M q ∧
        weight M q ≤ tailAlpha (x / y) i)) p = weight M p
      exact weight_filter_eq hp'
    rw [hw]
    exact (Multiset.mem_filter.mp hp').2.1
  have hnum : ∀ P : Finset ℕ, P.card = T → P ⊆ (tailBand M (x / y) i).toFinset →
      FourierNumeric P x y R T := by
    intro P hPcard hPsub
    have hPprime : ∀ p ∈ P, p.Prime := fun p hp => hprime p (hband_mem (hPsub hp))
    have hPexp : ∀ p ∈ P, Real.exp y ≤ (p : ℝ) := fun p hp => hpexp p (hband_mem (hPsub hp))
    exact fourierThreshold_spec x hF y R P T hyL hyS hPcard hTle rfl
      (hWtab.trans hprops.1) hprops.2.2 hPprime hPexp
  exact card_lt_threshold_of_noTables (x := x) (y := y) (W := W) (α := α) (R := R)
    (T := T) (s := tailBand M (x / y) i) hno rfl hTle hprops.1 hprops.2.2 hαpos
    hprops.2.1 hnum hBband hprimeband hpexpband hslo

end
end P312II
