module

public import P312II.HeavyBound
public import P312II.LightBound

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

lemma mass_filter_add_filter_not (s : Multiset ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    P312.mass s = P312.mass (s.filter Q) + P312.mass (s.filter (fun p => ¬ Q p)) := by
  classical
  rw [P312.mass_eq_count_sum, P312.mass_eq_count_sum, P312.mass_eq_count_sum]
  rw [Multiset.toFinset_filter, Multiset.toFinset_filter]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  by_cases h : Q p
  · rw [ite_eq_left h, ite_eq_right (by intro hn; exact hn h)]
    have hc : Multiset.count p (s.filter Q) = s.count p :=
      Multiset.count_filter_of_pos (p := Q) (s := s) (a := p) h
    simp only [hc, add_zero]
  · rw [ite_eq_right h, ite_eq_left h]
    have hc : Multiset.count p (s.filter (fun q => ¬ Q q)) = s.count p :=
      Multiset.count_filter_of_pos (p := fun q => ¬ Q q) (s := s) (a := p) h
    simp only [hc, zero_add]

lemma tailPred_exp_le {y : ℝ} {p : ℕ} (h : tailPred y p) :
    Real.exp y ≤ (p : ℝ) := by
  have hle := Real.exp_le_exp.mpr h.2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast h.1.pos
  simpa [Real.exp_log hp0] using hle

theorem tailMass_le_of_noTables {D x y W : ℝ}
    (hD : 0 < D) (hx1000 : 1000 ≤ x) (hLX : 1000 ≤ L x)
    (hyL : (L x) ^ 2 ≤ y) (hyS : y ≤ Real.sqrt x)
    (hWg : W ≤ x / y) (hWtab : tableR0 ≤ W) (hF : fourierThreshold ≤ x)
    (hi : P312.IntervalEstimate D x) (hno : NoTables x y W)
    {A : Multiset ℕ} (hB : P312.Bad x A) :
    tailMass A y ≤ 100 * (D + 1) ^ 2 * x + 2048 * (x / y) * W + 1024 * x + 5 := by
  classical
  let g : ℝ := x / y
  change tailMass A y ≤ 100 * (D + 1) ^ 2 * x + 2048 * g * W + 1024 * x + 5
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L x := by linarith
  have hypos : 0 < y := lt_of_lt_of_le (pow_pos hLpos 2) hyL
  have hy1 : 1 ≤ y := by nlinarith [hLX, hyL]
  have hx1 : 1 ≤ x := by linarith
  have hgpos : 0 < g := by dsimp [g]; positivity
  have hlogy_le : Real.log y ≤ L x / 2 := by
    have h := Real.log_le_log hypos hyS
    rw [Real.log_sqrt hxpos.le] at h
    simpa [L] using h
  have hlogg : 2 ≤ Real.log g := by
    have hcalc : Real.log g = L x - Real.log y := by
      dsimp [g, L]
      exact Real.log_div hxpos.ne' hypos.ne'
    linarith [hLX, hlogy_le]
  have hg1 : 1 < g := by
    by_contra hnot
    have hle : g ≤ 1 := le_of_not_gt hnot
    have h := Real.log_le_log hgpos hle
    rw [Real.log_one] at h
    linarith
  let s0 : Multiset ℕ := A.filter (tailPred y)
  let sLow : Multiset ℕ := s0.filter (fun p => (p : ℝ) < Real.exp x)
  let sHigh : Multiset ℕ := s0.filter (fun p => ¬ (p : ℝ) < Real.exp x)
  let sL : Multiset ℕ := sLow.filter (fun p => weight sLow p ≤ 1 / g)
  let sH : Multiset ℕ := sLow.filter (fun p => ¬ weight sLow p ≤ 1 / g)
  have hB0 : P312.Bad x s0 := P312.Bad.sub hB (Multiset.filter_le _ _)
  have hBLow : P312.Bad x sLow := P312.Bad.sub hB0 (Multiset.filter_le _ _)
  have hBL : P312.Bad x sL := P312.Bad.sub hBLow (Multiset.filter_le _ _)
  have hprimeLow : ∀ p ∈ sLow, p.Prime := by
    intro p hp
    have hp0 : p ∈ s0 := (Multiset.mem_filter.mp hp).1
    exact (Multiset.mem_filter.mp hp0).2.1
  have hpexpLow : ∀ p ∈ sLow, Real.exp y ≤ (p : ℝ) := by
    intro p hp
    have hp0 : p ∈ s0 := (Multiset.mem_filter.mp hp).1
    exact tailPred_exp_le (Multiset.mem_filter.mp hp0).2
  have hpltLow : ∀ p ∈ sLow, (p : ℝ) < Real.exp x := by
    intro p hp
    exact (Multiset.mem_filter.mp hp).2
  have hStableL : P312.Stable x sL := by
    intro p hpL
    have hpLow : p ∈ sLow := (Multiset.mem_filter.mp hpL).1
    have hp0 : p ∈ s0 := (Multiset.mem_filter.mp hpLow).1
    have ht : tailPred y p := (Multiset.mem_filter.mp hp0).2
    have hpPrime : p.Prime := ht.1
    have hplt : (p : ℝ) < Real.exp x := (Multiset.mem_filter.mp hpLow).2
    have hwle : weight sLow p ≤ 1 / g := (Multiset.mem_filter.mp hpL).2
    have hwLSL : weight sL p = weight sLow p := weight_filter_eq hpL
    have hginv : 1 / g < 1 := by rw [div_lt_one hgpos]; exact hg1
    have hwSLlt : weight sL p < 1 := by
      rw [hwLSL]
      exact lt_of_le_of_lt hwle hginv
    have hpRpos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
    have hcntltR : (sL.count p : ℝ) < (p : ℝ) := by
      unfold weight at hwSLlt
      exact (div_lt_one hpRpos).mp hwSLlt
    have hcntlt : sL.count p < p := by exact_mod_cast hcntltR
    refine ⟨hpPrime.two_le, hplt, ?_⟩
    simpa [hpPrime.minFac_eq] using hcntlt
  have hwS : ∀ p ∈ sL, weight sL p ≤ 1 / g := by
    intro p hp
    have hle := (Multiset.mem_filter.mp hp).2
    have hw := weight_filter_eq hp
    rw [hw]
    exact hle
  have hlight := light_mass_le (D := D) (x := x) (y := y) hD hx1 hy1 hg1.le hi
    hBL hStableL (fun p hp => hprimeLow p (Multiset.mem_filter.mp hp).1)
    (fun p hp => hpexpLow p (Multiset.mem_filter.mp hp).1)
    (fun p hp => hpltLow p (Multiset.mem_filter.mp hp).1) hwS
  have hheavy := heavy_mass_le_bound (x := x) (y := y) (W := W) (M := sLow)
    hno hx1000 hLX hyL hyS hWg hWtab hF hg1 hlogg hBLow hprimeLow hpexpLow
  have hSH_eq : sH = sLow.filter (fun p => 1 / g < weight sLow p) := by
    dsimp [sH]
    congr 1
    funext p
    exact propext not_le
  have hHeavyMass : P312.mass sH ≤ 2048 * g * W + 1024 * x + 4 := by
    rw [hSH_eq]
    exact hheavy
  have hHighEq : sHigh = s0.filter (fun p : ℕ => Real.exp x ≤ (p : ℝ)) := by
    dsimp [sHigh]
    congr 1
    funext p
    exact propext not_lt
  have hHighMass : P312.mass sHigh ≤ 1 := by
    rw [hHighEq]
    exact mass_high_le_one hB0
  have hsplit0 : P312.mass s0 = P312.mass sLow + P312.mass sHigh := by
    dsimp [sLow, sHigh]
    exact mass_filter_add_filter_not s0 (fun p => (p : ℝ) < Real.exp x)
  have hsplitLow : P312.mass sLow = P312.mass sL + P312.mass sH := by
    dsimp [sL, sH]
    exact mass_filter_add_filter_not sLow (fun p => weight sLow p ≤ 1 / g)
  have hmass : tailMass A y = P312.mass s0 := tailMass_eq_mass_filter A y
  rw [hmass, hsplit0, hsplitLow]
  linarith [hlight, hHeavyMass, hHighMass]

end
end P312II
