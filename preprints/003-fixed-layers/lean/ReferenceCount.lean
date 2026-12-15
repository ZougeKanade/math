import Paper003

/-!
Independent check of the explicit constant in §7.1, using the r = 1 part
of the exceptional-set bound. Based on the public lemmas in
Conjectures.Goldbach.BalancedRoughSmallFactorException, revision
bc079c289aeb68e72d51cefb41f71dac3a6fd677, and FixedLayers.BalancedInput.
Here BalancedRoughProof.H is one half of the normalization in paper 003.
-/
open Finset Filter
open scoped Classical
namespace FixedLayers.PaperCheck
open BalancedRoughProof

private theorem reference_on_good_targets :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ win X, Even n → n ∉ bad X →
      goldbachScale n / 8 ≤ Calibration.pairs n Set.univ := by
  have hm := tendsto_natCast_atTop_atTop.eventually (model_lower (by norm_num : 0 < eps))
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℕ)).and (prime_power_removal.and hm))
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (2 : ℕ)] with X hX h2
  intro n hn he hgood
  obtain ⟨hleft, hright⟩ := mem_Ioc.mp hn
  have herror : errSum X n ≤ eps * (X : ℝ) :=
    le_of_not_gt fun h => hgood (mem_filter.mpr ⟨hn, h⟩)
  have hx : (X : ℝ) ≤ n := by exact_mod_cast hleft.le
  obtain ⟨hn2, hpp, _⟩ := ha n (by omega)
  have hmn := (ha (2 * X) (by omega)).2.2 n
  rw [Nat.cast_mul, Nat.cast_ofNat] at hmn
  have hny : (n : ℝ) ≤ Y X := by dsimp [Y]; exact_mod_cast hright
  obtain ⟨hlow, hfull⟩ := hmn (by linarith : Y X / 2 ≤ n) hny he
  let m := model (Y X) n
  let L := (Real.log (n : ℝ)) ^ 2
  have hL : 0 < L := sq_pos_of_pos (Real.log_pos (by exact_mod_cast hn2))
  have hr : |T 1 n - m| ≤ errSum X n := by
    simpa only [Nat.cast_one, div_one, errSum, m] using
      (single_le_sum (s := mods X) (f := fun r => |T r n - m/r|)
        (fun r _ => abs_nonneg _) (one_mem_mods (by omega : 0 < X)))
  have h1 := (abs_le.mp (hr.trans (herror.trans
    (mul_le_mul_of_nonneg_left hx (by norm_num : 0 ≤ eps))))).1
  change (1-eps)*(n:ℝ) ≤ m at hlow
  change (2*twin*divFactor n-eps)*(n:ℝ) ≤ m at hfull
  change T 1 n ≤ P n*L + eps*n at hpp
  have hc : H n * L = twin * divFactor n * n := div_mul_cancel₀ _ hL.ne'
  rw [Balanced.normalization, Balanced.pairs_eq_count]
  change 2 * H n / 8 ≤ P n
  apply le_of_mul_le_mul_right (a := L) _ hL
  unfold eps at hlow hfull hpp h1
  linarith only [hlow, hfull, hpp, h1, hc, Nat.cast_nonneg (α := ℝ) n]

theorem reference_eighth (J : ℝ) (_hJ : 0 < J) :
    Typically J (fun _ N => goldbachScale N / 8 ≤ Calibration.pairs N Set.univ) := by
  obtain ⟨C, hc, hex⟩ := exceptional_count
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hex.and reference_on_good_targets)
  refine ⟨C + 2, by positivity, ?_⟩
  filter_upwards [Balanced.cost (δ := 27/100000) (L := J) (by norm_num) (by norm_num) hc,
      eventually_ge_atTop (a : ℝ)] with y hcost hy
  let X := ⌊y⌋₊
  have hx : a ≤ X := Nat.le_floor hy
  obtain ⟨hcnt, hall⟩ := ha X hx
  refine ⟨insert X (insert (2*X+1) (bad X)), ?_, ?_⟩
  · have hu : (insert X (insert (2*X+1) (bad X))).card ≤ (bad X).card + 2 := by
      have := card_insert_le X (insert (2*X+1) (bad X))
      have := card_insert_le (2*X+1) (bad X)
      omega
    exact (show ((insert X (insert (2*X+1) (bad X))).card:ℝ) ≤ ((bad X).card:ℝ)+2
      by exact_mod_cast hu).trans ((add_le_add hcnt le_rfl).trans hcost)
  · intro N hn hb
    obtain ⟨_,he,hl,hu⟩ := mem_filter.mp hn
    simp only [mem_insert,not_or] at hb
    have hp : 0 ≤ y := (Nat.cast_nonneg _).trans hy
    have hl' : X ≤ N := by exact_mod_cast (Nat.floor_le hp).trans hl
    have he' : y < (X:ℝ)+1 := Nat.lt_floor_add_one _
    have hu' : N < 2*X+2 := by exact_mod_cast (by linarith : (N:ℝ) < 2*X+2)
    exact hall N (mem_Ioc.mpr ⟨by omega,by omega⟩) he hb.2.2

end FixedLayers.PaperCheck

#check FixedLayers.PaperCheck.reference_eighth
#print axioms FixedLayers.PaperCheck.reference_eighth
#print axioms FixedLayers.Prescribed
#print axioms FixedLayers.QuantitativeObstruction
#print axioms FixedLayers.TypicalLoss
#print axioms FixedLayers.goldbachScale
#print axioms FixedLayers.singularSeries
#print axioms FixedLayers.Calibration.FullLower
#print axioms FixedLayers.Balanced.Input
#print axioms FixedLayers.Calibration.RoughTwoLower
#print axioms FixedLayers.Density.SieveUpper

