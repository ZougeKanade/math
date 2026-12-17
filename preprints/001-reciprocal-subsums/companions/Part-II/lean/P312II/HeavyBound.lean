module

public import P312II.TailBandCount
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

lemma sum_tailAlpha_le {g : ℝ} (hg : 1 < g) :
    ∑ i ∈ Finset.Icc 1 (tailK g), tailAlpha g i ≤ 4 := by
  have hgpos : 0 < g := by linarith
  have hK1 : 1 ≤ tailK g := tailK_pos hg
  have hsub : Finset.Icc 1 (tailK g) ⊆ Finset.range (tailK g + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hsumle : (∑ i ∈ Finset.Icc 1 (tailK g), (2 : ℝ) ^ i)
      ≤ ∑ i ∈ Finset.range (tailK g + 1), (2 : ℝ) ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x hx hxnot; positivity)
  have hgeom : (∑ i ∈ Finset.range (tailK g + 1), (2 : ℝ) ^ i)
      = (2 : ℝ) ^ (tailK g + 1) - 1 := by
    have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) (tailK g + 1)
    norm_num at h
    exact h
  have hpow : (2 : ℝ) ^ (tailK g + 1) < 4 * g := by
    have hlt := pow_two_tailK_sub_one_lt (g := g) hg
    have h4 := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 4)
    have hexp : tailK g + 1 = (tailK g - 1) + 2 := by omega
    have h4' : (2 : ℝ) ^ (tailK g + 1) = 4 * (2 : ℝ) ^ (tailK g - 1) := by
      rw [hexp, pow_add]
      norm_num
      ring
    rw [h4']
    exact h4
  have hpowle : (∑ i ∈ Finset.Icc 1 (tailK g), (2 : ℝ) ^ i) < 4 * g := by
    rw [hgeom] at hsumle
    linarith
  have hsumdiv : (∑ i ∈ Finset.Icc 1 (tailK g), tailAlpha g i)
      = (∑ i ∈ Finset.Icc 1 (tailK g), (2 : ℝ) ^ i) / g := by
    simp only [tailAlpha]
    rw [Finset.sum_div]
  rw [hsumdiv]
  rw [div_le_iff₀ hgpos]
  linarith

lemma heavy_mass_le_bound {x y W : ℝ} {M : Multiset ℕ}
    (hno : NoTables x y W)
    (hx1000 : 1000 ≤ x) (hLX : 1000 ≤ L x)
    (hyL : (L x) ^ 2 ≤ y) (hyS : y ≤ Real.sqrt x)
    (hWg : W ≤ x / y) (hWtab : tableR0 ≤ W)
    (hF : fourierThreshold ≤ x)
    (hg : 1 < x / y) (hlogg : 2 ≤ Real.log (x / y))
    (hB : P312.Bad x M)
    (hprime : ∀ p ∈ M, p.Prime) (hpexp : ∀ p ∈ M, Real.exp y ≤ (p : ℝ)) :
    P312.mass (M.filter (fun p => 1 / (x / y) < weight M p))
      ≤ 2048 * (x / y) * W + 1024 * x + 4 := by
  let g : ℝ := x / y
  let K : ℕ := tailK g
  change P312.mass (M.filter (fun p => 1 / g < weight M p))
    ≤ 2048 * g * W + 1024 * x + 4
  have hxpos : 0 < x := by linarith
  have hLxpos : 0 < L x := by linarith
  have hypos : 0 < y := lt_of_lt_of_le (pow_pos hLxpos 2) hyL
  have hgpos : 0 < g := by dsimp [g]; positivity
  have hg1 : 1 < g := hg
  have hlogg' : 2 ≤ Real.log g := hlogg
  have hW0 : 0 ≤ W := (le_of_lt tableR0_pos).trans hWtab
  have hwlt : ∀ p ∈ M, weight M p < 1 := by
    intro p hp
    exact weight_lt_one_of_bad hB (hprime p hp)
  have hmain := mass_heavy_le_sum_tailBand (M := M) (g := g) hg1 hwlt
  have hterm : ∀ i ∈ Finset.Icc 1 K,
      P312.mass (tailBand M g i) ≤ 512 * g * (tailAlpha g i * W + 1) + tailAlpha g i := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiK : i ≤ K := (Finset.mem_Icc.mp hi).2
    have hαpos : 0 < tailAlpha g i := tailAlpha_pos hgpos i
    have hcard := tailBand_card_lt (x := x) (y := y) (W := W) (M := M) (g := g) (i := i)
      hno hx1000 hLX hyL hyS rfl hg1 hWg hWtab hF hi1 hiK hB hprime hpexp
    have hmaxnonneg : 0 ≤ max W (1 / tailAlpha g i) := le_trans hW0 (le_max_left _ _)
    have hTle : (tailT g W (tailAlpha g i) : ℝ)
        ≤ 512 * g * max W (1 / tailAlpha g i) + 1 := by
      dsimp [tailT]
      exact le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by positivity) hmaxnonneg))
    have hmass := mass_tailBand_le_of_card_lt (M := M) (g := g) (i := i)
      (T := tailT g W (tailAlpha g i)) hcard hαpos
    have hmaxle : max W (1 / tailAlpha g i) ≤ W + 1 / tailAlpha g i := by
      apply max_le
      · linarith [one_div_pos.mpr hαpos]
      · linarith
    have hαmax : tailAlpha g i * max W (1 / tailAlpha g i) ≤ tailAlpha g i * W + 1 := by
      have h := mul_le_mul_of_nonneg_left hmaxle hαpos.le
      have hcalc : tailAlpha g i * (W + 1 / tailAlpha g i) = tailAlpha g i * W + 1 := by
        field_simp [hαpos.ne']
      linarith
    calc P312.mass (tailBand M g i)
        ≤ (tailT g W (tailAlpha g i) : ℝ) * tailAlpha g i := hmass
      _ ≤ (512 * g * max W (1 / tailAlpha g i) + 1) * tailAlpha g i :=
          mul_le_mul_of_nonneg_right hTle hαpos.le
      _ = 512 * g * (tailAlpha g i * max W (1 / tailAlpha g i)) + tailAlpha g i := by ring
      _ ≤ 512 * g * (tailAlpha g i * W + 1) + tailAlpha g i := by
          have hh := mul_le_mul_of_nonneg_left hαmax (by positivity : (0 : ℝ) ≤ 512 * g)
          linarith
  let A : ℝ := ∑ i ∈ Finset.Icc 1 K, tailAlpha g i
  have hA_le : A ≤ 4 := by dsimp [A]; exact sum_tailAlpha_le hg1
  have hcardIcc : (Finset.Icc 1 K).card = K := by
    rw [Nat.card_Icc]
    have hK1 : 1 ≤ K := tailK_pos hg1
    omega
  have hsum_const : (∑ i ∈ Finset.Icc 1 K, (1 : ℝ)) = (K : ℝ) := by
    rw [Finset.sum_const, hcardIcc]
    norm_num
  have hfac : (∑ i ∈ Finset.Icc 1 K, 512 * g * (tailAlpha g i * W + 1))
      = 512 * g * (W * A + (K : ℝ)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib]
    have h3 : (∑ i ∈ Finset.Icc 1 K, tailAlpha g i * W) = A * W := by
      rw [Finset.sum_mul]
    rw [h3, hsum_const]
    ring
  have hsum_eq : (∑ i ∈ Finset.Icc 1 K,
       (512 * g * (tailAlpha g i * W + 1) + tailAlpha g i))
      = 512 * g * (W * A + (K : ℝ)) + A := by
    rw [Finset.sum_add_distrib, hfac]
  have hg_le_x : g ≤ x := by
    have hy1 : (1 : ℝ) ≤ y := by nlinarith [hLX, hyL]
    change x / y ≤ x
    rw [div_le_iff₀ hypos]
    calc x = x * 1 := by ring
      _ ≤ x * y := mul_le_mul_of_nonneg_left hy1 hxpos.le
  have hlogg_le : Real.log g ≤ L x := by
    simpa [L] using Real.log_le_log hgpos hg_le_x
  have hKle : (K : ℝ) ≤ 2 * L x := by
    have h := tailK_le_two_mul_log (g := g) hg1.le hlogg'
    have h2 := mul_le_mul_of_nonneg_left hlogg_le (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hLle_y : L x ≤ y := by nlinarith [hLX, hyL]
  have hgL_le_x : g * L x ≤ x := by
    change (x / y) * L x ≤ x
    rw [div_mul_eq_mul_div]
    rw [div_le_iff₀ hypos]
    nlinarith [hxpos, hLle_y]
  have hWAg : W * A ≤ W * 4 := mul_le_mul_of_nonneg_left hA_le hW0
  have hsumWA : W * A + (K : ℝ) ≤ 4 * W + 2 * L x := by linarith
  have hn : 512 * g * (W * A + (K : ℝ)) + A ≤ 512 * g * (4 * W + 2 * L x) + 4 := by
    have h := mul_le_mul_of_nonneg_left hsumWA (by positivity : (0 : ℝ) ≤ 512 * g)
    linarith
  have hlast : 512 * g * (4 * W + 2 * L x) + 4 ≤ 2048 * g * W + 1024 * x + 4 := by
    have h := mul_le_mul_of_nonneg_left hgL_le_x (by norm_num : (0 : ℝ) ≤ 1024)
    nlinarith
  calc P312.mass (M.filter (fun p => 1 / g < weight M p))
      ≤ ∑ i ∈ Finset.Icc 1 K, P312.mass (tailBand M g i) := hmain
    _ ≤ ∑ i ∈ Finset.Icc 1 K,
          (512 * g * (tailAlpha g i * W + 1) + tailAlpha g i) :=
        Finset.sum_le_sum hterm
    _ = 512 * g * (W * A + (K : ℝ)) + A := hsum_eq
    _ ≤ 2048 * g * W + 1024 * x + 4 := le_trans hn hlast

end
end P312II
