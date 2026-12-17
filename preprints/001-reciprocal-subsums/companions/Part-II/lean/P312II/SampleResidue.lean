module

public import P312II.SampleGeom

@[expose] public section

set_option linter.style.haveILetI false

open scoped BigOperators Classical

namespace P312II

noncomputable section

lemma p_le_sampleH0_add_one_mul_sampleD (x : ℝ) (T p : ℕ) (hD : 0 < sampleD x T) :
    (p : ℝ) ≤ ((sampleH0 x T p : ℝ) + 1) * (sampleD x T : ℝ) := by
  have hm := Nat.div_add_mod p (sampleD x T)
  have hmod := Nat.mod_lt p hD
  have hprod : (p / sampleD x T + 1) * sampleD x T =
      p / sampleD x T * sampleD x T + sampleD x T := by ring
  have hnat : p ≤ (p / sampleD x T + 1) * sampleD x T := by
    calc p = sampleD x T * (p / sampleD x T) + p % sampleD x T := hm.symm
      _ = p / sampleD x T * sampleD x T + p % sampleD x T := by rw [mul_comm]
      _ ≤ p / sampleD x T * sampleD x T + sampleD x T := by
        exact Nat.add_le_add_left (Nat.le_of_lt hmod) _
      _ = (p / sampleD x T + 1) * sampleD x T := hprod.symm
  have hreal : (p : ℝ) ≤ (((p / sampleD x T : ℕ) : ℝ) + 1) * (sampleD x T : ℝ) := by
    exact_mod_cast hnat
  simpa [sampleH0] using hreal

lemma norm_osc_sampleH0_le_half {x : ℝ} {T p : ℕ} (hD : 0 < sampleD x T) (hp : 0 < p)
    (t : ℝ) (hδ : (sampleD x T : ℝ) ≤
      |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)|) :
    ‖osc (sampleH0 x T p) (t / (p : ℝ))‖ ≤ 1 / 2 := by
  have hδpos : 0 < |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)| :=
    lt_of_lt_of_le (by exact_mod_cast hD) hδ
  have hg := norm_osc_le_div_dist (sampleH0 x T p) hp t hδpos
  have hpd := p_le_sampleH0_add_one_mul_sampleD x T p hD
  have hhpos : (0 : ℝ) < (sampleH0 x T p : ℝ) + 1 := by positivity
  have hden : 0 < 2 * ((sampleH0 x T p : ℝ) + 1) *
      |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)| := by
    exact mul_pos (mul_pos (by norm_num) hhpos) hδpos
  have hhalf : (p : ℝ) / (2 * ((sampleH0 x T p : ℝ) + 1) *
      |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)|) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hδ hhpos.le
    nlinarith [hpd, hmul]
  exact hg.trans hhalf

lemma abs_sub_mul_of_valMinAbs_gt {p q U : ℕ} (hp : 0 < p) (hU : 2 * U < p)
    (hval : U < (ZMod.valMinAbs (q : ZMod p)).natAbs) (m : ℤ) :
    (U : ℝ) < |(q : ℝ) - (m : ℝ) * (p : ℝ)| := by
  haveI : NeZero p := ⟨by omega⟩
  let y : ℤ := (q : ℤ) - m * (p : ℤ)
  have hycast : (q : ℝ) - (m : ℝ) * (p : ℝ) = (y : ℝ) := by
    dsimp [y]
    push_cast
    ring
  rw [hycast]
  by_contra hnot
  have hleR : |(y : ℝ)| ≤ (U : ℝ) := le_of_not_gt hnot
  have hyU : |y| ≤ (U : ℤ) := by exact_mod_cast hleR
  have hyrange : -(U : ℤ) ≤ y ∧ y ≤ (U : ℤ) := abs_le.mp hyU
  have hU2Z : (2 : ℤ) * (U : ℤ) < (p : ℤ) := by exact_mod_cast hU
  have hmem : y * 2 ∈ Set.Ioc (-(p : ℤ)) (p : ℤ) := by
    constructor <;> nlinarith [hyrange.1, hyrange.2, hU2Z]
  have hcong : (q : ZMod p) = (y : ZMod p) := by
    dsimp [y]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hspec : ZMod.valMinAbs (q : ZMod p) = y :=
    (ZMod.valMinAbs_spec (q : ZMod p) y).2 ⟨hcong, hmem⟩
  rw [hspec] at hval
  have hyUnat : y.natAbs ≤ U := by
    rw [Int.abs_eq_natAbs] at hyU
    exact_mod_cast hyU
  omega

end

end P312II
