module

public import FixedLayers.ExclusionBridge
public import FixedLayers.ExclusionPNT

/-!
# Fixed-window prime counts and disjoint logarithmic intervals

For a large prime p give it the interval from log(pi(p)-1) to log(pi(p)).
The prime number theorem supplies both the lower bound on its length and
the comparison of its endpoints with log p. This construction will let us
majorize a prime sum by a beta integral without a separate Mertens estimate.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace FixedLayers.Exclusion

private theorem scaled_count {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Y : ℝ => (Nat.primeCounting ⌊a*Y⌋₊ : ℝ) * Real.log Y / Y)
      atTop (𝓝 a) := by
  have ht : Tendsto (fun Y : ℝ => a*Y) atTop atTop := tendsto_id.const_mul_atTop ha
  have hd : Tendsto (fun Y : ℝ => Real.log a / Real.log Y + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := Real.log a)).div_atTop
      Real.tendsto_log_atTop).add_const 1
  have hh := ((actual_prime_counting.comp ht).const_mul a).div hd one_ne_zero
  rw [mul_one, div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), ht.eventually_gt_atTop 1] with Y hY hAY
  change a * (((Nat.primeCounting ⌊a*Y⌋₊ : ℝ) * Real.log (a*Y)) / (a*Y)) /
    (Real.log a / Real.log Y + 1) = _
  have hlo := Real.log_pos hY
  have hlog := Real.log_pos hAY
  have hY' : 0 < Y := zero_lt_one.trans hY
  rw [Real.log_mul ha.ne' hY'.ne'] at hlog ⊢
  field_simp

theorem sources_count {Y : ℝ} (hY : 0 < Y) :
    ((sources Y).card : ℝ) =
      (Nat.primeCounting ⌊13*Y/20⌋₊ : ℝ) - (Nat.primeCounting ⌊11*Y/20⌋₊ : ℝ) := by
  let U := Nat.primesLE ⌊13*Y/20⌋₊
  let V := Nat.primesLE ⌊11*Y/20⌋₊
  have hv : V ⊆ U := by
    intro p hp
    obtain ⟨hn, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hn.trans (Nat.floor_mono (by linarith)), hpr⟩
  have he : sources Y = U \ V := by
    apply Finset.ext
    intro p
    rw [sources, mem_filter, mem_range, Finset.mem_sdiff]
    unfold U V
    rw [Nat.mem_primesLE, Nat.mem_primesLE,
      inWindow, Nat.lt_ceil, Nat.le_floor_iff (by positivity : 0 ≤ 13*Y/20),
      Nat.le_floor_iff (by positivity : 0 ≤ 11*Y/20)]
    constructor
    · rintro ⟨_, hp, hl, hu⟩
      exact ⟨⟨hu,hp⟩, fun h => hl.not_ge h.1⟩
    · rintro ⟨⟨hu,hp⟩, h⟩
      exact ⟨by linarith, hp, lt_of_not_ge (fun hl => h ⟨hl,hp⟩), hu⟩
  rw [he, card_sdiff_of_subset hv, Nat.cast_sub (card_le_card hv)]
  simp only [U, V, Nat.primesLE_card_eq_primeCounting]

theorem tendsto_sources :
    Tendsto (fun Y : ℝ => ((sources Y).card : ℝ) * Real.log Y / Y)
      atTop (𝓝 (1/10)) := by
  have hh := (scaled_count (a := 13/20) (by norm_num)).sub
    (scaled_count (a := 11/20) (by norm_num))
  rw [show (13/20 : ℝ) - 11/20 = 1/10 by norm_num] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  rw [sources_count hY, sub_mul, sub_div,
    show (13/20 : ℝ)*Y = 13*Y/20 by ring, show (11/20 : ℝ)*Y = 11*Y/20 by ring]

def leftEnd (p : ℕ) := Real.log (Nat.primeCounting' p)
def rightEnd (p : ℕ) := Real.log (Nat.primeCounting p)

structure Slot (L : ℝ) (p : ℕ) : Prop where
  pos : 0 < (Nat.primeCounting' p : ℝ)
  lower : Real.log p ≤ L * leftEnd p
  upper : rightEnd p ≤ Real.log p
  width : Real.log p / p ≤ L * (rightEnd p - leftEnd p)

theorem ordered_slots {p q : ℕ} (hp : p.Prime) (hpq : p < q) :
    rightEnd p ≤ leftEnd q := by
  have hc : 0 < Nat.primeCounting p := Nat.pos_of_ne_zero fun h =>
    hp.one_lt.not_ge (Nat.primeCounting_eq_zero_iff.mp h)
  exact Real.log_le_log (by exact_mod_cast hc)
    (by exact_mod_cast (show Nat.primeCounting p ≤ Nat.primeCounting' q from
      Nat.monotone_primeCounting' hpq))

private theorem count_le_self (p : ℕ) : Nat.primeCounting p ≤ p := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hs : Nat.primesLE p ⊆ Icc 1 p := fun q h =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h).2.pos, (Nat.mem_primesLE.mp h).1⟩
  simpa using card_le_card hs

theorem eventually_slots {L : ℝ} (hL : 1 < L) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Slot L p := by
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hδ : 0 < 1 - 1/L := sub_pos.mpr ((div_lt_iff₀ hL0).mpr (by linarith))
  have hpnt : Tendsto (fun p : ℕ => (Nat.primeCounting p : ℝ) * Real.log p / p)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.floor_natCast] using
      actual_prime_counting.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := (isLittleO_log_rpow_atTop hδ).bound (by norm_num : (0 : ℝ) < 1/4)
  filter_upwards [hpnt.eventually (Ioo_mem_nhds (by norm_num : (1/2 : ℝ) < 1) hL),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall] with p hp hl
  intro hpr
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hpr.one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  have hlog := Real.log_pos hp1
  have hj : (Nat.primeCounting p : ℝ) = (Nat.primeCounting' p : ℝ) + 1 := by
    exact_mod_cast (show Nat.primeCounting p = Nat.primeCounting' p + 1 by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ite_eq_left hpr])
  change ‖Real.log p‖ ≤ 1/4 * ‖(p : ℝ) ^ (1 - 1/L)‖ at hl
  rw [Real.norm_eq_abs, abs_of_pos hlog, Real.norm_eq_abs, abs_of_pos
    (Real.rpow_pos_of_pos hp0 _)] at hl
  have hpow : 1 ≤ (p : ℝ) ^ (1/L) :=
    Real.one_le_rpow hp1.le (by positivity)
  have hmul : (p : ℝ) ^ (1/L) * (p : ℝ) ^ (1-1/L) = p := by
    rw [← Real.rpow_add hp0, show 1/L + (1 - 1/L) = 1 by ring, Real.rpow_one]
  have hcount : (p : ℝ) ^ (1/L) ≤ (Nat.primeCounting' p : ℝ) := by
    have ha := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (p : ℝ) ^ (1/L))
    have hb := (lt_div_iff₀ hp0).mp hp.1
    have hc : 2 * (p : ℝ) ^ (1/L) ≤ (Nat.primeCounting p : ℝ) := by
      apply le_of_mul_le_mul_right _ hlog
      nlinarith only [ha,hb,hmul]
    linarith
  have hpos : 0 < (Nat.primeCounting' p : ℝ) := by linarith
  have hpos' : 0 < (Nat.primeCounting p : ℝ) := by linarith
  refine ⟨hpos, ?_, Real.log_le_log hpos' (by exact_mod_cast count_le_self p), ?_⟩
  · have hh := Real.log_le_log (Real.rpow_pos_of_pos hp0 (1/L)) hcount
    rw [Real.log_rpow hp0, one_div, ← div_eq_inv_mul] at hh
    rw [mul_comm]
    exact (div_le_iff₀ hL0).mp hh
  · have hh := Real.log_le_sub_one_of_pos (div_pos hpos hpos')
    rw [Real.log_div hpos.ne' hpos'.ne'] at hh
    have he : (Nat.primeCounting' p : ℝ)/(Nat.primeCounting p : ℝ) - 1 =
        -1/(Nat.primeCounting p : ℝ) := by
      field_simp
      linarith
    rw [he] at hh
    have hw : 1/(Nat.primeCounting p : ℝ) ≤ rightEnd p - leftEnd p := by
      unfold rightEnd leftEnd
      rw [neg_div] at hh
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hw hL0.le)
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ hp0 hpos').mpr
    linarith [(div_lt_iff₀ hp0).mp hp.2]

end FixedLayers.Exclusion
