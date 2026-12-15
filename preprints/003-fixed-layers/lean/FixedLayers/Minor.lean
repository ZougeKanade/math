module

public import FixedLayers.MinorBlock
public import Mathlib.RingTheory.Int.Basic

/-! # The minor-arc estimate from the two upstream analytic bounds -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace FixedLayers.Transfer.Minor

open Exclusion

variable {K r j d R Z : ℕ} {a : Counts r}
  {b C H X ξ : ℝ} {F : Factors} {s : ℤ} {q : ℕ}

theorem active_count (B : Budget K b C F d R Z H X) (hj : j ≤ K) :
    ((active d R Z b a j).card : ℝ) ≤ H*X := by
  classical
  have hm (v : ℕ) (hv : v ∈ Ioc 0 Z) :
      (((active d R Z b a j).filter fun t => product t = v).card : ℝ) ≤ H := by
    refine le_trans ?_ (B.fac hj)
    refine Nat.cast_le.mpr ((card_le_card ?_).trans
      (reps_card_le (j := j) (mem_Ioc.mp hv).1 (mem_Ioc.mp hv).2))
    intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  have hw : ∀ t ∈ active d R Z b a j, product t ∈ Ioc 0 Z := by
    intro t ht
    exact Ioc_subset_Ioc (Nat.zero_le _) le_rfl (mem_filter.mp ht).2.1
  have he := with_multiplicity _ product hw hm (fun _ => 1) (fun _ => zero_le_one)
  exact le_trans (by simpa using he : ((active d R Z b a j).card : ℝ) ≤ H*Z)
    (mul_le_mul_of_nonneg_left B.upper B.pos.le)

theorem restrict_active (B : Budget K b C F d R Z H X) (ha : Marks d a)
    (hj : 1 ≤ j) (hk : r+j ≤ K) :
    (∑ t ∈ primeTuples Z j with product t ∈ Ioc R Z,
      (tupleValue F d a t : ℂ) * exponential ξ (product t)) =
    ∑ t ∈ active d R Z b a j, (tupleValue F d a t : ℂ) * exponential ξ (product t) := by
  classical
  symm
  refine sum_subset ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩
  · intro t ht hn
    obtain ⟨ht,hw⟩ := mem_filter.mp ht
    have hb : ¬∀ i, b ≤ coords d a t i :=
      fun h => hn (mem_filter.mpr ⟨ht,hw,h⟩)
    obtain ⟨i,hi⟩ := not_forall.mp hb
    have he : tupleValue F d a t = 0 :=
      ((B.shape.2 _ (by omega) hk).2 _ (coords_simplex B ha ht hw)).2.1
        ⟨i,lt_of_not_ge hi⟩
    rw [he,Complex.ofReal_zero,zero_mul]

theorem active_error (B : Budget K b C F d R Z H X) (ha : Marks d a)
    (hk : r+(j+1) ≤ K) (u : Counts (j+1)) (hu : u ∈ active d R Z b a (j+1)) :
    ‖(tupleValue F d a u : ℂ) * exponential ξ (product u) - frozen F d R Z b H a ξ u‖ ≤
      2/H^4 := by
  classical
  have hw : Witness d R Z b H a (rest u) (slot H (u 0)) (u 0) :=
    ⟨by simpa using (mem_filter.mp hu).1,by simpa using (mem_filter.mp hu).2,rfl⟩
  rw [frozen, ← sub_mul, norm_mul, exp_phase, phase_norm, mul_one,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
  simpa only [head_rest] using freeze_error B ha hk hw

theorem frozen_sum (spacing : SpacingInput) (B : Budget K b C F d R Z H X)
    (ha : Marks d a) (hk : r+(j+1) ≤ K) (hξ : Near ξ s q)
    (hq : H^64 ≤ (q : ℝ)) (hu : (q : ℝ) ≤ X/H^64) (hv : ∀ n : ℕ, q ≤ n → vaughanAt n) :
    ‖∑ u ∈ active d R Z b a (j+1), frozen F d R Z b H a ξ u‖ ≤ X/H^8 := by
  classical
  have hh := B.pos
  have hx := B.xpos
  have hw : ∀ u ∈ active d R Z b a (j+1), slot H (u 0) ∈ range (spanCount H) := by
    intro u ht
    obtain ⟨hz,hp⟩ := mem_primeTuples.mp (mem_filter.mp ht).1 0
    exact mem_range.mpr (slot_lt B hp.pos hz)
  rw [← sum_fiberwise_of_maps_to hw]
  calc
    _ ≤ ∑ _h ∈ range (spanCount H), X/H^16 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
      cases j with
      | zero => exact single_block B ha hk hξ hq hu hv
      | succ j => exact many_block spacing B ha (by omega) hk hξ hq hu
    _ ≤ H^8 * (X/H^16) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (spanCount_le B.large) (by positivity)
    _ = _ := by field_simp

theorem layer (spacing : SpacingInput) (B : Budget K b C F d R Z H X)
    (ha : Marks d a) (hj : 1 ≤ j) (hk : r+j ≤ K) (hξ : Near ξ s q)
    (hq : H^64 ≤ (q : ℝ)) (hu : (q : ℝ) ≤ X/H^64) (hv : ∀ n : ℕ, q ≤ n → vaughanAt n) :
    ‖∑ t ∈ primeTuples Z j with product t ∈ Ioc R Z,
      (tupleValue F d a t : ℂ) * exponential ξ (product t)‖ ≤ X/H^2 := by
  rw [restrict_active B ha hj hk]
  cases j with
  | zero => omega
  | succ j =>
    have hh := B.pos
    have hx := B.xpos
    refine (norm_le_norm_sub_add _ _).trans (le_trans
      (b := H*X*(2/H^4) + X/H^8)
      (add_le_add ?_ (frozen_sum spacing B ha hk hξ hq hu hv)) ?_)
    · rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((sum_le_sum (fun u hu => active_error B ha hk u hu)).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (active_count B (by omega)) (by positivity)
    · have h8 : X/H^8 ≤ X/H^3 := div_le_div_of_nonneg_left hx.le (by positivity)
        (pow_le_pow_right₀ B.one (by decide))
      refine (add_le_add le_rfl h8).trans ?_
      calc
        _ = 3*X/H^3 := by field_simp; ring
        _ ≤ H*X/H^3 := by gcongr; linarith [B.large]
        _ = _ := by field_simp

theorem ordered (spacing : SpacingInput) (B : Budget K b C F d R Z H X)
    (ha : Marks d a) (hr : r < K) (hξ : Near ξ s q)
    (hq : H^64 ≤ (q : ℝ)) (hu : (q : ℝ) ≤ X/H^64) (hv : ∀ n : ℕ, q ≤ n → vaughanAt n) :
    ‖orderedSum K F d R Z a ξ‖ ≤ X/H := by
  have hh := B.pos
  have hx := B.xpos
  unfold orderedSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc 1 (K-r), X/H^2 := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hj,hk⟩ := mem_Icc.mp hj
      rw [norm_div, Complex.norm_natCast]
      have hfac : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      exact (div_le_self (norm_nonneg _) hfac).trans
        (layer spacing B ha hj (by omega) hξ hq hu hv)
    _ ≤ H * (X/H^2) := by
      rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hk : (K : ℝ) ≤ H := by linarith [B.layers]
      exact (Nat.cast_le.mpr (by simp : (Icc 1 (K-r)).card ≤ K)).trans hk
    _ = _ := by field_simp

end FixedLayers.Transfer.Minor

namespace FixedLayers.Transfer
open Minor

/-- The minor-arc application, conditional only on the two explicitly
named upstream estimates. The marginal bound is needed on major arcs. -/
theorem minor_estimate {K : ℕ} {θ γ b C : ℝ} {F : ℝ → Factors}
    (vaughan : VaughanInput) (spacing : SpacingInput)
    (_hK : 1 ≤ K) (hθ : 0 < θ) (ht : θ < γ) (hg : γ < 1)
    (p : AnalyticProfile K b C γ F) : MinorEstimate K θ F := by
  intro T hT
  obtain ⟨A,ha,htA,hb⟩ := eventually_budget hθ ht hg p hT
  obtain ⟨N,hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, vaughanAt n from vaughan)
  refine ⟨A*64,1,by positivity,zero_lt_one,?_⟩
  filter_upwards [hb, (log_power (A*64) (by positivity)).eventually_ge_atTop N,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with Y hB hn hy
  intro d hd _ r hr a hm ξ s q hq hc hl hu hp
  have hξ : Near ξ s q := ⟨hq,Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc),hp⟩
  have he : Real.log Y ^ (A*64) = (Real.log Y ^ A)^64 := by
    simpa using Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log Y) A 64
  rw [he] at hl hu hn
  have hv (n : ℕ) (h : q ≤ n) : vaughanAt n :=
    hN n ((show N ≤ q by exact_mod_cast (hn.trans hl.le)).trans h)
  rw [one_mul]
  refine (ordered spacing (hB d hd) hm hr hξ hl.le hu hv).trans ?_
  exact div_le_div_of_nonneg_left (hB d hd).xpos.le
    (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hy htA)

end FixedLayers.Transfer
