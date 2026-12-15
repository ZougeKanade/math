module

public import FixedLayers.TransferFinite
public import FixedLayers.TransferStatement
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# From scale-wise Fourier savings to arithmetic feasibility

This implication isolates the exponential sum estimates needed from the
major and minor arcs. It does not assume the existence of arithmetic weights.
-/

@[expose] public section
noncomputable section
open Finset Filter

namespace FixedLayers

/-- A sufficient exponential sum problem. Its modulus and divisor range
are independent of the individual target in the dyadic interval. -/
def FourierFeasible (K : ℕ) (θ : ℝ) : Prop :=
  θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ S : ℝ, 0 < S → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ F : ℕ → ℝ, ChangeAt K ⌈2 * Y⌉₊ C F ∧
        Transfer.Spectrum ⌈2 * Y⌉₊ (level ⌈2 * Y⌉₊ θ) F (c * Y / Real.log Y ^ S)

namespace Transfer

theorem changed_admissible {K L N : ℕ} {C : ℝ} {F : ℕ → ℝ}
    (hN : N < L) (hf : ChangeAt K L C F) :
    Admissible K N (C + 1) (shifted N F) := by
  intro p hp _
  obtain ⟨hl, hu, hpr, hk⟩ := hf.2 (N-p) (by omega)
  unfold shifted
  exact ⟨by linarith, by linarith, fun h => by rw [hpr h]; ring,
    fun h => by rw [hk h, add_zero]⟩

theorem rows_mono {N D Q : ℕ} {w : ℕ → ℝ} {R R' : ℝ}
    (h : RowsAt N D Q w R) (hle : R ≤ R') : RowsAt N D Q w R' := by
  obtain ⟨e, he, hs⟩ := h
  exact ⟨e, he, hs.trans hle⟩

/-- Elementary comparison used to absorb an additive term of one per divisor. -/
theorem eventually_level_le {θ : ℝ} (hθ : θ < 1) (R : ℝ) :
    ∀ᶠ Y : ℝ in atTop, (3 * Y) ^ θ ≤ Y / Real.log Y ^ R := by
  have ho := (isLittleO_log_rpow_rpow_atTop R (sub_pos.mpr hθ)).bound
    (show 0 < 1 / (3 : ℝ) ^ θ by positivity)
  filter_upwards [ho, eventually_ge_atTop (2 : ℝ)] with Y h hY
  have hy : 0 < Y := by linarith
  have hx : 0 < Real.log Y := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_sub hy, Real.rpow_one] at h
  rw [Real.mul_rpow (by norm_num) hy.le]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (3 : ℝ)^θ * Y^θ * (1 / (3 : ℝ)^θ * (Y / Y^θ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = Y := by field_simp

/-- Explicit bounds on the parameters used in the finite transfer. -/
structure ScaleBounds (L H D Q : ℕ) (Y X A B : ℝ) : Prop where
  ypos : 0 < Y
  xpos : 0 < X
  xone : 1 ≤ X
  hpos : 0 < H
  hle : (H : ℝ) ≤ 2 * (Y / X ^ (A + 1))
  dle : (D : ℝ) ≤ Y / X ^ (A + 1)
  log_nonneg : 0 ≤ 1 + Real.log D
  log_le : 1 + Real.log D ≤ 3 * X
  cost_le : cost L H Q ≤
    (4 * X ^ (A + 1)) * (((2 : ℝ) ^ B + 1) * X ^ B) ^ 2 * (7 * Y)

theorem eventually_scales {θ A B : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ Y : ℝ in atTop, ScaleBounds ⌈2 * Y⌉₊ ⌈Y / Real.log Y ^ (A + 1)⌉₊
      (level ⌈2 * Y⌉₊ θ) (period ⌈2 * Y⌉₊ B) Y (Real.log Y) A B := by
  filter_upwards [eventually_ge_atTop (3 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_level_le hθ.2 (A+1)] with Y hY hx1 hlevel
  let X := Real.log Y
  let L := ⌈2 * Y⌉₊
  let W := Y / X ^ (A + 1)
  let H := ⌈W⌉₊
  let D := level L θ
  let Q := period L B
  change 1 ≤ X at hx1
  change (3 * Y) ^ θ ≤ W at hlevel
  have hy : 0 < Y := by linarith
  have hx : 0 < X := by linarith
  have hw : 1 ≤ W := (Real.one_le_rpow (by linarith : 1 ≤ 3 * Y) hθ.1.le).trans hlevel
  have hl₀ : 2 * Y ≤ (L : ℝ) := Nat.le_ceil _
  have hl₁ : (L : ℝ) ≤ 3 * Y := by
    have hh : (L : ℝ) < 2 * Y + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hl : 1 ≤ (L : ℝ) := by linarith
  have hlog : Real.log L ≤ 2 * X := by
    have h := Real.log_le_log (by linarith : 0 < (L : ℝ)) hl₁
    rw [Real.log_mul (by norm_num) hy.ne'] at h
    dsimp [X]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hY]
  have hd₀ : 1 ≤ (D : ℝ) := by
    have hd : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hl hθ.1.le)
    exact_mod_cast hd
  have hd₁ : (D : ℝ) ≤ (L : ℝ)^θ := Nat.floor_le (by positivity)
  have hd₂ : (D : ℝ) ≤ W := hd₁.trans
    ((Real.rpow_le_rpow (by positivity) hl₁ hθ.1.le).trans hlevel)
  have hdl : (D : ℝ) ≤ L := by
    have h := Real.rpow_le_rpow_of_exponent_le hl hθ.2.le
    rw [Real.rpow_one] at h
    exact hd₁.trans h
  have hwh : W ≤ H := Nat.le_ceil _
  have hhp : 0 < (H : ℝ) := by linarith
  have hhn : 0 < H := by exact_mod_cast hhp
  refine ⟨hy, hx, hx1, hhn, ?_, hd₂, ?_, ?_, ?_⟩
  · change (H : ℝ) ≤ 2 * W
    have h : (H : ℝ) < W + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  · change 0 ≤ 1 + Real.log D
    linarith [Real.log_nonneg hd₀]
  · change 1 + Real.log D ≤ 3 * X
    linarith [Real.log_le_log (by linarith : 0 < (D : ℝ)) hdl]
  · have hpow := Real.one_le_rpow hx1 (by linarith : 0 ≤ A + 1)
    have hgrid : ((L / H + 1 : ℕ) : ℝ) ≤ 4 * X ^ (A + 1) := by
      have ht : ((L / H : ℕ) : ℝ) ≤ 3 * X ^ (A + 1) := by
        apply Nat.cast_div_le.trans
        calc
          _ ≤ 3 * Y / W := div_le_div₀ (by positivity) hl₁ (by linarith) hwh
          _ = _ := by dsimp [W]; field_simp
      push_cast
      linarith
    have hq : ((Q + 1 : ℕ) : ℝ) ≤ ((2 : ℝ)^B + 1) * X^B := by
      have hq₀ : (Q : ℝ) ≤ (Real.log L)^B :=
        Nat.floor_le (Real.rpow_nonneg (Real.log_nonneg hl) _)
      have hq₁ := Real.rpow_le_rpow (Real.log_nonneg hl) hlog hB.le
      rw [Real.mul_rpow (by norm_num) hx.le] at hq₁
      push_cast
      linarith [Real.one_le_rpow hx1 hB.le]
    have hm : ((2 * L + 1 : ℕ) : ℝ) ≤ 7 * Y := by push_cast; linarith
    change cost L H Q ≤ (4 * X ^ (A + 1)) * (((2 : ℝ) ^ B + 1) * X ^ B) ^ 2 * (7 * Y)
    unfold cost
    exact mul_le_mul (mul_le_mul hgrid (pow_le_pow_left₀ (by positivity) hq 2)
      (by positivity) (by positivity)) hm (by positivity) (by positivity)

/-- Logarithmic saving paid for all grid, progression, divisor and Markov losses. -/
def saving (A B J : ℝ) : ℝ := (A+1) + B + B + 1 + A + J

theorem bad_le {L H D Q : ℕ} {Y X A B : ℝ} (h : ScaleBounds L H D Q Y X A B)
    {c : ℝ} (hc : 0 < c) (J : ℝ) :
    cost L H Q * (c * Y / X ^ saving A B J) * (1 + Real.log D) / (Y / X^A) ≤
      (84 * ((2 : ℝ)^B + 1)^2 * c) * Y / X^J := by
  have hy := h.ypos
  have hx := h.xpos
  calc
    _ ≤ (4 * X ^ (A + 1)) * (((2 : ℝ)^B + 1) * X^B)^2 * (7 * Y) *
        (c * Y / X ^ saving A B J) * (3 * X) / (Y / X^A) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h.cost_le (by positivity))
        h.log_le h.log_nonneg (by positivity)
    _ = _ := by
      simp only [saving, Real.rpow_add hx, Real.rpow_one]
      field_simp
      ring

theorem threshold_le {L H D Q : ℕ} {Y X A B : ℝ} (h : ScaleBounds L H D Q Y X A B)
    {C : ℝ} (hc : 0 ≤ C) :
    2 * (Y / X^A + ((H : ℝ) * (1 + Real.log D) + D) * C) ≤
      (2 * (1 + 7 * C)) * Y / X^A := by
  have hy := h.ypos
  have hx := h.xpos
  have hm := mul_le_mul h.hle h.log_le h.log_nonneg (by positivity)
  have he : Y / X ^ (A + 1) * X = Y / X^A := by
    rw [Real.rpow_add hx, Real.rpow_one]
    field_simp
  have hd : (D : ℝ) ≤ Y / X ^ (A + 1) * X := h.dle.trans
    (le_mul_of_one_le_right (by positivity) h.xone)
  have hs : (H : ℝ) * (1 + Real.log D) + D ≤ 7 * (Y / X^A) := by linarith
  have hsc := mul_le_mul_of_nonneg_right hs hc
  rw [mul_div_assoc]
  linarith

theorem cutoffs {N L : ℕ} (hn : N < L) (hn' : 1 ≤ (N : ℝ))
    {θ B : ℝ} (hθ : 0 < θ) (hb : 0 < B) :
    level N θ ≤ level L θ ∧ period N B ≤ period L B := by
  have hnl : (N : ℝ) ≤ L := by exact_mod_cast hn.le
  exact ⟨Nat.floor_mono (Real.rpow_le_rpow (by positivity) hnl hθ.le),
    Nat.floor_mono (Real.rpow_le_rpow (Real.log_nonneg hn')
      (Real.log_le_log (by linarith) hnl) hb.le)⟩

end Transfer

open Transfer

/-- Arbitrarily strong additive savings at each divisor give a single
bounded nonnegative change of the real source at every good target.
This theorem is an implication. The analytic input is FourierFeasible. -/
theorem FourierFeasible.arithmetic {K : ℕ} {θ : ℝ} (hf : FourierFeasible K θ) :
    Arithmetic K θ := by
  obtain ⟨hθ, C, hc, h⟩ := hf
  refine ⟨hθ, C+1, by positivity, ?_⟩
  intro A B J ha hb hj
  obtain ⟨c, hc', hFourier⟩ := h (saving A B J) (by unfold saving; positivity)
  refine ⟨2 * (1 + 7 * (C+1)), by positivity,
    84 * ((2 : ℝ)^B + 1)^2 * c, by positivity, ?_⟩
  filter_upwards [eventually_scales hθ ha hb, hFourier, eventually_ge_atTop (1 : ℝ)]
    with Y hscale hF hy₁
  obtain ⟨F, hchange, hs⟩ := hF
  have hy := hscale.ypos
  have hx := hscale.xpos
  have hbound (m : ℕ) (hm : m < ⌈2 * Y⌉₊) : |F m| ≤ C + 1 := by
    obtain ⟨hl, hu, _⟩ := hchange.2 m hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨S, hsize, hrows⟩ := finite_transfer
    (Q := period ⌈2 * Y⌉₊ B) (T := Y / Real.log Y ^ A)
    hscale.hpos (by positivity) hchange.1 hbound (by positivity) (by positivity) hs
  refine ⟨S, hsize.trans (bad_le hscale hc' J), ?_⟩
  intro N hn hnS
  obtain ⟨hnL, _, hyn, _⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hnL
  obtain ⟨hd, hq⟩ := cutoffs hn' (hy₁.trans hyn) hθ.1 hb
  exact ⟨shifted N F, changed_admissible hn' hchange,
    rows_mono (hrows N hn' hnS _ hd _ hq) (threshold_le hscale (by positivity))⟩

end FixedLayers

namespace FixedLayers.Transfer

theorem character_at_multiple {M : ℕ} [NeZero M] (k : ZMod M) (d u : ℕ) :
    ZMod.stdAddChar (-(((d * u : ℕ) : ZMod M) * k)) =
      exponential (((-((d : ZMod M) * k)).val : ℝ) / M) u := by
  let j := -((d : ZMod M) * k)
  have hm : -(((d * u : ℕ) : ZMod M) * k) = ((u * j.val : ℕ) : ZMod M) := by
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
    dsimp [j]
    ring
  rw [hm, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  unfold exponential
  change Complex.exp _ = Complex.exp _
  congr 1
  push_cast
  dsimp [j]
  ring

/-- Exact removal of the marked divisor. No wraparound or endpoint
correction is implicit in this identity. -/
theorem marked_identity {M L d : ℕ} [NeZero M] (hL : 0 < L) (hd : 0 < d)
    (k : ZMod M) {F : ℕ → ℝ} (h0 : F 0 = 0) :
    ∑ m ∈ range L, slice d F m * ZMod.stdAddChar (-((m : ZMod M) * k)) =
      ∑ u ∈ Ioc 0 ((L-1)/d), (F (d*u) : ℂ) *
        exponential (((-((d : ZMod M) * k)).val : ℝ) / M) u := by
  let s := (range L).filter (fun m => 0 < m ∧ d ∣ m)
  calc
    _ = ∑ m ∈ s, slice d F m * ZMod.stdAddChar (-((m : ZMod M) * k)) := by
      symm
      refine sum_subset (filter_subset _ _) fun m hm hn => ?_
      by_cases hz : m = 0
      · subst m
        simp [slice, h0]
      · have hnd : ¬d ∣ m := fun h => hn
          (mem_filter.mpr ⟨hm, Nat.pos_of_ne_zero hz, h⟩)
        simp [slice, hnd]
    _ = _ := by
      symm
      refine sum_bij (fun u _ => d * u) ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨hu₁,hu₂⟩ := mem_Ioc.mp hu
        have hle := (Nat.le_div_iff_mul_le hd).mp hu₂
        rw [mul_comm] at hle
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.mul_pos hd hu₁, dvd_mul_right _ _⟩
      · intro u _ v _ he
        exact mul_left_cancel₀ hd.ne' he
      · intro m hm
        obtain ⟨hmL, hm0, hdm⟩ := mem_filter.mp hm
        have hlt := mem_range.mp hmL
        have he := Nat.mul_div_cancel' hdm
        refine ⟨m/d, mem_Ioc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, he⟩
        · by_contra! h
          rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
          omega
        · rw [mul_comm, he]
          omega
      · intro u _
        rw [character_at_multiple, slice, ite_eq_left (dvd_mul_right _ _)]

/-- The real-frequency bound needed for the paper implies the finite
spectrum estimate. It is enough to prove it for one frequency per class. -/
theorem spectrum_of_marked {L D : ℕ} {F : ℕ → ℝ} {U : ℝ}
    (hL : 0 < L) (h0 : F 0 = 0)
    (h : ∀ d ∈ Icc 1 D, ∀ ξ : ℝ,
      ‖∑ u ∈ Ioc 0 ((L-1)/d), (F (d*u) : ℂ) * exponential ξ u‖ ≤ U / d) :
    Spectrum L D F U := by
  intro d hd k
  rw [marked_identity hL (mem_Icc.mp hd).1 k h0]
  exact h d hd _

end FixedLayers.Transfer

namespace FixedLayers

/-- Interface in the variables of the marked exponential-sum estimate.
The real phase may be restricted to the finitely many frequencies selected
by the marked identity. The hypothesis is an analytic input. -/
theorem arithmetic_of_marked {K : ℕ} {θ C : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < C)
    (h : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ F : ℕ → ℝ, ChangeAt K ⌈2 * Y⌉₊ C F ∧
        ∀ d ∈ Icc 1 (level ⌈2 * Y⌉₊ θ), ∀ ξ : ℝ,
          ‖∑ u ∈ Ioc 0 ((⌈2 * Y⌉₊ - 1) / d),
            (F (d*u) : ℂ) * Transfer.exponential ξ u‖ ≤
          c * (2 * Y / d) / Real.log Y ^ T) :
    Arithmetic K θ := by
  apply FourierFeasible.arithmetic
  refine ⟨hθ, C, hc, ?_⟩
  intro T ht
  obtain ⟨c, hc', hf⟩ := h T ht
  refine ⟨2 * c, by positivity, ?_⟩
  filter_upwards [hf, eventually_gt_atTop (0 : ℝ)] with Y hy hy₀
  obtain ⟨F, hchange, hexp⟩ := hy
  refine ⟨F, hchange, Transfer.spectrum_of_marked (Nat.ceil_pos.mpr (by positivity))
    hchange.1 ?_⟩
  intro d hd ξ
  apply (hexp d hd ξ).trans
  exact le_of_eq (by simp only [div_eq_mul_inv]; ring)

end FixedLayers



