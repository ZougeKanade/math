module

public import FixedLayers.TransferArcs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform scales for real and integer products

The lower endpoint is rounded down. A factor of two is reserved before
rounding so that the logarithmic bounds apply to real integration variables.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace FixedLayers.Transfer

structure ArcScale (Y T γ : ℝ) (d : ℕ) : Prop where
  y : 2 ≤ Y
  log_one : 1 ≤ Real.log Y
  dpos : 0 < d
  lower_one : 1 ≤ lowerCut Y T d
  upper_le : (upperCut Y d : ℝ) ≤ 2*Y/d
  lower_log : ∀ u : ℝ, (lowerCut Y T d : ℝ) < u → Real.log Y / 2 ≤ Real.log (d*u)
  mark_le : ∀ u : ℝ, (lowerCut Y T d : ℝ) < u → Real.log d / Real.log (d*u) ≤ γ

theorem eventually_twice_log {σ : ℝ} (hσ : σ < 1) (T : ℝ) :
    ∀ᶠ Y : ℝ in atTop, 2 * Y ^ σ ≤ Y / Real.log Y ^ T := by
  have ho := (isLittleO_log_rpow_rpow_atTop T (sub_pos.mpr hσ)).bound
    (show 0 < (1 : ℝ) / 2 by norm_num)
  filter_upwards [ho, eventually_ge_atTop (2 : ℝ)] with Y h hy
  have hy' : 0 < Y := by linarith
  have hx : 0 < Real.log Y := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_sub hy', Real.rpow_one] at h
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * Y ^ σ)).trans_eq
  field_simp

theorem eventually_divisor_le {θ τ : ℝ} (hθ : 0 < θ) (ht : θ < τ) :
    ∀ᶠ Y : ℝ in atTop, ∀ d ∈ Icc 1 (level ⌈2*Y⌉₊ θ), (d : ℝ) ≤ Y ^ τ := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop
    (θ * Real.log 3 / (τ - θ))] with Y hy hx
  have hy' : 0 < Y := by linarith
  have hceil : (⌈2*Y⌉₊ : ℝ) ≤ 3*Y := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*Y)
    linarith
  intro d hd
  have h₁ : (d : ℝ) ≤ (⌈2*Y⌉₊ : ℝ)^θ :=
    (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le (by positivity))
  apply (h₁.trans (Real.rpow_le_rpow (by positivity) hceil hθ.le)).trans
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) hy'.ne',
      Real.log_rpow hy']
  linarith [(div_le_iff₀ (sub_pos.mpr ht)).mp hx]

theorem eventually_log_le_quotient {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < 1) (T : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ d ∈ Icc 1 (level ⌈2*Y⌉₊ θ), Real.log Y ^ T ≤ 2*Y/d := by
  obtain ⟨τ,ht,ht'⟩ := exists_between hθ
  filter_upwards [eventually_divisor_le hθ₀ ht, eventually_twice_log ht' T,
    eventually_ge_atTop (2 : ℝ)] with Y hd hw hy
  have hx : 0 < Real.log Y := Real.log_pos (by linarith)
  intro d h
  have hp : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp h).1
  apply (le_div_iff₀ hp).mpr
  have h₁ := mul_le_mul_of_nonneg_right (hd d h) (by positivity : 0 ≤ Real.log Y ^ T)
  linarith [(le_div_iff₀ (by positivity : 0 < Real.log Y ^ T)).mp hw]

theorem upperCut_le {Y : ℝ} (hy : 0 < Y) (d : ℕ) :
    (upperCut Y d : ℝ) ≤ 2*Y/d := by
  apply Nat.cast_div_le.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp := Nat.ceil_pos.mpr (by positivity : 0 < 2*Y)
  rw [Nat.cast_sub (show 1 ≤ ⌈2*Y⌉₊ from hp), Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*Y)]

theorem eventually_arcScale {θ γ : ℝ} (hθ : 0 < θ) (hθγ : θ < γ) (hγ : γ < 1) (T : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ d ∈ Icc 1 (level ⌈2*Y⌉₊ θ), ArcScale Y T γ d := by
  have hg : 0 < γ := hθ.trans hθγ
  obtain ⟨σ,hσ,hσ'⟩ := exists_between (max_lt (by norm_num : (1:ℝ)/2 < 1)
    ((div_lt_one hg).mpr hθγ))
  have hhalf := (max_lt_iff.mp hσ).1
  have hs : θ < σ*γ := (div_lt_iff₀ hg).mp (max_lt_iff.mp hσ).2
  have hs' : σ*γ ≤ σ := mul_le_of_le_one_right (by linarith) hγ.le
  filter_upwards [eventually_divisor_le hθ hs, eventually_twice_log hσ' (T+3),
    eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with Y hd hw hy hx
  have hp : 0 < Y := by linarith
  intro d h
  have hd' : 0 < d := (mem_Icc.mp h).1
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd'
  have h₁ : (d : ℝ) ≤ Y ^ σ :=
    (hd d h).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hs')
  have hw' := (div_le_iff₀ hd₀).mp
    (Nat.lt_floor_add_one (Y / Real.log Y ^ (T+3) / d)).le
  have hr : Y ^ σ ≤ (lowerCut Y T d : ℝ) * d := by
    unfold lowerCut
    linarith
  have hr' : 1 ≤ lowerCut Y T d := by
    have hh := le_of_mul_le_mul_right (show 1 * (d : ℝ) ≤ (lowerCut Y T d : ℝ) * d by
      rw [one_mul]; exact h₁.trans hr) hd₀
    exact_mod_cast hh
  have hl (u : ℝ) (hu : (lowerCut Y T d : ℝ) < u) :
      σ * Real.log Y ≤ Real.log (d*u) := by
    rw [← Real.log_rpow hp]
    apply Real.log_le_log (by positivity)
    rw [mul_comm (d : ℝ)]
    exact hr.trans (mul_le_mul_of_nonneg_right hu.le hd₀.le)
  have half (u : ℝ) (hu : (lowerCut Y T d : ℝ) < u) :
      Real.log Y / 2 ≤ Real.log (d*u) := by
    linarith [hl u hu,mul_le_mul_of_nonneg_right hhalf.le (by linarith : 0 ≤ Real.log Y)]
  refine ⟨hy,hx,hd',hr',upperCut_le hp d,half,fun u hu => ?_⟩
  apply (div_le_iff₀ (by linarith [half u hu])).mpr
  have hh := Real.log_le_log hd₀ (hd d h)
  rw [Real.log_rpow hp] at hh
  linarith [mul_le_mul_of_nonneg_left (hl u hu) hg.le]

end FixedLayers.Transfer

