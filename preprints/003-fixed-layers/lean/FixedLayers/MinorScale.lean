module

public import FixedLayers.MinorInput
public import FixedLayers.TransferScale

/-! # A common power of the logarithm for all finite losses -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace FixedLayers.Transfer.Minor

open Exclusion

/-- The estimates needed from a profile at a single scale.
The constant H will be a large fixed power of log Y. -/
structure Budget (K : ℕ) (b C : ℝ) (F : Factors) (d R Z : ℕ) (H X : ℝ) : Prop where
  large : 20000 ≤ H
  layers : 2*(K : ℝ) ≤ H
  mult : (K.factorial : ℝ) ≤ H
  bound : 1+C ≤ H
  cpos : 0 < C
  bpos : 0 < b
  dpos : 0 < d
  xpos : 0 < X
  upper : (Z : ℝ) ≤ X
  log : 1 + Real.log (2*X) ≤ H
  window : ∀ u ∈ Ioc R Z, 1 < d*u ∧ 1 ≤ Real.log (d*u : ℕ)
  support : ∀ u ∈ Ioc R Z, ∀ p : ℕ, b ≤ coord (d*u) p →
    1 ≤ Real.log p ∧ H^64 ≤ (p : ℝ)
  shape : Shape K b C F
  regular : ∀ m, 1 ≤ m → m ≤ K → ∀ x ∈ simplex m, ∀ y ∈ simplex m,
    (∀ i, b ≤ x i) → (∀ i, b ≤ y i) →
      |F m x - F m y| ≤ H * ∑ i, |x i - y i|

variable {K d R Z : ℕ} {b C γ θ H X : ℝ} {F : Factors}

theorem Budget.pos (h : Budget K b C F d R Z H X) : 0 < H := by linarith [h.large]
theorem Budget.one (h : Budget K b C F d R Z H X) : 1 ≤ H := by linarith [h.large]

theorem Budget.log_le (h : Budget K b C F d R Z H X) : Real.log X ≤ H :=
  (Real.log_le_log h.xpos (by linarith [h.xpos] : X ≤ 2*X)).trans (by linarith [h.log])

theorem Budget.fac (h : Budget K b C F d R Z H X) {j : ℕ} (hj : j ≤ K) :
    (j.factorial : ℝ) ≤ H := (Nat.cast_le.mpr (Nat.factorial_le hj)).trans h.mult

theorem log_power (A : ℝ) (ha : 0 < A) :
    Tendsto (fun Y : ℝ => Real.log Y ^ A) atTop atTop :=
  (tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop

theorem support_scale (hb : 0 < b) (A : ℝ) :
    ∀ᶠ Y : ℝ in atTop, 1 ≤ b * (Real.log Y/2) ∧ (Real.log Y ^ A)^64 ≤ Real.exp (b*(Real.log Y/2)) := by
  have he := eventually_twice_log (show 1-b/2 < 1 by linarith) (A*64)
  filter_upwards [he, Real.tendsto_log_atTop.eventually_ge_atTop (2/b),
    eventually_gt_atTop (1 : ℝ)] with Y h hl hy
  have hp : 0 < Y := by linarith
  have hlog := Real.log_pos hy
  constructor
  · linarith [(div_le_iff₀ hb).mp hl]
  rw [← Real.rpow_mul_natCast hlog.le]
  norm_num
  rw [show b * (Real.log Y / 2) = Real.log Y * (b/2) by ring,
    ← Real.rpow_def_of_pos hp]
  have ht : 0 < Y ^ (1-b/2) := Real.rpow_pos_of_pos hp _
  apply le_of_mul_le_mul_left _ ht
  rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  have h' := (le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).mp h
  nlinarith [mul_nonneg ht.le (Real.rpow_pos_of_pos hlog (A*64)).le]

theorem eventually_budget {G : ℝ → Factors} (hθ : 0 < θ) (ht : θ < γ) (hg : γ < 1)
    (p : AnalyticProfile K b C γ G) {T : ℝ} (hT : 0 < T) :
    ∃ A : ℝ, 0 < A ∧ T ≤ A ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ d ∈ Icc 1 (level ⌈2*Y⌉₊ θ),
        Budget K b C (G Y) d (lowerCut Y T d) (upperCut Y d) (Real.log Y ^ A) (2*Y/d) := by
  obtain ⟨c,D,hc,hD,hreg⟩ := p.regular
  let A := T+D+2
  have ha : 0 < A := by unfold A; linarith
  refine ⟨A,ha,by unfold A; linarith,?_⟩
  have lim := log_power A ha
  filter_upwards [eventually_arcScale hθ ht hg T, p.shape, hreg, support_scale p.cutoff_pos A,
    lim.eventually_ge_atTop 20000, lim.eventually_ge_atTop (2*K),
    lim.eventually_ge_atTop K.factorial, lim.eventually_ge_atTop (1+C),
    Real.tendsto_log_atTop.eventually_ge_atTop c, Real.tendsto_log_atTop.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 + Real.log 4)]
    with Y hscale hs hr hb hh hk hf hC hcy hy hy'
  intro d hd
  have sc := hscale d hd
  have hdp := sc.dpos
  have hyp : 0 < Y := by linarith [sc.y]
  have hl : 0 < Real.log Y := by linarith
  have hX : 0 < 2*Y/d := by positivity
  have hw (u : ℕ) (hu : u ∈ Ioc (lowerCut Y T d) (upperCut Y d)) :
      Real.log Y/2 ≤ Real.log (d*u : ℕ) := by
    rw [Nat.cast_mul]
    exact sc.lower_log _ (by exact_mod_cast (mem_Ioc.mp hu).1)
  refine ⟨hh,hk,hf,hC,p.bound_pos,p.cutoff_pos,hdp,hX,sc.upper_le,?_,?_,?_,hs,?_⟩
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdp
    have hx := div_le_self (by linarith : 0 ≤ 2*Y) hd1
    have hlog := Real.log_le_log (by positivity : 0 < 2*(2*Y/d))
      (by linarith : 2*(2*Y/d) ≤ 4*Y)
    rw [Real.log_mul (by norm_num) hyp.ne'] at hlog
    have hsq : Real.log Y ^ (2 : ℕ) ≤ Real.log Y ^ A := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le sc.log_one (by norm_num; unfold A; linarith)
    nlinarith
  · intro u hu
    have h := hw u hu
    have hp : 0 < u := (Nat.zero_le _).trans_lt (mem_Ioc.mp hu).1
    have hdu : 1 < (↑(d*u) : ℝ) :=
      (Real.log_pos_iff (by positivity)).mp (by linarith)
    exact ⟨by exact_mod_cast hdu,by linarith⟩
  · intro u hu q hq
    have h := hw u hu
    have hq' := (le_div_iff₀ (by linarith : 0 < Real.log (d*u : ℕ))).mp hq
    have hv := (mul_le_mul_of_nonneg_left h p.cutoff_pos.le).trans hq'
    have hlog := hb.1.trans hv
    have hpos : (0 : ℝ) < q := by
      by_contra! hm
      have hzero := le_antisymm hm (Nat.cast_nonneg _)
      rw [hzero,Real.log_zero] at hlog
      norm_num at hlog
    exact ⟨hlog,hb.2.trans ((Real.exp_le_exp.mpr hv).trans (Real.exp_log hpos).le)⟩
  · intro m hm hm' x hx y hy'' hx' hy'''
    refine (hr m hm hm' x hx y hy'' hx' hy''').trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hpow := Real.rpow_le_rpow_of_exponent_le sc.log_one
      (show D+1 ≤ A by unfold A; linarith)
    rw [Real.rpow_add_one hl.ne', mul_comm] at hpow
    exact (mul_le_mul_of_nonneg_right hcy (by positivity)).trans hpow

end FixedLayers.Transfer.Minor
