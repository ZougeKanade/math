module

public import FixedLayers.MajorInput
public import FixedLayers.MajorDiscrepancy
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# A precise prime progression input and uniform rescaling

The imported predicate is the version of the Siegel--Walfisz estimate with
the elementary correction terms left in place. This file proves a consequence
of that predicate. It does not prove the prime progression estimate itself.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology

namespace FixedLayers.Major

def coeff (q b n : ℕ) : ℝ :=
  if n % q = b then if n.Prime then Real.log n else 0 else 0

theorem coeff_sum (q b N : ℕ) :
    (∑ n ∈ Icc 0 N, coeff q b n) = classMass (N+1) q b := by
  rw [classMass,Nat.range_succ_eq_Icc_zero,sum_filter]
  rfl

/-- Powers of the logarithm are eventually dominated by any positive power. -/
theorem log_power_le {d : ℝ} (hd : 0 < d) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A ≤ x ^ d := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop A hd).bound (by norm_num : (0 : ℝ) < 1),
    eventually_gt_atTop (1 : ℝ)] with x h hx
  have hl := Real.log_pos hx
  have hx0 := zero_lt_one.trans hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl.le _),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _),one_mul] using h

private theorem integer_error (sw : LogSW) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, ∀ q b : ℕ, 0 < q → (q : ℝ) ≤ Real.log N ^ B →
      b < q → b.Coprime q →
      |classMass (N+1) q b - (N : ℝ) / q.totient| ≤ M * N / Real.log N ^ A := by
  obtain ⟨M,hM,u,_,h⟩ := sw A B hA hB
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨M + 1/Real.log 2 + 2,by positivity,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_ge_atTop u, ht.eventually_gt_atTop 1,
    ht.eventually (log_power_le zero_lt_one B),
    ht.eventually (log_power_le zero_lt_one (A+2)),
    ht.eventually (log_power_le (by norm_num : (0 : ℝ) < 1/2) (A+1))]
      with N hu hn hqN h2 h1
  intro q b hq hq' hb hcop
  have hn0 := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  have hla := Real.rpow_pos_of_pos hl A
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [Real.rpow_one] at hqN
  have hqlog := Real.log_le_log hq0 (hq'.trans hqN)
  have hp : (2:ℝ)^Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 from
      (show 0 < N by exact_mod_cast hn0).ne')
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hlog
  have hbnd : (Nat.log 2 N : ℝ) * Real.log q * Real.log N ^ A ≤ 1/Real.log 2 * N := by
    rw [Real.rpow_add hl,Real.rpow_two,Real.rpow_one] at h2
    have hu' := mul_le_mul_of_nonneg_left hqlog (show 0 ≤ (Nat.log 2 N : ℝ) by positivity)
    have hv := mul_le_mul_of_nonneg_right hlog hl.le
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hl2]
    nlinarith only [mul_le_mul_of_nonneg_right hu' (mul_nonneg hla.le hl2.le),
      mul_le_mul_of_nonneg_right hv hla.le,h2]
  have hsq : Real.sqrt N * Real.log N * Real.log N ^ A ≤ N := by
    rw [Real.rpow_add hl,Real.rpow_one,← Real.sqrt_eq_rpow] at h1
    nlinarith only [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg N),Real.sq_sqrt hn0.le]
  apply (h N q b hu hq hq' hb hcop).trans
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ hla, add_mul, add_mul, div_mul_cancel₀ _ hla.ne']
  linarith

private theorem floor_scale {t : ℝ} (ht : 4 ≤ t) :
    Real.log t ≤ 2 * Real.log ⌊t⌋₊ := by
  have h : t < (⌊t⌋₊ : ℝ)+1 := Nat.lt_floor_add_one t
  have hp : 0 < (⌊t⌋₊ : ℝ) := by linarith
  have hn : 3 ≤ (⌊t⌋₊ : ℝ) := by linarith
  have hs : t ≤ (⌊t⌋₊ : ℝ)^2 := by
    nlinarith only [h,hn,mul_le_mul_of_nonneg_left hn hp.le]
  have hh := Real.log_le_log (by linarith : 0 < t) hs
  rw [Real.log_pow] at hh
  simpa using hh

/-- Rescaled SW on the entire logarithmic half-line x ≥ c log Y.
All powers lost in passing from the original scale are absorbed by choosing
the two exponents in the input theorem last. -/
theorem scaled_error (sw : LogSW) {A B c : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop, ∀ t : ℝ, 0 < t → c * Real.log Y ≤ Real.log t →
      ∀ q b : ℕ, 0 < q → (q : ℝ) ≤ Real.log Y ^ B → b < q → b.Coprime q →
        |(∑ n ∈ Icc 0 ⌊t⌋₊, coeff q b n) - t * (1/(q.totient : ℝ))| ≤
          (1/Real.log Y^A)*t := by
  obtain ⟨M,hM,hm⟩ := integer_error sw (show 0 < 2*(A+1) by positivity) (show 0 < 2*B by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hm
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 (log_power_le zero_lt_one (2*(A+1)))
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (M+1),
    Real.tendsto_log_atTop.eventually_ge_atTop (4/c^2),
    (Real.tendsto_log_atTop.const_mul_atTop hc).eventually_ge_atTop
      (Real.log (max 4 (max ((N : ℝ)+2) (Z+2))))]
    with Y hy hM' hc' hcut
  intro t ht hlt q b hq hq' hb hcop
  have ht' : max 4 (max ((N : ℝ)+2) (Z+2)) ≤ t :=
    (Real.log_le_log_iff (by positivity) ht).mp (hcut.trans hlt)
  have hfloor := Nat.lt_floor_add_one t
  have h4 := (max_le_iff.mp ht').1
  obtain ⟨hN',hZ'⟩ := max_le_iff.mp (max_le_iff.mp ht').2
  have hn : N ≤ ⌊t⌋₊ := by exact_mod_cast (show (N : ℝ) ≤ ⌊t⌋₊ by linarith)
  have hn1 : 1 < (⌊t⌋₊ : ℝ) := by linarith
  have hl := Real.log_pos hn1
  have hy0 := zero_lt_one.trans_le hy
  have hscale : Real.log Y ≤ Real.log ⌊t⌋₊ ^ 2 := by
    have h1 := (div_le_iff₀ (by positivity : 0 < c^2)).mp hc'
    have h2 := floor_scale h4
    have h3 := pow_le_pow_left₀ (mul_pos hc hy0).le (hlt.trans h2) 2
    nlinarith only [h3,mul_le_mul_of_nonneg_right h1 hy0.le]
  have hp (a : ℝ) (ha : 0 ≤ a) : Real.log Y ^ a ≤ Real.log ⌊t⌋₊ ^ (2*a) := by
    rw [Real.rpow_mul hl.le,Real.rpow_two]
    exact Real.rpow_le_rpow hy0.le hscale ha
  have hpow := hp (A+1) (by positivity)
  rw [Real.rpow_add hy0,Real.rpow_one] at hpow
  have hlarge := hZ (⌊t⌋₊ : ℝ) (by linarith)
  rw [Real.rpow_one] at hlarge
  have hden := Real.rpow_pos_of_pos hl (2*(A+1))
  have hya := Real.rpow_pos_of_pos hy0 A
  have hv : 1 ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hv0 := zero_lt_one.trans_le hv
  rw [coeff_sum,mul_one_div,one_div,inv_mul_eq_div]
  apply (abs_sub_le _ ((⌊t⌋₊ : ℝ) / q.totient) _).trans
  apply (add_le_add_left (hN _ hn q b hq (hq'.trans (hp B hB.le)) hb hcop) _).trans
  have herr : |(⌊t⌋₊ : ℝ)/q.totient - t/q.totient| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_pos hv0,div_le_iff₀ hv0,abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht.le))]
    linarith
  apply (add_le_add_right herr _).trans
  rw [show M*(⌊t⌋₊ : ℝ)/Real.log ⌊t⌋₊ ^ (2*(A+1)) + 1 =
    (M*(⌊t⌋₊ : ℝ)+Real.log ⌊t⌋₊ ^ (2*(A+1)))/Real.log ⌊t⌋₊ ^ (2*(A+1)) by field_simp,
    div_le_div_iff₀ hden hya]
  have hterm := mul_le_mul_of_nonneg_left hM' hya.le
  have he := mul_le_mul_of_nonneg_left (hterm.trans hpow) (Nat.cast_nonneg ⌊t⌋₊)
  have haux := mul_le_mul_of_nonneg_right hlarge hya.le
  nlinarith only [he,haux,mul_le_mul_of_nonneg_right (Nat.floor_le ht.le) hden.le]

end FixedLayers.Major

end

/-!
# Partial summation on a positive real interval

Only the unweighted prefix discrepancy for the input sequence c is assumed.
The application takes c to be log p in one reduced residue class.
-/

noncomputable section
open MeasureTheory Finset Filter

namespace FixedLayers.Major

theorem reciprocal_error (c : ℕ → ℝ) {a b δ m : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, |(∑ n ∈ Icc 0 ⌊t⌋₊, c n) - t*m| ≤ δ*t) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℝ)⁻¹ * c n) - m * Real.log (b/a)| ≤
      δ * (2 + Real.log (b/a)) := by
  let W := fun t : ℝ => ∑ n ∈ Icc 0 ⌊t⌋₊, c n
  have hb := ha.trans_le hab
  have hp : ∀ t ∈ Set.Icc a b, 0 < t := fun _ ht => ha.trans_le ht.1
  have hd : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x => x⁻¹) t :=
    fun t ht => differentiableAt_id.inv (hp t ht).ne'
  have hi : IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc a b) := by
    rw [deriv_inv']
    exact ((continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero _ (hp t ht).ne').neg.integrableOn_Icc
  have hu : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc a b) :=
    ((continuousOn_id.inv₀ fun t ht => (hp t ht).ne').integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hv : IntegrableOn (fun t => deriv (fun x : ℝ => x⁻¹) t * W t) (Set.Ioc a b) :=
    (integrableOn_mul_sum_Icc c (m := 0) ha.le hi).mono_set Set.Ioc_subset_Icc_self
  have hmain : (∫ t in Set.Ioc a b, t⁻¹) = Real.log (b/a) := by
    rw [← intervalIntegral.integral_of_le hab]
    exact integral_inv_of_pos ha hb
  have hend (t : ℝ) (ht : t ∈ Set.Icc a b) : |t⁻¹ * W t - m| ≤ δ := by
    have ht' := hp t ht
    rw [show t⁻¹ * W t - m = (W t - t*m)/t by field_simp <;> ring,abs_div,abs_of_pos ht']
    exact (div_le_iff₀ ht').mpr (h t ht)
  have he : |∫ t in Set.Ioc a b, (deriv (fun x : ℝ => x⁻¹) t * W t + m*t⁻¹)| ≤
      δ * Real.log (b/a) := by
    rw [← hmain, ← integral_const_mul, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hu.const_mul δ)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Set.Ioc_subset_Icc_self ht
    have ht0 := hp t ht'
    rw [Real.norm_eq_abs,deriv_inv,
      show -(t^2)⁻¹ * W t + m*t⁻¹ = -(t⁻¹ * W t - m)*t⁻¹ by field_simp <;> ring,
      abs_mul,abs_neg,abs_of_pos (inv_pos.mpr ht0)]
    exact mul_le_mul_of_nonneg_right (hend t ht') (inv_nonneg.mpr ht0.le)
  rw [integral_add hv (hu.const_mul m), integral_const_mul, hmain] at he
  rw [sum_mul_eq_sub_sub_integral_mul c ha.le hab hd hi]
  change |b⁻¹ * W b - a⁻¹ * W a -
    (∫ t in Set.Ioc a b, deriv (fun x : ℝ => x⁻¹) t * W t) - m * Real.log (b/a)| ≤ _
  rcases abs_le.mp (hend a ⟨le_rfl,hab⟩) with ⟨ha₁,ha₂⟩
  rcases abs_le.mp (hend b ⟨hab,le_rfl⟩) with ⟨hb₁,hb₂⟩
  rcases abs_le.mp he with ⟨he₁,he₂⟩
  rw [abs_le]
  constructor <;> linarith

end FixedLayers.Major

end

/-! # Bookkeeping for nonnegative powers, sums and products at infinity -/

noncomputable section
open Filter

namespace FixedLayers.Major

def Growth (f : ℝ → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ X : ℝ in atTop, 0 ≤ f X ∧ f X ≤ X^D

namespace Growth

variable {f g : ℝ → ℝ}

theorem const {c : ℝ} (h : 0 ≤ c) : Growth (fun _ => c) :=
  ⟨1,zero_le_one,(eventually_ge_atTop c).mono fun _ hx => ⟨h,by simpa using hx⟩⟩

theorem rpow {d : ℝ} (hd : 0 ≤ d) : Growth (fun X => X^d) :=
  ⟨d,hd,(eventually_ge_atTop (0 : ℝ)).mono fun _ hx => ⟨Real.rpow_nonneg hx _,le_rfl⟩⟩

theorem variable_bound : Growth (fun X => X) := by
  simpa using rpow zero_le_one

theorem mul (hf : Growth f) (hg : Growth g) : Growth (fun X => f X * g X) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  filter_upwards [hf,hg,eventually_gt_atTop (0 : ℝ)] with X h k hx
  rw [Real.rpow_add hx]
  exact ⟨mul_nonneg h.1 k.1,mul_le_mul h.2 k.2 k.1 (Real.rpow_nonneg hx.le _)⟩

theorem add (hf : Growth f) (hg : Growth g) : Growth (fun X => f X + g X) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨max a b + 1,by positivity,?_⟩
  filter_upwards [hf,hg,eventually_ge_atTop (2 : ℝ)] with X h k hx
  have hx' : 1 ≤ X := by linarith
  have hx0 := zero_lt_one.trans_le hx'
  rw [Real.rpow_add hx0,Real.rpow_one]
  refine ⟨add_nonneg h.1 k.1,?_⟩
  have hh := h.2.trans (Real.rpow_le_rpow_of_exponent_le hx' (le_max_left a b))
  have hk := k.2.trans (Real.rpow_le_rpow_of_exponent_le hx' (le_max_right a b))
  nlinarith [Real.rpow_nonneg hx0.le (max a b)]

theorem pow (hf : Growth f) (n : ℕ) : Growth (fun X => f X ^ n) := by
  induction n with
  | zero => simpa using const zero_le_one
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

theorem save (hf : Growth f) {T : ℝ} (hT : 0 < T) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop, f X / X^A ≤ 1 / X^T := by
  obtain ⟨d,hd,he⟩ := hf
  refine ⟨d+T,by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with X h hx
  rw [Real.rpow_add hx,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right h.2 (by positivity)

end Growth
end FixedLayers.Major

end

/-!
# Prime measures on the logarithmic axis

Each reduced residue class gets atoms log p / p. The continuous comparison
measure is ordinary length divided by the totient. No uniformity in all
moduli is assumed beyond the precise progression input.
-/

noncomputable section
open MeasureTheory Finset Filter
open scoped ENNReal Classical

namespace FixedLayers.Major

variable {H U : ℝ} {q b p : ℕ}

def primes (H U : ℝ) (q b : ℕ) : Finset ℕ :=
  (Ioc ⌊Real.exp H⌋₊ ⌊Real.exp U⌋₊).filter (fun p => p % q = b ∧ p.Prime)

def atom (p : ℕ) : ℝ := (p : ℝ)⁻¹ * Real.log p

def mass (q : ℕ) : ℝ := 1/(q.totient : ℝ)

def discrete (H U : ℝ) (q b : ℕ) : Measure ℝ :=
  ∑ p ∈ primes H U q b, (atom p).toNNReal • Measure.dirac (Real.log p)

def continuous (H U : ℝ) (q : ℕ) : Measure ℝ :=
  (mass q).toNNReal • (volume.restrict (Set.Ioc H U))

instance (H U : ℝ) (q b : ℕ) : IsFiniteMeasure (discrete H U q b) := by
  unfold discrete
  infer_instance

instance (H U : ℝ) (q : ℕ) : IsFiniteMeasure (continuous H U q) := by
  unfold continuous
  infer_instance

theorem mem_primes :
    p ∈ primes H U q b ↔ Real.log p ∈ Set.Ioc H U ∧ p % q = b ∧ p.Prime := by
  rw [primes,mem_filter,mem_Ioc,Nat.floor_lt (Real.exp_pos _).le,
    Nat.le_floor_iff (Real.exp_pos _).le]
  by_cases hp : p.Prime
  · have h : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    rw [← Real.lt_log_iff_exp_lt h,← Real.log_le_iff_le_exp h]
    rfl
  · simp [hp]

theorem mass_nonneg (q : ℕ) : 0 ≤ mass q := by unfold mass; positivity

theorem mass_le_one (hq : 0 < q) : mass q ≤ 1 :=
  by
    rw [mass, one_div]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hq)

theorem atom_nonneg (hp : p.Prime) : 0 ≤ atom p :=
  mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

theorem integral_discrete {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : ℝ → V) :
    (∫ t, f t ∂discrete H U q b) =
      ∑ p ∈ primes H U q b, atom p • f (Real.log p) := by
  unfold discrete
  rw [integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure_nnreal)]
  refine sum_congr rfl fun p hp => ?_
  rw [integral_smul_nnreal_measure,integral_dirac]
  change ((atom p).toNNReal : ℝ) • f _ = _
  rw [Real.coe_toNNReal _ (atom_nonneg (mem_primes.mp hp).2.2)]

theorem integral_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) :
    (∫ t, f t ∂continuous H U q) = mass q • ∫ t in Set.Ioc H U, f t := by
  unfold continuous
  rw [integral_smul_nnreal_measure]
  change ((mass q).toNNReal : ℝ) • (∫ t in Set.Ioc H U, f t) = mass q • (∫ t in Set.Ioc H U, f t)
  rw [Real.coe_toNNReal _ (mass_nonneg q)]

theorem prefix_discrete (t : ℝ) :
    (discrete H U q b).real (Set.Iic t) =
      ∑ n ∈ Ioc ⌊Real.exp H⌋₊ ⌊Real.exp (min U t)⌋₊, (n : ℝ)⁻¹ * coeff q b n := by
  have he : (primes H U q b).filter (fun p : ℕ => Real.log p ≤ t) = primes H (min U t) q b := by
    ext p
    simp only [mem_filter,mem_primes,Set.mem_Ioc,le_min_iff]
    tauto
  rw [← integral_indicator_one measurableSet_Iic,integral_discrete]
  calc
    _ = ∑ p ∈ (primes H U q b).filter (fun p : ℕ => Real.log p ≤ t), atom p := by
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : Real.log p ≤ t <;> simp [h]
    _ = _ := by
      rw [he,primes,sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : p % q = b <;> by_cases hp : p.Prime <;> simp [coeff,atom,h,hp]

theorem prefix_continuous (t : ℝ) :
    (continuous H U q).real (Set.Iic t) = mass q * max (min U t-H) 0 := by
  rw [← integral_indicator_one measurableSet_Iic,integral_continuous,smul_eq_mul,
    integral_indicator_one measurableSet_Iic,measureReal_restrict_apply measurableSet_Iic]
  have he : Set.Iic t ∩ Set.Ioc H U = Set.Ioc H (min U t) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioc,le_min_iff]
    tauto
  rw [he,Real.volume_real_Ioc]

theorem continuous_mass (hH : 0 ≤ H) (hU : H ≤ U) (hq : 0 < q) :
    (continuous H U q).real Set.univ ≤ U := by
  rw [← integral_indicator_one MeasurableSet.univ,integral_continuous,smul_eq_mul,
    integral_indicator_one MeasurableSet.univ,measureReal_restrict_apply MeasurableSet.univ,
    Set.univ_inter,Real.volume_real_Ioc_of_le hU]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hU) (mass_le_one hq)).trans (by linarith)

theorem measures_close {δ : ℝ} (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hU : H ≤ U)
    (hw : ∀ t : ℝ, Real.exp H ≤ t →
      |(∑ n ∈ Icc 0 ⌊t⌋₊, coeff q b n) - t*mass q| ≤ δ*t) :
    Close (discrete H U q b) (continuous H U q) (2*(δ*(2+U))) := by
  have hu := hH.trans hU
  apply close_of_prefix (by positivity)
  intro t
  rw [prefix_discrete,prefix_continuous]
  rcases le_total H (min U t) with h|h
  · have h' := Real.exp_le_exp.mpr h
    have he := reciprocal_error (coeff q b) (Real.exp_pos H) h' (fun x hx => hw x hx.1)
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp] at he
    rw [max_eq_left (sub_nonneg.mpr h)]
    exact he.trans (mul_le_mul_of_nonneg_left (by linarith [min_le_left U t]) hδ)
  · rw [Ioc_eq_empty_of_le (Nat.floor_mono (Real.exp_le_exp.mpr h)),sum_empty,
      max_eq_right (sub_nonpos.mpr h),mul_zero,sub_self,abs_zero]
    positivity

end FixedLayers.Major

end

/-! # Product integrals for the prime atoms and the flat reference -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal NNReal Classical

namespace FixedLayers.Major

variable {H U : ℝ} {q j : ℕ}

def logs (v : Fin j → ℕ) : Fin j → ℝ := fun i => Real.log (v i)

def classTuples (H U : ℝ) (q : ℕ) (b : Fin j → ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset fun i => primes H U q (b i)

theorem discrete_pi (b : Fin j → ℕ) :
    Measure.pi (fun i => discrete H U q (b i)) =
      ∑ v ∈ classTuples H U q b, (∏ i, (atom (v i)).toNNReal) • Measure.dirac (logs v) := by
  apply Measure.pi_eq
  intro s _
  simp only [discrete,_root_.sum_apply,Measure.smul_apply,Measure.dirac_apply,classTuples]
  rw [prod_univ_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : ∀ i, logs v i ∈ s i
  · have he : logs v ∈ Set.univ.pi s := fun i _ => h i
    rw [Set.indicator_of_mem he]
    simp [logs] at h
    simp [h,ENNReal.smul_def]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have he : logs v ∉ Set.univ.pi s := fun hm => hi (hm i (Set.mem_univ _))
    rw [Set.indicator_of_notMem he,smul_zero]
    symm
    exact prod_eq_zero (mem_univ i) (by simp [logs] at hi; simp [hi])

theorem discrete_pi_integral (b : Fin j → ℕ) (f : (Fin j → ℝ) → ℂ) :
    (∫ x, f x ∂Measure.pi (fun i => discrete H U q (b i))) =
      ∑ v ∈ classTuples H U q b, ((∏ i, atom (v i) : ℝ) : ℂ) * f (logs v) := by
  rw [discrete_pi,integral_finsetSum_measure (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure_nnreal)]
  refine sum_congr rfl fun v hv => ?_
  rw [integral_smul_nnreal_measure,integral_dirac]
  have he : ∀ i, ((atom (v i)).toNNReal : ℝ) = atom (v i) := fun i =>
    Real.coe_toNNReal _ (atom_nonneg (mem_primes.mp (Fintype.mem_piFinset.mp hv i)).2.2)
  change ((∏ i, (atom (v i)).toNNReal : ℝ≥0) : ℝ) • f _ = _
  simp only [NNReal.coe_prod,he,Complex.real_smul]

theorem continuous_pi :
    Measure.pi (fun _ : Fin j => continuous H U q) =
      (mass q).toNNReal ^ j •
        (volume.restrict (Set.univ.pi fun _ : Fin j => Set.Ioc H U)) := by
  change Measure.pi _ = _ • (Measure.pi (fun _ : Fin j => volume)).restrict _
  rw [Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s _
  simp only [continuous, Measure.smul_apply, Measure.pi_pi]
  simp [ENNReal.smul_def, prod_mul_distrib]

theorem continuous_pi_integral (f : (Fin j → ℝ) → ℂ)
    (h : ∀ x, x ∉ Set.univ.pi (fun _ : Fin j => Set.Ioc H U) → f x = 0) :
    (∫ x, f x ∂Measure.pi (fun _ : Fin j => continuous H U q)) =
      (1/(q.totient : ℂ))^j * ∫ x, f x := by
  rw [continuous_pi,integral_smul_nnreal_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero h]
  change ((((mass q).toNNReal ^ j : ℝ≥0) : ℝ) • (∫ x, f x)) =
    (1/(q.totient : ℂ))^j * (∫ x, f x)
  rw [NNReal.coe_pow,Real.coe_toNNReal _ (mass_nonneg q),Complex.real_smul,mass]
  push_cast <;> rfl

end FixedLayers.Major

end
