module

public import FixedLayers.BernsteinEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Rapid decay of the finite mixture error -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace FixedLayers.Projection

def Rapid (f : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, Tendsto (fun n : ℕ => (n : ℝ)^m * f n) atTop (𝓝 0)

theorem Rapid.add {f g} (hf : Rapid f) (hg : Rapid g) : Rapid (fun n => f n + g n) := by
  intro m
  simpa only [mul_add, add_zero] using (hf m).add (hg m)

theorem Rapid.sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Rapid (f i)) : Rapid (fun n => ∑ i ∈ s, f i n) := by
  intro m
  simpa only [mul_sum, sum_const_zero] using
    (tendsto_finsetSum s (fun i hi => h i hi m))

theorem Rapid.scale {f} (hf : Rapid f) (c : ℝ) : Rapid (fun n => c * f n) := by
  intro m
  have h := (hf m).const_mul c
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by ring)

theorem Rapid.pow {f} (hf : Rapid f) (k : ℕ) : Rapid (fun n => (n : ℝ)^k * f n) := by
  intro m
  simpa only [pow_add, mul_assoc] using hf (m+k)

theorem rapid_exp {a : ℝ} (ha : 0 < a) : Rapid (fun n => Real.exp (-a * n)) :=
  fun m => Reconstruction.damped_pow m ha

def width (r j n : ℕ) (η d : ℝ) : ℝ :=
  (n : ℝ)^(r+(j+1)) * Real.exp (-(η^2/128)*n) +
    (n : ℝ)^r * Real.exp (-(d^2/128)*n)

def penalty (K r n : ℕ) (C η d c : ℝ) : ℝ :=
  (∑ j ∈ range (K-r), ((r+(j+1)).factorial : ℝ) / (j+1).factorial *
    ((n : ℝ)^(r+(j+1)) * ((1+C) * ((n : ℝ)^1 * width r j n η d)))) +
    (n : ℝ)^r * Real.exp (-c*n)

theorem rapid_penalty (K r : ℕ) (C : ℝ) {η d c : ℝ}
    (hη : 0 < η) (hd : 0 < d) (hc : 0 < c) :
    Rapid (fun n => penalty K r n C η d c) := by
  have hw (j : ℕ) : Rapid (fun n => width r j n η d) :=
    ((rapid_exp (by positivity : 0 < η^2/128)).pow _).add
      ((rapid_exp (by positivity : 0 < d^2/128)).pow _)
  unfold penalty
  apply Rapid.add _ ((rapid_exp hc).pow r)
  refine Rapid.sum _ (fun j n => ((r+(j+1)).factorial : ℝ) / (j+1).factorial *
    ((n : ℝ)^(r+(j+1)) * ((1+C) * ((n : ℝ)^1 * width r j n η d)))) ?_
  intro j _
  exact ((((hw j).pow 1).scale (1+C)).pow (r+(j+1))).scale _

def size (Y : ℝ) : ℕ := ⌈Real.log Y⌉₊

theorem size_tendsto : Tendsto size atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (m : ℝ))] with Y h
  exact_mod_cast h.trans (Nat.le_ceil (Real.log Y))

theorem size_bounds : ∀ᶠ Y : ℝ in atTop,
    1 ≤ Real.log Y ∧ Real.log Y ≤ (size Y : ℝ) ∧ (size Y : ℝ) ≤ 2 * Real.log Y := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with Y h
  exact ⟨h, Nat.le_ceil _, by
    unfold size
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.log Y by linarith)
    linarith⟩

theorem Rapid.log_bound {f} (hf : Rapid f) (T : ℝ) :
    ∀ᶠ Y : ℝ in atTop, f (size Y) ≤ 1 / Real.log Y ^ T := by
  obtain ⟨m,hm⟩ := exists_nat_gt T
  filter_upwards [size_bounds, size_tendsto.eventually
    ((hf m).eventually (gt_mem_nhds zero_lt_one))] with Y hY h
  obtain ⟨hl,hn,_⟩ := hY
  have hp : 0 < Real.log Y := lt_of_lt_of_le zero_lt_one hl
  have hle : Real.log Y ^ T ≤ (size Y : ℝ)^m := by
    refine (Real.rpow_le_rpow_of_exponent_le hl hm.le).trans ?_
    rw [Real.rpow_natCast] <;> exact pow_le_pow_left₀ hp.le hn m
  rw [le_div_iff₀ (by positivity), mul_comm]
  by_cases hp' : 0 ≤ f (size Y)
  · exact (mul_le_mul_of_nonneg_right hle hp').trans h.le
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hp')).trans zero_le_one

end FixedLayers.Projection
