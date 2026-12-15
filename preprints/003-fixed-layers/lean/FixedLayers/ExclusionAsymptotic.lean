module

public import FixedLayers.ExclusionMajorant
public import FixedLayers.ExclusionOne
import Mathlib.Tactic.FunProp

/-!
# Reference bounds in the double window

For every fixed positive count vector the normalized reference sum has
eventual upper bound gridMass / 100 plus any positive error. For a single
coordinate the exact limiting mass is 1/100. These one-sided estimates
already imply an eventual uniform bound for the full retained reference.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Nat Classical Topology

namespace FixedLayers.Exclusion

variable {K j n : ℕ} {η L Y : ℝ} {k : Counts j}

private theorem fact_identity (hk : ∀ i, 0 < k i) :
    (∏ i, ((k i)! : ℝ)) = (∏ i, (k i : ℝ)) * factWeight k := by
  rw [factWeight, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by exact_mod_cast (Nat.mul_factorial_pred (hk i).ne').symm

private theorem cancel_moment (hk : ∀ i, 0 < k i) (hn : 0 < n)
    (hY : 1 < Y) (L : ℝ) :
    Real.log Y / Y *
      ((((n ! : ℝ) / ∏ i, ((k i)! : ℝ)) * (L / Real.log Y)^n / (j ! : ℝ)) *
      (L/10 * L^n * Y * Real.log Y^(n-1) * factWeight k / ((n-1)! : ℝ))) =
      L/10 * L^n * L^n * gridMass n k := by
  have hY0 := zero_lt_one.trans hY
  have hlog := Real.log_pos hY
  have hf := factWeight_pos k
  have hp : 0 < ∏ i, (k i : ℝ) := prod_pos fun i _ => by exact_mod_cast hk i
  have hn' : (n ! : ℝ) = n * ((n-1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn.ne').symm
  have he : Real.log Y ^ n = Real.log Y * Real.log Y^(n-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hn]
  rw [gridMass, hn', fact_identity hk, div_pow, he]
  field_simp

theorem eventual_reference_moment (hη : 0 < η) (hj : 1 ≤ j) (hk : ∀ i, 0 < k i)
    (hn : ∑ i, k i = n) (order : Ordering) (hL : 1 < L) :
    ∀ᶠ Y : ℝ in atTop, Real.log Y / Y *
      (∑ m ∈ complements K Y η, symmetricTest order k m) ≤
        L/10 * L^n * L^n * gridMass n k := by
  filter_upwards [eventual_prime_cover hη hL K, eventually_gt_atTop (1 : ℝ)] with Y hs hy
  obtain ⟨S,hS,h⟩ := hs
  have hL0 := zero_lt_one.trans hL
  have hY0 := zero_lt_one.trans hy
  have hlog := Real.log_pos hy
  have hm := moment_bound hS hL hj k hk hy
  rw [hn] at hm
  rw [← cancel_moment hk (hn ▸ degree_pos hj hk) hy L]
  exact mul_le_mul_of_nonneg_left
    ((symmetric_sum_le order hn hy S (fun p hp => (hS.slot p hp).1) h hL0).trans
      (mul_le_mul_of_nonneg_left hm (by positivity))) (by positivity)

private theorem choose_loss (n : ℕ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 1 < L ∧ L/10 * (L/10 * L^n * L^n * a) ≤ a/100 + ε := by
  let f := fun x : ℝ => x/10 * (x/10 * x^n * x^n * a)
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (1 : ℝ)) (𝓝 (f 1)) := hc.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds
  have ha : f 1 < a/100 + ε := by
    unfold f
    rw [one_pow]
    linarith
  obtain ⟨x,hx,h⟩ := ((show ∀ᶠ x in 𝓝[>] (1 : ℝ), 1 < x from self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds ha))).exists
  exact ⟨x,hx,le_of_lt h⟩

/-- The upper estimate is uniform in the ordering, and even works when
j exceeds K. The latter case has zero left side. -/
theorem reference_upper (hη : 0 < η) (hj : 1 ≤ j) (_hjK : j ≤ K)
    (hk : ∀ i, 0 < k i) (hn : ∑ i, k i = n) (order : Ordering) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, (Real.log Y ^ 2 / Y^2) * ((sources Y).card : ℝ) *
      (∑ m ∈ complements K Y η, symmetricTest order k m) ≤ gridMass n k / 100 + ε := by
  obtain ⟨L,hL,hε'⟩ := choose_loss n (gridMass n k) hε
  filter_upwards [eventual_reference_moment (K := K) hη hj hk hn order hL,
    tendsto_sources.eventually (gt_mem_nhds (show (1/10 : ℝ) < L/10 by linarith)),
    eventually_gt_atTop (1 : ℝ)] with Y hh hs hy
  have hY0 := zero_lt_one.trans hy
  have hlog := Real.log_pos hy
  have hL0 := zero_lt_one.trans hL
  have hn' : 0 ≤ ∑ m ∈ complements K Y η, symmetricTest order k m :=
    sum_nonneg fun m hm => (symmetricTest_unit order k (mem_filter.mp hm).2).1
  apply le_trans _ hε'
  have hs' : ((sources Y).card : ℝ) * Real.log Y / Y ≤ L/10 := le_of_lt hs
  apply le_trans _ (mul_le_mul hs' hh (mul_nonneg (by positivity) hn') (by positivity))
  exact le_of_eq (by ring)

private theorem all_layers (hη : 0 < η) (hη' : η ≤ 1) (K : ℕ) (Y : ℝ) :
    ((complements K Y η).card : ℝ) * η^K ≤
      ∑ j ∈ Icc 1 K, ∑ m ∈ complements K Y η,
        symmetricTest defaultOrdering (fun _ : Fin j => 1) m := by
  rw [← nsmul_eq_mul, ← sum_const, sum_comm]
  refine sum_le_sum fun m hm => ?_
  have hr : retained K m {x | inWindow Y x} η := (mem_filter.mp hm).2
  have hj := hr.2.2.2.1
  have hj' : 1 ≤ m.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hr.1)
  apply (pow_le_pow_of_le_one hη.le hη' hj).trans
  apply (symmetricTest_ones_lower defaultOrdering hr hη.le rfl).trans
  exact single_le_sum (f := fun j => symmetricTest defaultOrdering (fun _ : Fin j => 1) m)
    (fun _ _ => (symmetricTest_unit defaultOrdering _ hr).1)
    (mem_Icc.mpr ⟨hj',hj⟩)

theorem reference_total_bound (hK : 1 ≤ K) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ Y : ℝ in atTop, (Real.log Y ^ 2 / Y^2) *
      ((sources Y).card : ℝ) * ((complements K Y η).card : ℝ) ≤ M := by
  let a := fun j => gridMass j (fun _ : Fin j => 1) / 100 + 1
  have ha : 0 < ∑ j ∈ Icc 1 K, a j := by
    refine sum_pos (fun j _ => ?_) ⟨1,mem_Icc.mpr ⟨le_rfl,hK⟩⟩
    unfold a gridMass
    positivity
  refine ⟨(∑ j ∈ Icc 1 K, a j) / η^K, div_pos ha (pow_pos hη _),?_⟩
  have h : ∀ᶠ Y : ℝ in atTop, ∀ j ∈ Icc 1 K,
      (Real.log Y ^ 2 / Y^2) * ((sources Y).card : ℝ) *
        (∑ m ∈ complements K Y η, symmetricTest defaultOrdering (fun _ : Fin j => 1) m) ≤ a j := by
    rw [eventually_all_finset]
    intro j hj
    exact reference_upper (n := j) (k := fun _ : Fin j => 1) hη (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
      (fun _ => Nat.zero_lt_one) (by simp) defaultOrdering zero_lt_one
  filter_upwards [h] with Y hy
  rw [le_div_iff₀ (pow_pos hη _), mul_assoc _ ((complements K Y η).card : ℝ)]
  apply (mul_le_mul_of_nonneg_left (all_layers hη hη' K Y) (by positivity)).trans
  rw [mul_sum]
  exact sum_le_sum hy

end FixedLayers.Exclusion
