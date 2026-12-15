module

public import FixedLayers.Projection
public import FixedLayers.Decay
public import FixedLayers.FiberDir
public import FixedLayers.TransferProfile

/-! # From measurable cancellation to pointwise bounds on regular profiles

Use a grid test for the marked Dirichlet density, then bound the error
from truncation on each individual fiber. The uniform estimate permits
a single choice of profiles before all accuracy exponents.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace FixedLayers.Projection
open FiberDir

variable {r j K n : ℕ} {η C θ δ : ℝ} {z : GridWeights}

theorem marked_counts {k : Counts (r+(j+1))} (hk : k ∈ gridPoints _ n) :
    (∀ i, 0 < k (Fin.castAdd (j+1) i)) ∧
    ∑ i, k (Fin.castAdd (j+1) i) < n := by
  obtain ⟨hs,hp⟩ := Sampling.mem_gridPoints.mp hk
  rw [Fin.sum_univ_add] at hs
  have ht : 0 < ∑ i : Fin (j+1), k (Fin.natAdd r i) :=
    sum_pos (fun _ _ => hp _) univ_nonempty
  exact ⟨fun _ => hp _, by omega⟩

theorem scaled (hz : GridData K n η C θ δ z) (hr : r < K)
    (f : Vec r → ℝ) {B : ℝ} (hp : 0 < B)
    (hb : ∀ x, |f x| ≤ B) (hv : ∀ x, θ ≤ ∑ i, x i → f x = 0) :
    |gridRow K n z f| ≤ B * δ := by
  have h : TestAt θ (fun x => f x / B) :=
    ⟨fun x => by rw [abs_div, abs_of_pos hp]; exact (div_le_one hp).mpr (hb x),
     fun x hx => by simp only [hv x hx, zero_div]⟩
  have a := hz.2.2 r hr _ h
  have he : gridRow K n z (fun x => f x / B) = gridRow K n z f / B := by
    unfold gridRow projects
    simp only [Finset.sum_div, mul_div_assoc]
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm δ] at a
  exact a

def decode (n : ℕ) (x : Vec r) : Counts r := fun i => ⌊(x i * n)⌋₊

theorem decode_point (hn : 0 < n) (q : Counts r) : decode n (point n q) = q := by
  funext i
  unfold decode point
  rw [div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Nat.floor_natCast]

/-- Clamping only affects arguments away from the visible lattice. -/
def markTest (n : ℕ) (θ : ℝ) (y x : Vec r) : ℝ :=
  if ∑ i, x i < θ then min ((n : ℝ)^r) (max 0 (markPdf n (decode n x) y)) else 0

theorem markTest_bounds (n : ℕ) (θ : ℝ) (y : Vec r) :
    (∀ x, |markTest n θ y x| ≤ (n : ℝ)^r) ∧
    (∀ x, θ ≤ ∑ i, x i → markTest n θ y x = 0) := by
  constructor
  · intro x
    unfold markTest
    split
    · rw [abs_of_nonneg (le_min (by positivity) (le_max_left _ _))]
      exact min_le_left _ _
    · rw [abs_zero]; positivity
  · intro x hx
    exact ite_eq_right (not_lt.mpr hx)

theorem markTest_point (hn : 0 < n) (q : Counts r) (y : Vec r)
    (hl : 0 ≤ markPdf n q y) (hu : markPdf n q y ≤ (n : ℝ)^r) :
    markTest n θ y (point n q) =
      if ∑ i, point n q i < θ then markPdf n q y else 0 := by
  rw [markTest, decode_point hn, max_eq_right hl, min_eq_right hu]

theorem visible_bound (hz : GridData K n η C θ δ z) (hn : 0 < n) (hr : r < K)
    (ht : θ ≤ 1) (y : Vec r) (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1) :
    |∑ j ∈ range (K-r), pref r j y *
      ∑ k ∈ gridPoints (r+(j+1)) n, z _ k *
        markTest n θ y (point n k ∘ Fin.castAdd (j+1))| ≤ (n : ℝ)^r * δ := by
  obtain ⟨hb,hv⟩ := markTest_bounds n θ y
  have he := row hz hn hr.le ht _ hv
  have hp : 0 ≤ ∏ i, y i := (prod_pos (fun i _ => hy i)).le
  have hu : ∏ i, y i ≤ 1 :=
    by
      exact prod_le_one₀
        (fun i _ => (hy i).le) (fun i _ =>
          (single_le_sum (f := y) (fun l _ => (hy l).le) (mem_univ i)).trans hs.le)
  have ha := scaled hz hr _ (by positivity) hb hv
  refine le_trans ?_ ha
  calc
    _ = |(∏ i, y i) * gridRow K n z (markTest n θ y)| := by
      rw [he, mul_sum]
      congr 1
      apply sum_congr rfl
      intro j _
      unfold pref
      ring
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg hp]; exact mul_le_of_le_one_left (abs_nonneg _) hu

end FixedLayers.Projection

namespace FixedLayers.Projection
open FiberDir Reconstruction

variable {r j K n : ℕ} {η C θ d c : ℝ} {z : GridWeights} {y : Vec r}
  {k : Counts (r+(j+1))}

theorem single_gap (hη : 0 < η) (hη1 : η ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1)
    (hn : 0 < n) (hnη : 4*(r+(j+1) : ℝ) ≤ (n : ℝ)*η)
    (hnd : 4*(r+1 : ℝ) ≤ (n : ℝ)*d)
    (hk : k ∈ gridPoints _ n) (hh : ∀ i, η ≤ point n k i)
    (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1) (hg : (∑ i, y i) + d ≤ θ) :
    |retainedPdf (η/2) n k y - markTest n θ y (point n k ∘ Fin.castAdd (j+1))| ≤
      width r j n η d := by
  let q := k ∘ Fin.castAdd (j+1)
  obtain ⟨hq,hnq⟩ := Projection.marked_counts hk
  have hl := markPdf_nonneg hq hnq hy hs
  have hu := markPdf_le hq hnq hy hs
  unfold width
  refine (abs_sub_le _ (markPdf n q y) _).trans (add_le_add
    (retained_gap hη hη1 hnη hk hh hy hs) ?_)
  change |markPdf n q y - markTest n θ y (point n q)| ≤ _
  rw [markTest_point hn q y hl hu]
  split
  · rw [sub_self, abs_zero]
    positivity
  · rename_i hv
    rw [sub_zero]
    rw [abs_of_nonneg (show 0 ≤ markPdf n q y from hl)]
    apply markPdf_tail hq hnq hy hs hd hd1 hnd
    have h := hg.trans (le_of_not_gt hv)
    unfold point at h
    rw [← sum_div, le_div_iff₀ (by positivity : (0:ℝ) < n), mul_comm] at h
    exact h

theorem pref_bounds (j : ℕ) (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1) :
    0 ≤ pref r j y ∧ pref r j y ≤ ((r+(j+1)).factorial : ℝ) / (j+1).factorial := by
  have hp : 0 ≤ ∏ i, y i := (prod_pos (fun i _ => hy i)).le
  have hu : ∏ i, y i ≤ 1 :=
    by
      exact prod_le_one₀
        (fun i _ => (hy i).le) (fun i _ =>
          (single_le_sum (f := y) (fun l _ => (hy l).le) (mem_univ i)).trans hs.le)
  unfold pref
  exact ⟨mul_nonneg (by positivity) hp, mul_le_of_le_one_right (by positivity) hu⟩

theorem slice_gap (hz : GridData K n η C θ (Real.exp (-c*n)) z)
    (hj : r+(j+1) ≤ K) (hC : 0 < C)
    (hη : 0 < η) (hη1 : η ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1)
    (hn : 0 < n) (hnη : 4*(r+(j+1) : ℝ) ≤ (n : ℝ)*η)
    (hnd : 4*(r+1 : ℝ) ≤ (n : ℝ)*d)
    (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1) (hg : (∑ i, y i) + d ≤ θ) :
    |fiberTerm (post n z (η/2)) y j - pref r j y *
      ∑ k ∈ gridPoints (r+(j+1)) n, z _ k *
        markTest n θ y (point n k ∘ Fin.castAdd (j+1))| ≤
      ((r+(j+1)).factorial : ℝ) / (j+1).factorial *
        ((n : ℝ)^(r+(j+1)) * ((1+C) * ((n : ℝ)^1 * width r j n η d))) := by
  have hw : 0 ≤ width r j n η d := by unfold width; positivity
  obtain ⟨hp,hu⟩ := pref_bounds j hy hs
  rw [fiber_post hn hy hs, ← mul_sub, abs_mul, abs_of_nonneg hp, ← sum_sub_distrib]
  refine mul_le_mul hu ?_ (abs_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc : ((gridPoints (r+(j+1)) n).card : ℝ) ≤ (n : ℝ)^(r+(j+1)) := by
    exact_mod_cast grid_card (r+(j+1)) n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro k hk
  rw [← mul_sub, abs_mul, pow_one, ← mul_assoc (1+C)]
  by_cases hh : ∀ i, η ≤ point n k i
  · have hw' : |z _ k| ≤ (1+C)*n :=
      weight_le (j := r+j) hn hC hz (by omega) hk
    exact mul_le_mul hw' (single_gap hη hη1 hd hd1 hn hnη hnd hk hh hy hs hg)
      (abs_nonneg _) (by positivity)
  · push Not at hh
    rw [(hz.2.1 _ (by omega) hj k hk).2.1 hh, abs_zero, zero_mul]
    positivity

theorem marginal_bound (hz : GridData K n η C θ (Real.exp (-c*n)) z)
    (hr : r < K) (hC : 0 < C)
    (hη : 0 < η) (hη1 : η ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1)
    (hn : 0 < n) (hnη : 4*(K : ℝ) ≤ (n : ℝ)*η)
    (hnd : 4*(K : ℝ) ≤ (n : ℝ)*d) (ht : θ ≤ 1)
    (hy : ∀ i, 0 < y i) (hg : (∑ i, y i) + d ≤ θ) :
    |marginal K (post n z (η/2)) y| ≤ penalty K r n C η d c := by
  have hs : ∑ i, y i < 1 := by linarith
  have hv := visible_bound hz hn hr ht y hy hs
  have h : 4*(r+1 : ℝ) ≤ (n : ℝ)*d :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_left 4 (show r+1 ≤ K from hr)) hnd
  have ha := abs_sub_le (marginal K (post n z (η/2)) y)
    (∑ j ∈ range (K-r), pref r j y * ∑ k ∈ gridPoints (r+(j+1)) n, z _ k *
      markTest n θ y (point n k ∘ Fin.castAdd (j+1))) 0
  rw [sub_zero, sub_zero] at ha
  unfold penalty
  refine ha.trans (add_le_add ?_ hv)
  rw [marginal, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have hj' : r+(j+1) ≤ K := by have := mem_range.mp hj; omega
  exact slice_gap hz hj' hC hη hη1 hd hd1 hn
    (le_trans (by exact_mod_cast Nat.mul_le_mul_left 4 hj') hnη) h hy hs hg

end FixedLayers.Projection

namespace FixedLayers
namespace Projection
open Reconstruction

variable {K n m : ℕ} {z : GridWeights} {η b C θ δ γ c : ℝ}

theorem post_regular (hn : 0 < n) (hC : 0 < C) (hz : GridData K n η C θ δ z)
    (hm : 1 ≤ m) (hmK : m ≤ K) (x y : Vec m) (hx : x ∈ simplex m) (hy : y ∈ simplex m)
    (hxb : ∀ i, b ≤ x i) (hyb : ∀ i, b ≤ y i) :
    |post n z b m x - post n z b m y| ≤ (1+C) * (2*n * ∑ i, |x i - y i|) := by
  unfold post
  rw [Set.indicator_of_mem (show x ∈ keep m b from hxb),
    Set.indicator_of_mem (show y ∈ keep m b from hyb)]
  apply Bernstein.smooth_sub_le (fun i => (hx.1 i).le) (fun i => (hy.1 i).le)
    hx.2 hy.2 (fun _ hk => (Sampling.mem_gridPoints.mp hk).1) (by positivity)
  intro k hk
  have hconv : Bernstein.gridMass n k = gridMass n k := by
    simp [Bernstein.gridMass, gridMass]
  rw [hconv]
  have hp := Sampling.gridMass_pos hn hk
  obtain ⟨hl,hu⟩ := (hz.2.1 m hm hmK k hk).1
  rw [abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> nlinarith

theorem support_le_one (hK : 0 < K) (hn : 0 < n) (hz : GridData K n η C θ δ z) :
    η ≤ 1 := by
  by_contra! h
  have hk : (fun _ : Fin 1 => n) ∈ gridPoints 1 n := by rw [grid_one hn]; simp
  have hq := (hz.2.1 1 le_rfl hK _ hk).2.1
    ⟨0, by simpa [point, div_self (by positivity : (n : ℝ) ≠ 0)] using h⟩
  rw [hz.1] at hq
  norm_num at hq

theorem build_profile (hK : 0 < K) (hγ : 0 < γ) (hgt : γ < θ) (ht : θ < 1)
    (hη : 0 < η) (hC : 0 < C) (hc : 0 < c)
    (z : ℕ → GridWeights)
    (hz : ∀ᶠ n : ℕ in atTop, GridData K n η C θ (Real.exp (-c*n)) (z n)) :
    AnalyticProfile K (η/2) C γ (fun Y => post (size Y) (z (size Y)) (η/2)) := by
  let d := θ-γ
  have hd : 0 < d := sub_pos.mpr hgt
  have hd1 : d ≤ 1 := by unfold d; linarith
  have he := size_tendsto.eventually (hz.and (eventually_gt_atTop (0 : ℕ)))
  have hη1 : η ≤ 1 := by
    obtain ⟨_,hz',hn⟩ := he.exists
    exact support_le_one hK hn hz'
  refine ⟨by positivity, hC, ?_, ?_, ?_⟩
  · filter_upwards [he] with Y h
    exact post_shape h.2 (by linarith) hC h.1
  · intro T _
    have h₁ : ∀ᶠ n : ℕ in atTop, 4*(K : ℝ) ≤ (n : ℝ)*η :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hη).eventually (eventually_ge_atTop _)
    have h₂ : ∀ᶠ n : ℕ in atTop, 4*(K : ℝ) ≤ (n : ℝ)*d :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_ge_atTop _)
    have h₃ : ∀ᶠ Y : ℝ in atTop, ∀ r ∈ range K,
        penalty K r (size Y) C η d c ≤ 1 / Real.log Y ^ T :=
      (eventually_all_finset _).mpr fun r _ => (rapid_penalty K r C hη hd hc).log_bound T
    refine ⟨1,one_pos,?_⟩
    filter_upwards [he, size_tendsto.eventually h₁, size_tendsto.eventually h₂, h₃]
      with Y h ha hb hu
    intro r hr y hy hs
    exact (marginal_bound h.1 hr hC hη hη1 hd hd1 h.2 ha hb ht.le hy
      (by unfold d; linarith)).trans (hu r (mem_range.mpr hr))
  · refine ⟨4*(1+C),1,by positivity,one_pos,?_⟩
    filter_upwards [he, size_bounds] with Y h hu
    intro m hm hmK x hx y hy hxb hyb
    refine (post_regular h.2 hC h.1 hm hmK x y hx hy hxb hyb).trans ?_
    rw [Real.rpow_one, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hu.2.2 (show 0 ≤ 1+C by linarith)]

end Projection

/-- The profile is chosen before all progression, exceptional-set and
logarithmic accuracy parameters. Its marginal bound is pointwise. -/
theorem continuum_profile {K : ℕ} {α γ : ℝ}
    (hK : 0 < K) (ha : Continuum K α) (hp : 0 < γ) (hlt : γ < α) :
    ∃ b C : ℝ, ∃ F, AnalyticProfile K b C γ F := by
  classical
  obtain ⟨θ,h₁,h₂⟩ := exists_between hlt
  obtain ⟨η,C,hη,hC,c,hc,he⟩ := continuum_grid_exp ha (hp.trans h₁) h₂
  let P (n : ℕ) := GridData K n η C θ (Real.exp (-c*n))
  let z (n : ℕ) := if h : ∃ z, P n z then h.choose else (fun _ _ => (0:ℝ))
  have hz : ∀ᶠ n : ℕ in atTop, P n (z n) := by
    filter_upwards [he] with n hn
    have h : ∃ z, P n z := hn
    simpa only [z, dite_eq_left h] using h.choose_spec
  exact ⟨_,_,_, Projection.build_profile (η := (η:ℝ)) (C := (C:ℝ)) hK hp h₁ (h₂.trans ha.1.2)
    (by exact_mod_cast hη) (by exact_mod_cast hC) hc z hz⟩

end FixedLayers
