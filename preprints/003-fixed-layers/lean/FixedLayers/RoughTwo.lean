module

public import FixedLayers.TailLower
public import Mathlib.Data.Nat.Squarefree

/-! # One rough two-factor lower bound suffices for the quantitative result

A single positive test at length two makes this reduction independent of
any direct almost-all theorem for the number of Goldbach representations.
The first and second papers can consequently be checked together without
introducing the extra source tree used in BalancedInput.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace FixedLayers.Calibration
open Obstruction Exclusion Transfer

/-- The source count includes primes and squarefree two-factor partners,
with the cutoff measured relative to the partner itself. -/
def RoughTwoLower : Prop :=
  ∃ η A : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < A ∧ ∀ᶠ N : ℕ in atTop, Even N →
    goldbachScale N ≤ A * ((source 2 N Set.univ η).card : ℝ)

theorem two_retained {N m r s : ℕ} {η : ℝ} (hm : m ≤ N)
    (hη : 0 < η) (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s)
    (h₁ : (N:ℝ)^η < r) (h₂ : (N:ℝ)^η < s) (h : m = r*s) :
    retained 2 m Set.univ η := by
  have hm' : 1 < m := by
    rw [h]
    nlinarith [hr.one_lt,hs.one_lt]
  have hpf : m.primeFactors = {r,s} := by
    rw [h,Nat.primeFactors_mul hr.ne_zero hs.ne_zero,hr.primeFactors,hs.primeFactors]
    simp
  refine ⟨hm',Set.mem_univ _,?_,?_,?_⟩
  · rw [h]
    exact (Nat.squarefree_mul ((Nat.coprime_primes hr hs).mpr hne)).mpr
      ⟨hr.squarefree,hs.squarefree⟩
  · simp [hpf,hne]
  · have hpos : 1 < (m:ℝ) := by exact_mod_cast hm'
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg m)
      (by exact_mod_cast hm : (m:ℝ) ≤ N) hη.le
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    have hlt : (m:ℝ)^η < p := by
      rw [hpf,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hpow.trans_lt h₁
      · exact hpow.trans_lt h₂
    have hl := Real.log_lt_log (by positivity : 0 < (m:ℝ)^η) hlt
    rw [Real.log_rpow (by linarith : 0 < (m:ℝ))] at hl
    exact (not_le_of_gt (show coord m p < η from ht))
      ((le_div_iff₀ (Real.log_pos hpos)).mpr hl.le)

abbrev twoTest : Counts (1+1) := fun _ => 1

theorem two_mem : twoTest ∈ gridPoints 2 2 := by
  exact Sampling.mem_gridPoints.mpr ⟨by simp [twoTest],fun _ => one_pos⟩

theorem two_mass : gridMass 2 twoTest ≤ 1 := by
  norm_num [gridMass,twoTest,Nat.factorial]

theorem source_to_test {η : ℝ} (hη : 0 < η) (hu : η ≤ 1) (N : ℕ) :
    η^2 * ((source 2 N Set.univ η).card : ℝ) ≤
      pairs N Set.univ + ∑ p ∈ source 2 N Set.univ η,
        symmetricTest defaultOrdering twoTest (N-p) := by
  rw [← pairs_eq (K := 2) (by decide) hu,← sum_add_distrib,mul_comm,
    ← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have hr : retained 2 (N-p) Set.univ η := (mem_filter.mp hp).2.2
  split
  · apply le_trans (show η^2 ≤ 1 by nlinarith)
    exact le_add_of_nonneg_right (symmetricTest_unit defaultOrdering twoTest hr).1
  · rename_i hn
    rw [zero_add]
    have hne := mt (squarefree_card_eq_one hr.2.2.1).mp hn
    have hpos := card_pos.mpr (Nat.nonempty_primeFactors.mpr hr.1)
    have hle := hr.2.2.2.1
    exact symmetricTest_ones_lower defaultOrdering hr hη.le (by omega)

theorem full_row (N : ℕ) (G : ℕ → ℝ) :
    row N 1 0 N 1 0 (shifted N G) = ∑ p ∈ window N Set.univ, G (N-p) := by
  rw [row,window,sum_filter]
  apply sum_congr rfl
  intro p hp
  simp [shifted,(mem_range.mp hp).le,Nat.mod_one]

theorem rough_to_pairs {η b e : ℝ} (hη : 0 < η) (hu : η ≤ 1)
    (hb : 0 < b) (hbη : b ≤ η) (ht : 0 < trimmedMass twoTest b)
    (hm : trimmedMass twoTest b ≤ 1) (N : ℕ)
    (he : |row N 1 0 N 1 0 (shifted N (FixedLayers.change 2 (probe twoTest b)))| ≤ e) :
    η^2 * ((source 2 N Set.univ η).card : ℝ) ≤ 2*pairs N Set.univ + e := by
  rw [full_row] at he
  have hp : 0 ≤ pairs N Set.univ := sum_nonneg fun _ _ => by split <;> norm_num
  have he' := (abs_nonneg _).trans he
  have h := probe_compare (K := 2) (N := N) (I := Set.univ) (j := 1)
    (by decide) one_pos hb hbη hu ht
  have h' := (div_le_iff₀ ht).mp (h.trans
    (add_le_add ((le_abs_self _).trans he) le_rfl))
  have hr := mul_le_of_le_one_right (add_nonneg he' hp) hm
  linarith only [source_to_test hη hu N,h',hr]

theorem full_lower_of_rough (ha : ArcEstimates 2) (hl : RoughTwoLower) : FullLower := by
  obtain ⟨η,A,hη,hu,hA,hl⟩ := hl
  obtain ⟨b,hb,hbη,ht,hm⟩ := choose_cut (j := 1) (by decide : 0 < 2) two_mem hη
  have hb1 := hbη.trans hu
  have hf := probe_analytic (K := 2) (j := 1) one_pos (by decide) two_mem
    (by decide) hb hb1 ht
  refine ⟨4*A/η^2,by positivity,?_⟩
  intro J hJ
  have hr := canonical_first_row (by decide : 0 < 2) ha (by positivity)
    (by linarith) hf (by norm_num : (0:ℝ)<3) hJ
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hl
  have hs := Series.positive
  let e := η^2/(2*A)
  have he : 0 < e := by unfold e; positivity
  let D := 2 * (1 + 7 * (1/trimmedMass twoTest b + 1))
  apply hr.weaken
  filter_upwards [eventually_ge_atTop (N₀:ℝ),Series.scale_lower,
    small_error (by positivity : 0 < Series.twin/2) he D] with Y hy hs he'
  intro N hn hrow
  obtain ⟨_,heven,hyn,_⟩ := mem_filter.mp hn
  have hl' := hN₀ N (by exact_mod_cast hy.trans hyn) heven
  have he'' := he'.trans (mul_le_mul_of_nonneg_left (hs N hn) he.le)
  have hm' := rough_to_pairs hη hu hb hbη ht (hm.trans two_mass) N
    ((hrow 0 N).trans he'')
  have hi : A * e = η^2/2 := by unfold e; field_simp <;> ring
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < η^2)]
  nlinarith only [mul_le_mul_of_nonneg_left hl' (sq_nonneg η),
    mul_le_mul_of_nonneg_left hm' hA.le,congrArg (fun x : ℝ => x * goldbachScale N) hi]

theorem quantitative_of_rough {K : ℕ} (hK : 0 < K)
    (ha : ArcEstimates K) (ha₂ : ArcEstimates 2) (hl : RoughTwoLower) :
    QuantitativeObstruction K :=
  quantitative_of_lower hK ha (lower_reference (full_lower_of_rough ha₂ hl))

end FixedLayers.Calibration
