module

public import FixedLayers.Probe
public import FixedLayers.LocalReference

/-! # From first rows of the calibrated probes to reference upper bounds -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace FixedLayers.Calibration
open Exclusion Obstruction Reconstruction

variable {K N j n : ℕ} {η b : ℝ} {I : Set ℕ} {k : Counts (j+1)}

def window (N : ℕ) (I : Set ℕ) :=
  (range N).filter fun p => p.Prime ∧ N-p ∈ I

def pairs (N : ℕ) (I : Set ℕ) : ℝ :=
  ∑ p ∈ window N I, if (N-p).Prime then (1:ℝ) else 0

theorem window_subset (K N : ℕ) (I : Set ℕ) (η : ℝ) :
    source K N I η ⊆ window N I := by
  intro p hp
  obtain ⟨hN,hp,hr⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hN,hp,hr.2.1⟩

theorem prime_retained (hK : 1 ≤ K) (hη : η ≤ 1) {m : ℕ} (hp : m.Prime) (hm : m ∈ I) :
    retained K m I η := by
  refine ⟨hp.one_lt,hm,hp.squarefree,by simpa [hp.primeFactors] using hK,?_⟩
  have hl := Real.log_pos (show 1 < (m : ℝ) by exact_mod_cast hp.one_lt)
  simp [smallSet,hp.primeFactors,tiny,coord,div_self hl.ne',hη]

theorem pairs_eq (hK : 1 ≤ K) (hη : η ≤ 1) :
    (∑ p ∈ source K N I η, if (N-p).Prime then (1:ℝ) else 0) = pairs N I := by
  apply sum_subset (window_subset _ _ _ _)
  intro p hp h
  split
  · rename_i hq
    obtain ⟨hN,hp,hI⟩ := mem_filter.mp hp
    exact False.elim (h (mem_filter.mpr ⟨hN,hp,prime_retained hK hη hq hI⟩))
  · rfl

theorem change_nonneg (_hj : 0 < j) (hb : 0 < b) (ht : 0 < trimmedMass k b)
    {m : ℕ} (hm : ¬m.Prime) : 0 ≤ FixedLayers.change K (probe k b) m := by
  unfold FixedLayers.change
  split
  · rename_i h
    have hn := mt (squarefree_card_eq_one h.2.1).mp hm
    rw [probe,ite_eq_right hn]
    split
    · apply Set.indicator_nonneg
      intro x hmem
      -- Positivity of the polynomial only holds on the positive orthant.
      exact div_nonneg (div_nonneg (sum_nonneg fun e _ =>
        Bernstein.bern_nonneg (fun i => (lt_of_lt_of_le
          hb (hmem (e i))).le) k) (by positivity)) ht.le
    · exact le_rfl
  · exact le_rfl

theorem retained_eq (hj : 0 < j) (hbη : b ≤ η) (ht : 0 < trimmedMass k b)
    {m : ℕ} (hr : retained K m I η) :
    FixedLayers.change K (probe k b) m + (if m.Prime then 1 else 0) =
      symmetricTest defaultOrdering k m / trimmedMass k b := by
  have hx := (rough_iff_min_coord m (defaultOrdering m) η).mp hr.2.2.2.2
  have hkeep : orderedCoord m (defaultOrdering m) ∈ keep _ b := fun i => hbη.trans (hx i)
  rw [FixedLayers.change,ite_eq_left ⟨hr.1,hr.2.2.1,hr.2.2.2.1⟩,probe,symmetricTest]
  by_cases hp : m.Prime
  · have h := (squarefree_card_eq_one hr.2.2.1).mpr hp
    simp [hj.ne',h,hp]
  have h := mt (squarefree_card_eq_one hr.2.2.1).mp hp
  rw [ite_eq_right h,ite_eq_right hp,add_zero]
  split
  · rw [Set.indicator_of_mem hkeep]
  · rw [zero_div]

theorem probe_compare (hK : 1 ≤ K) (hj : 0 < j) (hb : 0 < b) (hbη : b ≤ η)
    (hη : η ≤ 1) (ht : 0 < trimmedMass k b) :
    (∑ p ∈ source K N I η, symmetricTest defaultOrdering k (N-p)) / trimmedMass k b ≤
      (∑ p ∈ window N I, FixedLayers.change K (probe k b) (N-p)) + pairs N I := by
  rw [sum_div,pairs,← sum_add_distrib]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (sum_le_sum_of_subset_of_nonneg
    (window_subset K N I η) ?_)
  · intro p hp
    exact (retained_eq hj hbη ht (mem_filter.mp hp).2.2).symm
  · intro p hp h
    obtain ⟨hN,hp,hI⟩ := mem_filter.mp hp
    have hn : ¬ (N-p).Prime := fun hq =>
      h (mem_filter.mpr ⟨hN,hp,prime_retained hK hη hq hI⟩)
    rw [ite_eq_right hn,add_zero]
    exact change_nonneg hj hb ht hn

theorem upper_of_probe (hK : 1 ≤ K) (hj : 0 < j) (hb : 0 < b) (hbη : b ≤ η)
    (hη : η ≤ 1) (ht : 0 < trimmedMass k b) (hu : trimmedMass k b ≤ gridMass n k)
    (h : |∑ p ∈ window N I, FixedLayers.change K (probe k b) (N-p)| ≤
      tolerance n * pairs N I) :
    (∑ p ∈ source K N I η, symmetricTest defaultOrdering k (N-p)) ≤
      (1+tolerance n) * gridMass n k * pairs N I := by
  have hp : 0 ≤ pairs N I := sum_nonneg fun _ _ => by split <;> norm_num
  have hd : 0 ≤ tolerance n := by unfold tolerance; positivity
  have he := (div_le_iff₀ ht).mp (probe_compare (N := N) (I := I) hK hj hb hbη hη ht)
  refine he.trans ((mul_le_mul_of_nonneg_right
    (add_le_add (le_trans (le_abs_self _) h) le_rfl) ht.le).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hu (mul_nonneg (add_nonneg zero_le_one hd) hp)]

end FixedLayers.Calibration
