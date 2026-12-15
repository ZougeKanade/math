module

public import FixedLayers.RealModel
public import Mathlib.Data.Finset.Max

/-! # Exact finite maxima for the arithmetic discrepancy

Clipping both interval endpoints at the target preserves each tested sum.
The extra score zero supplies the empty-test convention when Q is zero.
-/

@[expose] public section
noncomputable section
open Finset
namespace FixedLayers

abbrev RowIndex := ℕ × ℕ × ℕ × ℕ

def rowIndices (N Q : ℕ) : Finset RowIndex :=
  (Iic N ×ˢ (Iic N ×ˢ (Icc 1 Q ×ˢ range Q))).filter (fun i => i.2.2.2 < i.2.2.1)

theorem rowIndices_iff {N Q l u q h : ℕ} :
    (l,u,q,h) ∈ rowIndices N Q ↔ l ≤ N ∧ u ≤ N ∧ 1 ≤ q ∧ q ≤ Q ∧ h < q := by
  simp only [rowIndices,mem_filter,mem_product,mem_Iic,mem_Icc,mem_range]
  omega

theorem clip_row (N d l u q h : ℕ) (w : ℕ → ℝ) :
    row N d (min l N) (min u N) q h w = row N d l u q h w := by
  apply sum_congr rfl
  intro p hp
  have hp' := mem_range.mp hp
  have hl : min l N ≤ p ↔ l ≤ p := by omega
  have hu : p ≤ min u N ↔ p ≤ u := by omega
  simp only [hl,hu]

def rowScores (N d Q : ℕ) (w : ℕ → ℝ) : Finset ℝ :=
  insert 0 ((rowIndices N Q).image fun i => |row N d i.1 i.2.1 i.2.2.1 i.2.2.2 w|)

theorem zero_mem_scores (N d Q : ℕ) (w : ℕ → ℝ) : 0 ∈ rowScores N d Q w :=
  mem_insert_self _ _

def rowMax (N d Q : ℕ) (w : ℕ → ℝ) : ℝ :=
  (rowScores N d Q w).max' ⟨0, zero_mem_scores N d Q w⟩

theorem rowMax_le_iff {N d Q : ℕ} {w : ℕ → ℝ} {a : ℝ} :
    rowMax N d Q w ≤ a ↔ 0 ≤ a ∧ ∀ l u q h : ℕ,
      1 ≤ q → q ≤ Q → h < q → |row N d l u q h w| ≤ a := by
  unfold rowMax
  constructor
  · intro ha
    refine ⟨(le_max' _ _ (zero_mem_scores N d Q w)).trans ha, ?_⟩
    intro l u q h hq hQ hh
    rw [← clip_row N d l u]
    apply le_trans _ ha
    apply le_max'
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨(min l N,min u N,q,h),
      rowIndices_iff.mpr ⟨min_le_right _ _, min_le_right _ _, hq, hQ, hh⟩,rfl⟩
  · rintro ⟨ha,h⟩
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ha
    obtain ⟨⟨l,u,q,b⟩,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,hq,hQ,hb⟩ := rowIndices_iff.mp hi
    exact h l u q b hq hQ hb

def discrepancy (N D Q : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 D, rowMax N d Q w

theorem rowsAt_iff {N D Q : ℕ} {w : ℕ → ℝ} {R : ℝ} :
    RowsAt N D Q w R ↔ discrepancy N D Q w ≤ R := by
  constructor
  · rintro ⟨e,h,he⟩
    exact (sum_le_sum fun d hd => rowMax_le_iff.mpr (h d hd)).trans he
  · intro h
    exact ⟨fun d => rowMax N d Q w, fun _ _ => rowMax_le_iff.mp le_rfl,h⟩

theorem failure_iff_strict {N D Q : ℕ} {w : ℕ → ℝ} {R : ℝ} :
    ¬ RowsAt N D Q w R ↔ R < discrepancy N D Q w := by
  rw [rowsAt_iff,not_le]

/-- Values away from the actual prime source can be filled in arbitrarily. -/
theorem row_congr {N : ℕ} {w v : ℕ → ℝ}
    (h : ∀ p < N, p.Prime → w p = v p) (d l u q b : ℕ) :
    row N d l u q b w = row N d l u q b v := by
  apply sum_congr rfl
  intro p hp
  by_cases he : p.Prime
  · simp only [h p (mem_range.mp hp) he]
  · simp [he]

theorem source_congr {K N D Q : ℕ} {C R : ℝ} {w v : ℕ → ℝ}
    (h : ∀ p < N, p.Prime → w p = v p) :
    (Admissible K N C w ∧ RowsAt N D Q w R) ↔
      (Admissible K N C v ∧ RowsAt N D Q v R) := by
  have ha : Admissible K N C w ↔ Admissible K N C v := by
    constructor
    · intro hw p hp he
      rw [← h p hp he]
      exact hw p hp he
    · intro hv p hp he
      rw [h p hp he]
      exact hv p hp he
  rw [ha]
  simp only [RowsAt,row_congr h]

abbrev PrimeSource (N : ℕ) := {p : ℕ // p < N ∧ p.Prime}

def extendWeight {N : ℕ} (v : PrimeSource N → ℝ) (p : ℕ) : ℝ :=
  if h : p < N ∧ p.Prime then v ⟨p,h⟩ else 1

theorem prime_source_iff (K N D Q : ℕ) (C R : ℝ) :
    (∃ w, Admissible K N C w ∧ RowsAt N D Q w R) ↔
      ∃ v : PrimeSource N → ℝ, Admissible K N C (extendWeight v) ∧
        discrepancy N D Q (extendWeight v) ≤ R := by
  simp only [← rowsAt_iff]
  constructor
  · rintro ⟨w,hw⟩
    let v : PrimeSource N → ℝ := fun p => w p.val
    have h : ∀ p < N, p.Prime → w p = extendWeight v p := by
      intro p hp he
      simp [extendWeight,show p < N ∧ p.Prime from ⟨hp,he⟩,v]
    exact ⟨v,(source_congr h).mp hw⟩
  · rintro ⟨v,hv⟩
    exact ⟨extendWeight v,hv⟩

end FixedLayers
