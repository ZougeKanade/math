module

public import P312II.IntegerLattice
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! Rational rank bounds the rank of an integral column lattice. -/

@[expose] public section

open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

lemma finrank_columnLattice_le_matrix_rank {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) :
    Module.finrank ℤ (columnLattice A) ≤ (A.map (Int.cast : ℤ → ℚ)).rank := by
  classical
  let B : Matrix (Fin n) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  let W : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range B.col)
  have hW : ∀ x ∈ columnLattice A, (fun i : Fin n => (x i : ℚ)) ∈ W := by
    intro x hx
    change x ∈ Submodule.span ℤ (Set.range (fun j : Fin n => fun i : Fin n => A i j)) at hx
    refine Submodule.span_induction (p := fun y _ => (fun i : Fin n => (y i : ℚ)) ∈ W) ?_ ?_ ?_ ?_ hx
    · intro y hy
      obtain ⟨j, rfl⟩ := hy
      apply Submodule.subset_span
      refine ⟨j, ?_⟩
      ext i
      simp [B, Matrix.col]
    · convert W.zero_mem using 1
    · intro y z hy hz hpy hpz
      convert W.add_mem hpy hpz using 1
      ext i
      simp
    · intro a y hy hpy
      have h := W.smul_mem (a : ℚ) hpy
      convert h using 1
      ext i
      simp
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) (columnLattice A)
  have hr : Module.finrank ℤ (columnLattice A) = r := by
    rw [Module.finrank_eq_card_basis b]
    simp
  have hliZ : LinearIndependent ℤ (fun i : Fin r => (b i : Fin n → ℤ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgL : ∑ i : Fin r, g i • (b i : columnLattice A) = 0 := by
      apply Subtype.ext
      simpa using hg
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) g hgL
  have hliQ : LinearIndependent ℚ (fun i : Fin r => fun j : Fin n => ((b i : Fin n → ℤ) j : ℚ)) := by
    have h := (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℚ)
      (v := fun i : Fin r => (b i : Fin n → ℤ))).mpr hliZ
    simpa [Function.comp_def] using h
  let v : Fin r → Fin n → ℚ := fun i => fun j => ((b i : Fin n → ℤ) j : ℚ)
  have hspanle : Submodule.span ℚ (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact hW _ (b i).2
  have hspanrank : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = r := by
    rw [finrank_span_eq_card hliQ]
    simp
  have hdimQ : r ≤ Module.finrank ℚ W := by
    rw [← hspanrank]
    exact Submodule.finrank_mono hspanle
  have hrank : B.rank = Module.finrank ℚ W := Matrix.rank_eq_finrank_span_cols B
  rw [hr, hrank]
  exact hdimQ

end
end P312II
