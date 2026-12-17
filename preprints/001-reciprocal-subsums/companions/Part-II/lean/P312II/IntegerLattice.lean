module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FreeModule.Int
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval

/-! Integer lattice image sizes used by the parity-rank bound. -/

@[expose] public section

open scoped BigOperators Classical
namespace P312II
noncomputable section

def columnLattice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range (fun j : Fin n => fun i : Fin n => A i j))

lemma columnLattice_basis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hdet : A.det ≠ 0) :
    ∃ bN : Module.Basis (Fin n) ℤ (columnLattice A),
      ∀ j, ((bN j : columnLattice A) : Fin n → ℤ) = (fun i => A i j) := by
  classical
  let v : Fin n → (Fin n → ℤ) := fun j i => A i j
  have hli : LinearIndependent ℤ v := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  let b := Module.Basis.span hli
  refine ⟨?_, ?_⟩
  · exact b
  · intro j
    exact Module.Basis.coe_span_apply (hli := hli) (i := j)

lemma columnLattice_index_eq_abs_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hdet : A.det ≠ 0) :
    (columnLattice A).toAddSubgroup.index = A.det.natAbs := by
  classical
  obtain ⟨bN, hbN⟩ := columnLattice_basis A hdet
  let bE : Module.Basis (Fin n) ℤ (Fin n → ℤ) := Pi.basisFun ℤ (Fin n)
  rw [AddSubgroup.index_eq_natAbs_det bE (columnLattice A).toAddSubgroup bN]
  -- Show the determinant relative to the standard basis is det A.
  -- bE.toMatrix of the columns is A (or its transpose, same determinant).
  have hmat : bE.toMatrix (fun j => ((bN j : columnLattice A) : Fin n → ℤ)) = A := by
    ext i j
    have hij := congrFun (hbN j) i
    rw [Module.Basis.toMatrix_apply]
    simpa [bE, Pi.basisFun_repr] using hij
  -- `Module.Basis.det` is the determinant of the coordinate matrix.
  rw [Module.Basis.det_apply, hmat]

end
end P312II
