module

public import P312II.IntegerLattice
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic

/-! Mod-q image of an integer column lattice. -/

@[expose] public section

open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

def intModHom (n q : ℕ) : (Fin n → ℤ) →+ (Fin n → ZMod q) where
  toFun x i := (x i : ZMod q)
  map_zero' := by ext i; simp
  map_add' := by intro x y; ext i; simp

lemma intModHom_surjective (n q : ℕ) (hq : q ≠ 0) : Function.Surjective (intModHom n q) := by
  classical
  haveI : NeZero q := ⟨hq⟩
  intro y
  refine ⟨fun i => ((y i).val : ℤ), ?_⟩
  ext i
  change (((y i).val : ℤ) : ZMod q) = y i
  rw [Int.cast_natCast]
  exact ZMod.natCast_zmod_val (y i)

def modImage (n q : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : AddSubgroup (Fin n → ZMod q) :=
  (columnLattice A).toAddSubgroup.map (intModHom n q)

lemma modImage_card_lower {n q : ℕ} (hq : 0 < q) (A : Matrix (Fin n) (Fin n) ℤ)
    (hdet : A.det ≠ 0) :
    q ^ n ≤ Nat.card (modImage n q A) * A.det.natAbs := by
  classical
  haveI hnz : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let L := (columnLattice A).toAddSubgroup
  let phi := intModHom n q
  let I := modImage n q A
  have hdetpos : 0 < A.det.natAbs := Int.natAbs_pos.mpr hdet
  have hLindex : L.index = A.det.natAbs := columnLattice_index_eq_abs_det A hdet
  haveI hfi : L.FiniteIndex := ⟨by rw [hLindex]; omega⟩
  have hindex : I.index = (L ⊔ phi.ker).index := by
    have h := AddSubgroup.index_map (H := L) (f := phi)
    change (L.map phi).index = _
    rw [h, phi.range_eq_top_of_surjective (intModHom_surjective n q (Nat.ne_of_gt hq))]
    simp
  have hle : (L ⊔ phi.ker).index ≤ L.index := AddSubgroup.index_antitone le_sup_left
  have hcardcod : Nat.card (Fin n → ZMod q) = q ^ n := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hcardindex : Nat.card I * I.index = Nat.card (Fin n → ZMod q) :=
    AddSubgroup.card_mul_index I
  calc
    q ^ n = Nat.card (Fin n → ZMod q) := hcardcod.symm
    _ = Nat.card I * I.index := hcardindex.symm
    _ = Nat.card I * (L ⊔ phi.ker).index := by rw [hindex]
    _ ≤ Nat.card I * L.index := Nat.mul_le_mul_left _ hle
    _ = Nat.card I * A.det.natAbs := by rw [hLindex]

end
end P312II
