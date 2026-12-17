module

public import P312II.ModImage
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Upper bound for the size of a column-lattice image modulo q via its Z-rank. -/

@[expose] public section

open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

lemma modImage_card_le_finrank {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) (q : ℕ) (hq : 0 < q) :
    Nat.card (L.toAddSubgroup.map (intModHom n q)) ≤ q ^ Module.finrank ℤ L := by
  classical
  haveI hnz : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) L
  have hr : Module.finrank ℤ L = r := by
    rw [Module.finrank_eq_card_basis b]
    simp
  rw [hr]
  let φ : L →+ (Fin n → ZMod q) := {
    toFun := fun x => intModHom n q x.1
    map_zero' := by simp
    map_add' := by intro x y; simp }
  have hrange : φ.range = L.toAddSubgroup.map (intModHom n q) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← hrange]
  let eL : (Fin r → ℤ) ≃ₗ[ℤ] L := b.equivFun.symm
  let ψ : (Fin r → ℤ) →+ φ.range :=
    (φ.rangeRestrict).comp eL.toLinearMap.toAddMonoidHom
  have hψsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, hx⟩ := y.2
    refine ⟨eL.symm x, ?_⟩
    apply Subtype.ext
    change φ (eL (eL.symm x)) = y.1
    rw [LinearEquiv.apply_symm_apply]
    exact hx
  have hker : (intModHom r q).ker ≤ ψ.ker := by
    intro c hc
    have hci : ∀ i, (c i : ZMod q) = 0 := by
      intro i
      have := congrFun hc i
      simpa [intModHom] using this
    have hdiv : ∀ i, ∃ d : ℤ, c i = (q : ℤ) * d := by
      intro i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) q).mp (hci i)
    choose d hd using hdiv
    have hvec : c = (q : ℤ) • d := by
      ext i
      simp [hd i]
    show ψ c = 0
    rw [hvec, map_zsmul]
    apply Subtype.ext
    ext i
    simp
  let α := QuotientAddGroup.lift (intModHom r q).ker ψ hker
  have hαsurj : Function.Surjective α :=
    QuotientAddGroup.lift_surjective_of_surjective (intModHom r q).ker ψ hψsurj hker
  have hcard : Nat.card φ.range ≤ Nat.card ((Fin r → ℤ) ⧸ (intModHom r q).ker) :=
    Nat.card_le_card_of_surjective α hαsurj
  have hquot : Nat.card ((Fin r → ℤ) ⧸ (intModHom r q).ker) =
      Nat.card (Fin r → ZMod q) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (intModHom r q)
      (intModHom_surjective r q (Nat.ne_of_gt hq))).toEquiv
  have hcod : Nat.card (Fin r → ZMod q) = q ^ r := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  rw [hquot, hcod] at hcard
  exact hcard

end
end P312II
