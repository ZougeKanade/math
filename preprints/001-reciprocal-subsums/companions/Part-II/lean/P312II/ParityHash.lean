module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

/-! Linear parity hashes mixing a small collection of parity vectors. -/

open scoped BigOperators
set_option linter.style.haveILetI false

namespace P312II
noncomputable section

def dot2 {Q : Type*} [Fintype Q] (c z : Q → ZMod 2) : ZMod 2 :=
  ∑ q, c q * z q

lemma dot2_sub_right {Q : Type*} [Fintype Q] (c z z' : Q → ZMod 2) :
    dot2 c (fun q => z q - z' q) = dot2 c z - dot2 c z' := by
  simp [dot2, mul_sub, Finset.sum_sub_distrib]

lemma dot2_add_at {Q : Type*} [Fintype Q] [DecidableEq Q]
    (c : Q → ZMod 2) (q0 : Q) (t : ZMod 2) (d : Q → ZMod 2) :
    dot2 (fun q => c q + (if q = q0 then t else 0)) d = dot2 c d + t * d q0 := by
  classical
  unfold dot2
  have hterm : ∀ q, (c q + (if q = q0 then t else 0)) * d q =
      c q * d q + (if q = q0 then t * d q0 else 0) := by
    intro q
    by_cases hq : q = q0
    · subst hq; simp; ring
    · simp [hq]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma dot2_sub_at {Q : Type*} [Fintype Q] [DecidableEq Q]
    (c : Q → ZMod 2) (q0 : Q) (t : ZMod 2) (d : Q → ZMod 2) :
    dot2 (fun q => c q - (if q = q0 then t else 0)) d = dot2 c d - t * d q0 := by
  classical
  unfold dot2
  have hterm : ∀ q, (c q - (if q = q0 then t else 0)) * d q =
      c q * d q - (if q = q0 then t * d q0 else 0) := by
    intro q
    by_cases hq : q = q0
    · subst hq; simp; ring
    · simp [hq]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

/-- A nonzero linear equation on `(ZMod 2)^Q` cuts out exactly half of the space. -/
lemma card_zero_dot {Q : Type*} [Fintype Q] [DecidableEq Q]
    (d : Q → ZMod 2) (hd : ∃ q, d q ≠ 0) :
    (Finset.univ.filter (fun c : Q → ZMod 2 => dot2 c d = 0)).card =
      2 ^ (Fintype.card Q - 1) := by
  classical
  let q0 : Q := hd.choose
  have hq0 : d q0 ≠ 0 := hd.choose_spec
  let e : {c : Q → ZMod 2 // dot2 c d = 0} × ZMod 2 ≃ (Q → ZMod 2) :=
  { toFun := fun x q => x.1.1 q + (if q = q0 then x.2 else 0)
    invFun := fun c =>
      (⟨fun q => c q - (if q = q0 then dot2 c d * (d q0)⁻¹ else 0), by
          rw [dot2_sub_at]
          field_simp [hq0]
          ring⟩, dot2 c d * (d q0)⁻¹)
    left_inv := by
      intro x
      apply Prod.ext
      · apply Subtype.ext
        funext q
        by_cases hq : q = q0
        · subst hq
          simp only
          rw [dot2_add_at]
          have hx : dot2 x.1.1 d = 0 := x.1.2
          rw [hx]
          simp only [zero_add, ite_true]
          field_simp [hq0]
          ring
        · simp [hq]
      · simp only
        rw [dot2_add_at]
        have hx : dot2 x.1.1 d = 0 := x.1.2
        rw [hx]
        field_simp [hq0]
        ring
    right_inv := by
      intro c
      funext q
      by_cases hq : q = q0
      · subst hq
        simp only
        ring
      · simp [hq] }
  have hc : Fintype.card {c : Q → ZMod 2 // dot2 c d = 0} * 2 =
      2 ^ Fintype.card Q := by
    have hprod : Fintype.card ({c : Q → ZMod 2 // dot2 c d = 0} × ZMod 2) =
        Fintype.card {c : Q → ZMod 2 // dot2 c d = 0} * Fintype.card (ZMod 2) :=
      Fintype.card_prod _ _
    calc
      Fintype.card {c : Q → ZMod 2 // dot2 c d = 0} * 2
          = Fintype.card {c : Q → ZMod 2 // dot2 c d = 0} * Fintype.card (ZMod 2) := by
              rw [show Fintype.card (ZMod 2) = 2 by simp]
      _ = Fintype.card ({c : Q → ZMod 2 // dot2 c d = 0} × ZMod 2) := hprod.symm
      _ = Fintype.card (Q → ZMod 2) := Fintype.card_congr e
      _ = 2 ^ Fintype.card Q := by simp
  have hn : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q0⟩
  rw [← Fintype.card_subtype]
  have hpow : 2 ^ Fintype.card Q = 2 * 2 ^ (Fintype.card Q - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card Q ≠ 0 by omega)
    rw [hm]
    simp only [Nat.succ_sub_one, pow_succ]
    ring
  omega

/-- If `4 * |S|^2 < 2^u`, some `u`-tuple of linear parity forms is injective on `S`. -/
lemma exists_dot2_separating {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : Finset (Q → ZMod 2)) (u : ℕ) (hcard : 4 * S.card ^ 2 < 2 ^ u) :
    ∃ c : Fin u → Q → ZMod 2,
      ∀ z ∈ S, ∀ z' ∈ S, (∀ i, dot2 (c i) z = dot2 (c i) z') → z = z' := by
  classical
  by_cases hm : S.card ≤ 1
  · refine ⟨fun _ _ => 0, ?_⟩
    intro z hz z' hz' _
    exact Finset.card_le_one.mp hm z hz z' hz'
  · have hm2 : 2 ≤ S.card := by omega
    obtain ⟨z0, hz0, z1, hz1, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hn : 0 < Fintype.card Q := by
      rw [Fintype.card_pos_iff]
      by_contra h
      have : IsEmpty Q := not_nonempty_iff.mp h
      exact hne (Subsingleton.elim z0 z1)
    let C := Fin u → Q → ZMod 2
    let bad : (Q → ZMod 2) × (Q → ZMod 2) → Finset C := fun t =>
      Finset.univ.filter (fun c => ∀ i, dot2 (c i) t.1 = dot2 (c i) t.2)
    let pairs : Finset ((Q → ZMod 2) × (Q → ZMod 2)) :=
      (S ×ˢ S).filter (fun t => t.1 ≠ t.2)
    have hpaircard : pairs.card ≤ S.card ^ 2 := by
      calc pairs.card ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
        _ = S.card ^ 2 := by simp [sq]
    have hbadcard : ∀ t ∈ pairs, (bad t).card = (2 ^ (Fintype.card Q - 1)) ^ u := by
      intro t ht
      have hne_pair : t.1 ≠ t.2 := (Finset.mem_filter.mp ht).2
      let d : Q → ZMod 2 := fun q => t.1 q - t.2 q
      have hd : ∃ q, d q ≠ 0 := by
        by_contra h
        apply hne_pair
        funext q
        have hq : ¬ d q ≠ 0 := not_exists.mp h q
        have hq0 : d q = 0 := not_not.mp hq
        exact sub_eq_zero.mp hq0
      have hiff : ∀ c : Q → ZMod 2,
          dot2 c t.1 = dot2 c t.2 ↔ dot2 c d = 0 := by
        intro c
        have hd_eq : dot2 c d = dot2 c t.1 - dot2 c t.2 :=
          dot2_sub_right c t.1 t.2
        rw [hd_eq]
        exact sub_eq_zero.symm
      have hbad : (bad t) = Finset.univ.filter
          (fun c : Fin u → Q → ZMod 2 => ∀ i, dot2 (c i) d = 0) := by
        ext c
        simp [bad, hiff]
      rw [hbad, ← Fintype.card_subtype]
      let e1 : {c : Fin u → Q → ZMod 2 // ∀ i, dot2 (c i) d = 0} ≃
          (Fin u → {c : Q → ZMod 2 // dot2 c d = 0}) :=
      { toFun := fun c i => ⟨c.1 i, c.2 i⟩
        invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
        left_inv := by intro c; rfl
        right_inv := by intro f; rfl }
      have hcd : Fintype.card {c : Q → ZMod 2 // dot2 c d = 0} =
          2 ^ (Fintype.card Q - 1) := by
        rw [Fintype.card_subtype]
        exact card_zero_dot d hd
      rw [Fintype.card_congr e1, Fintype.card_fun, hcd]
      simp
    let U : Finset C := pairs.biUnion bad
    have hU : U.card ≤ pairs.card * (2 ^ (Fintype.card Q - 1)) ^ u := by
      calc U.card ≤ ∑ t ∈ pairs, (bad t).card := Finset.card_biUnion_le
        _ = ∑ _t ∈ pairs, (2 ^ (Fintype.card Q - 1)) ^ u := by
          apply Finset.sum_congr rfl
          intro t ht
          exact hbadcard t ht
        _ = pairs.card * (2 ^ (Fintype.card Q - 1)) ^ u := by simp
    have hm_small : S.card ^ 2 < 2 ^ u := by nlinarith
    have hlt : pairs.card * (2 ^ (Fintype.card Q - 1)) ^ u <
        (Finset.univ : Finset C).card := by
      rw [Finset.card_univ]
      dsimp only [C]
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hs : 2 * 2 ^ (Fintype.card Q - 1) = 2 ^ Fintype.card Q := by
        rw [← pow_succ']
        congr 1
        omega
      calc pairs.card * (2 ^ (Fintype.card Q - 1)) ^ u
          ≤ S.card ^ 2 * (2 ^ (Fintype.card Q - 1)) ^ u := by
            exact Nat.mul_le_mul_right _ hpaircard
        _ < 2 ^ u * (2 ^ (Fintype.card Q - 1)) ^ u := by
            exact Nat.mul_lt_mul_of_pos_right hm_small (pow_pos (by norm_num) _)
        _ = (2 * 2 ^ (Fintype.card Q - 1)) ^ u := by rw [mul_pow]
        _ = (2 ^ Fintype.card Q) ^ u := by rw [hs]
    obtain ⟨c, hc_univ, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by omega : U.card < (Finset.univ : Finset C).card)
    refine ⟨c, ?_⟩
    intro z hz z' hz' heq
    by_contra hne_z
    apply hc_not
    apply Finset.mem_biUnion.mpr
    refine ⟨(z, z'), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hz'⟩, hne_z⟩
    · simp [bad, heq]

end
end P312II
