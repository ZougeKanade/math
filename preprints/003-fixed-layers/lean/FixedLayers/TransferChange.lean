module

public import FixedLayers.Chart
public import FixedLayers.ExclusionBridge
public import FixedLayers.TransferStatement

/-! # Evaluating symmetric profiles on actual squarefree integers -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace FixedLayers
open Exclusion

def «change» (K : ℕ) (F : Factors) (m : ℕ) : ℝ :=
  if 1 < m ∧ Squarefree m ∧ m.primeFactors.card ≤ K then
    F _ (orderedCoord m (defaultOrdering m))
  else 0

namespace Transfer

theorem card_eq_length {m : ℕ} (hsq : Squarefree m) :
    m.primeFactors.card = m.primeFactorsList.length :=
  List.toFinset_card_of_nodup hsq.nodup_primeFactorsList

theorem shape_singleton {K : ℕ} {η C : ℝ} {F : Factors}
    (hf : Shape K η C F) {j : ℕ} (hj : j = 1) {x : Vec j} (hx : x ∈ simplex j) :
    F j x = -1 := by
  subst j
  have hs : x 0 = 1 := by simpa using hx.2
  have he : x = fun _ => 1 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1), hs]
  rw [he, hf.1]

end Transfer

theorem Shape.changeAt {K : ℕ} {η C : ℝ} {F : Factors}
    (hf : Shape K η C F) (hk : 1 ≤ K) (hc : 0 ≤ C) (L : ℕ) :
    ChangeAt K L C (FixedLayers.change K F) := by
  refine ⟨by simp [FixedLayers.change], ?_⟩
  intro m _
  unfold FixedLayers.change
  split
  · rename_i h
    obtain ⟨hm, hsq, hj⟩ := h
    have hj' : 1 ≤ m.primeFactors.card :=
      card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
    have hx := orderedCoord_mem_simplex hm hsq (defaultOrdering m)
    have hb := ((hf.2 _ hj' hj).2 _ hx).1
    refine ⟨hb.1, hb.2, fun hp => ?_, fun hlt => ?_⟩
    · exact Transfer.shape_singleton hf (by simp [hp.primeFactors]) hx
    · exact False.elim (Nat.not_lt_of_ge
        ((Transfer.card_eq_length hsq).symm.le.trans hj) hlt)
  · rename_i h
    refine ⟨by norm_num, hc, fun hp => ?_, fun _ => rfl⟩
    exact False.elim (h ⟨hp.one_lt, hp.prime.squarefree, by simpa [hp.primeFactors] using hk⟩)

theorem Shape.change_order {K : ℕ} {η C : ℝ} {F : Factors}
    (hf : Shape K η C F) {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    (hj : m.primeFactors.card ≤ K) {j : ℕ}
    (e : ↥m.primeFactors ≃ Fin j) :
    FixedLayers.change K F m = F j (orderedCoord m e) := by
  have he : m.primeFactors.card = j := by
    simpa using Fintype.card_congr e
  subst j
  rw [FixedLayers.change, ite_eq_left ⟨hm, hsq, hj⟩]
  have hj' : 1 ≤ m.primeFactors.card :=
    card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
  have hx := orderedCoord_mem_simplex hm hsq e
  let σ := (defaultOrdering m).symm.trans e
  have h : orderedCoord m (defaultOrdering m) = orderedCoord m e ∘ σ := by
    funext i
    simp [orderedCoord, σ]
  rw [h, ((hf.2 _ hj' hj).2 _ hx).2.2 σ]

end FixedLayers

