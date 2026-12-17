module

public import P312II.Rank

/-! Rank monotonicity under column restrictions. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

lemma Hd_mono_subset (T : TableData) {I J : Finset ℕ} (hIJ : I ⊆ J) (d : ℕ) :
    Hd T I d ≤ Hd T J d := by
  classical
  let rho : (J → ℚ) →ₗ[ℚ] (I → ℚ) := {
    toFun := fun f i => f ⟨i.1, hIJ i.2⟩
    map_add' := by intro f g; rfl
    map_smul' := by intro a f; rfl }
  have hrange : LinearMap.range (evalMap T I d) =
      (LinearMap.range (evalMap T J d)).map rho := by
    rw [← LinearMap.range_comp]
    rfl
  calc Hd T I d = Module.finrank ℚ (LinearMap.range (evalMap T I d)) := rfl
    _ = Module.finrank ℚ ((LinearMap.range (evalMap T J d)).map rho) := by rw [hrange]
    _ ≤ Module.finrank ℚ (LinearMap.range (evalMap T J d)) :=
        Submodule.finrank_map_le rho (LinearMap.range (evalMap T J d))
    _ = Hd T J d := rfl


lemma Hd_le_card_of_determines (T : TableData) (I : Finset ℕ) (d : ℕ)
    (S : Finset ℕ) (hSsub : S ⊆ I)
    (hS : ∀ f : MvPolynomial.restrictTotalDegree T.Q ℚ d,
      (∀ p ∈ S, evalAt T p f.1 = 0) → ∀ p ∈ I, evalAt T p f.1 = 0) :
    Hd T I d ≤ S.card := by
  classical
  let V := LinearMap.range (evalMap T I d)
  let φ : S → Module.Dual ℚ V := fun s =>
    { toFun := fun v => v.1 ⟨s.1, hSsub s.2⟩
      map_add' := by intro x y; simp
      map_smul' := by intro a x; simp }
  have hker : ⨅ s : S, LinearMap.ker (φ s) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro v hv
    obtain ⟨f, hfv⟩ := v.2
    have hvfun : (v.1 : I → ℚ) = evalMap T I d f := hfv.symm
    have hzero : ∀ s : S, evalAt T (s : ℕ) f.1 = 0 := by
      intro s
      have hmem : (v.1 : I → ℚ) ⟨s.1, hSsub s.2⟩ = 0 := by
        simpa [φ, LinearMap.mem_ker] using (Submodule.mem_iInf _).1 hv s
      have hms := congrFun hvfun ⟨s.1, hSsub s.2⟩
      simp only [evalMap_apply_apply] at hms
      rw [← hms]
      exact hmem
    have hall : ∀ p ∈ I, evalAt T p f.1 = 0 := by
      apply hS f
      intro p hp
      exact hzero ⟨p, hp⟩
    apply Subtype.ext
    funext p
    have hp := congrFun hvfun p
    simp only [evalMap_apply_apply] at hp
    rw [hp]
    exact hall p.1 p.2
  have hspan : Submodule.span ℚ (Set.range φ) = ⊤ := by
    rw [eq_top_iff]
    intro K _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := φ) (K := K)
    rw [hker]
    exact bot_le
  have hle := finrank_range_le_card (R := ℚ) φ
  change Module.finrank ℚ (Submodule.span ℚ (Set.range φ)) ≤ Fintype.card S at hle
  rw [hspan] at hle
  have hdual : Module.finrank ℚ (Module.Dual ℚ V) = Hd T I d := by
    rw [Subspace.dual_finrank_eq]
    rfl
  simpa [hdual] using hle

lemma Hd_union_le (T : TableData) (I J : Finset ℕ) (d : ℕ) :
    Hd T (I ∪ J) d ≤ Hd T I d + Hd T J d := by
  classical
  obtain ⟨SI, hSI, hcardI, hdetI⟩ := exists_basis_cols T I d
  obtain ⟨SJ, hSJ, hcardJ, hdetJ⟩ := exists_basis_cols T J d
  let S := SI ∪ SJ
  have hSsub : S ⊆ I ∪ J := Finset.union_subset_union hSI hSJ
  have hdet : ∀ f : MvPolynomial.restrictTotalDegree T.Q ℚ d,
      (∀ p ∈ S, evalAt T p f.1 = 0) → ∀ p ∈ I ∪ J, evalAt T p f.1 = 0 := by
    intro f hf p hp
    rcases Finset.mem_union.mp hp with hpI | hpJ
    · exact hdetI f (fun s hs => hf s (Finset.mem_union_left _ hs)) p hpI
    · exact hdetJ f (fun s hs => hf s (Finset.mem_union_right _ hs)) p hpJ
  have h := Hd_le_card_of_determines T (I ∪ J) d S hSsub hdet
  calc Hd T (I ∪ J) d ≤ S.card := h
    _ ≤ SI.card + SJ.card := Finset.card_union_le _ _
    _ = Hd T I d + Hd T J d := by rw [hcardI, hcardJ]

end
end P312II
