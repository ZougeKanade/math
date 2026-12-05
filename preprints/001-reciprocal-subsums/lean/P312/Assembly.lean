module

public import P312.Bands
public import P312.Compression
public import P312.Index
public import P312.Inversion
public import P312.Counting
public import P312.Light

/-! Assembly of the two estimates. The analytic inputs are explicit
propositions. Only the forward implication of the reduction is unconditional
in this file. -/

@[expose] public section

namespace P312

/-- The easy direction includes the length quantifier of the frozen problem. -/
theorem restricted_of_frozen (h : Frozen) : LinearBound Restricted :=
  linear_restrict (linear_iff.mp (frozen_iff.mp h))

private theorem smallA :
    Estimate scale (fun x n _ => (n : ℝ) < scale x) := by
  refine ⟨1, one_pos, 1, ?_⟩
  intro x _ s _ hs hp
  have hsub : s.toFinset ⊆ Finset.Icc 1 ⌊scale x⌋₊ := by
    intro n hn
    have hm := Multiset.mem_toFinset.mp hn
    exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hs n hm).1,
      Nat.le_floor (le_of_lt (hp n hm))⟩
  have hc := Finset.card_le_card hsub
  simp at hc
  rw [one_mul]
  exact (mass_le_card_support hs).trans
    ((Nat.cast_le.mpr hc).trans (Nat.floor_le (sq_nonneg _)))

private theorem smallB :
    Estimate id (fun x n _ => n.Prime ∧ (n : ℝ) ≤ x * Real.log x) := by
  obtain ⟨C, hc, X, h⟩ := small_prime
  exact ⟨C, hc, X, fun x hx s _ hs hp => h x hx s hs hp⟩

private theorem lightA (hI : CommonInterval) : Estimate id LightBand := by
  obtain ⟨C, hc, X, h⟩ := light_prime hI
  exact ⟨C, hc, X, fun x hx s hb hs hp => h x hx s hb ⟨hs, hp⟩⟩

private theorem lightB (hI : CommonInterval) : Estimate id TailLight := by
  obtain ⟨C, hc, X, h⟩ := light_large_prime hI
  exact ⟨C, hc, X, fun x hx s hb hs hp => h x hx s hb ⟨hs, hp⟩⟩

private theorem absorb {f : ℝ → ℝ} (h : Estimate f (fun _ _ _ => True))
    (hf : ∀ x, 4 ≤ x → 1 ≤ f x) :
    ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x, X ≤ x → ∀ s, Bad x s → mass s ≤ C * f x := by
  obtain ⟨C, hc, X, h⟩ := h
  refine ⟨C + 1, by positivity, max X 4, ?_⟩
  intro x hx s hb
  have hx' := (le_max_right X 4).trans hx
  obtain ⟨t, ht, hs, hm⟩ := compress (by linarith : 0 < x) hb
  have hu := h x ((le_max_left X 4).trans hx) t ht hs (fun _ _ => trivial)
  linarith [hf x hx']

theorem general_assembly (hi : CommonInterval) (hc : Estimate id CompositeBand)
    (hp : Estimate scale HeavyA) : IndexedGeneral := by
  apply indexed_general_iff.mpr
  apply general_of_bound
  apply absorb (f := scale) _ (fun x hx => by linarith [le_four_scale (show 1 < x by linarith)])
  apply (hc.lift.union (smallA.union ((lightA hi).lift.union hp))).weaken
  intro x n r _
  by_cases h : n.Prime
  · right
    rcases lt_or_ge (n : ℝ) (scale x) with h₁ | h₁
    · exact Or.inl h₁
    right
    rcases le_or_gt r (Real.log x / x) with h₂ | h₂
    · exact Or.inl ⟨h,h₂⟩
    exact Or.inr ⟨h,h₁,h₂⟩
  exact Or.inl h

theorem reduction_assembly (hi : CommonInterval) (hc : Estimate id CompositeBand)
    (hp : Estimate id HeavyB) : Frozen ↔ LinearBound Restricted := by
  refine ⟨restricted_of_frozen, fun hm => frozen_iff.mpr (linear_iff.mpr ?_)⟩
  suffices h : Estimate id (fun _ _ _ => True) by
    obtain ⟨C, hc', X, h⟩ := absorb h (fun x hx => show 1 ≤ x by linarith)
    exact ⟨C, hc', X, fun x hx s hb _ => h x hx s hb⟩
  apply (hc.union (smallB.union ((lightA hi).union
    ((lightB hi).union (hp.union (middle_estimate hm)))))).weaken
  intro x n r _
  by_cases h : n.Prime
  · right
    rcases le_or_gt (n : ℝ) (x * Real.log x) with h₁ | h₁
    · exact Or.inl ⟨h,h₁⟩
    right
    rcases le_or_gt r (Real.log x / x) with h₂ | h₂
    · exact Or.inl ⟨h,h₂⟩
    right
    rcases lt_or_ge (n : ℝ) (Real.exp (Real.sqrt x)) with h₃ | h₃
    · exact Or.inr (Or.inr ⟨h,h₁,h₃,h₂⟩)
    rcases le_or_gt r (1 / Real.sqrt x) with h₄ | h₄
    · exact Or.inl ⟨h,h₃,h₄⟩
    exact Or.inr (Or.inl ⟨h,h₃,h₄⟩)
  exact Or.inl h

end P312
