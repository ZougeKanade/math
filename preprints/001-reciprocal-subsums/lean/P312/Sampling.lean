module

public import P312.Residues

/-! Finite averaging for the separated sample argument. -/

@[expose] public section

namespace P312

open Finset
open scoped Classical

private theorem swap_filter {α β : Type} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ s, ((t.filter (R a)).card : ℝ)) =
      ∑ b ∈ t, ((s.filter fun a => R a b).card : ℝ) := by
  simp only [← sum_boole]
  exact sum_comm

/-- Delete every surviving label that has a close neighbor in the sample.
A union bound over all other labels controls the number of deletions. -/
theorem sample_average {α : Type} (S : Finset α) (E : Finset ℕ) (k : ℕ)
    (ok : α → ℕ → Prop) (near : α → α → ℕ → Prop)
    {D P : ℝ} (hD : 0 < D) (hE : 0 < E.card)
    (hok : ∀ a ∈ S, E.card ≤ 2 * (E.filter (ok a)).card)
    (hnear : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ((E.filter (near a b)).card : ℝ) ≤ E.card / D)
    (hpack : ∀ f ∈ Fintype.piFinset (fun _ : Fin k => E), ∀ U ⊆ S,
      (∀ a ∈ U, ∀ j, ok a (f j)) →
      (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬∀ j, near a b (f j)) →
      (U.card : ℝ) ≤ P) :
    (S.card : ℝ) / 2^k - (S.card : ℝ)^2 / D^k ≤ P := by
  let Ω := Fintype.piFinset (fun _ : Fin k => E)
  let keep := fun a (f : Fin k → ℕ) =>
    (∀ j, ok a (f j)) ∧ ∀ b ∈ S, a ≠ b → ¬∀ j, near a b (f j)
  have hΩ : (Ω.card : ℝ) = (E.card : ℝ)^k := by
    simp [Ω]
  have hupper (f) (hf : f ∈ Ω) : ((S.filter fun a => keep a f).card : ℝ) ≤ P := by
    refine hpack f hf _ (filter_subset _ _) ?_ ?_
    · exact fun _ ha => (mem_filter.mp ha).2.1
    · exact fun _ ha b hb => (mem_filter.mp ha).2.2 b (mem_filter.mp hb).1
  have hlower (a) (ha : a ∈ S) :
      (E.card / 2 : ℝ)^k - S.card * (E.card / D : ℝ)^k ≤
        ((Ω.filter (keep a)).card : ℝ) := by
    let C := fun b => Ω.filter fun f => ∀ j, near a b (f j)
    let V := (S.erase a).biUnion C
    let G := Ω.filter fun f => ∀ j, ok a (f j)
    have hG : (E.card / 2 : ℝ)^k ≤ G.card := by
      unfold G Ω
      rw [sample_count, Nat.cast_pow]
      apply pow_le_pow_left₀ (by positivity)
      have h : (E.card : ℝ) ≤ 2 * (E.filter (ok a)).card := by exact_mod_cast hok a ha
      linarith
    have hV : (V.card : ℝ) ≤ S.card * (E.card / D : ℝ)^k := by
      calc
        _ ≤ ∑ b ∈ S.erase a, ((C b).card : ℝ) := by
          exact_mod_cast card_biUnion_le (s := S.erase a) (t := C)
        _ ≤ ∑ _b ∈ S.erase a, (E.card / D : ℝ)^k := by
          refine sum_le_sum fun b hb => ?_
          obtain ⟨hne, hb⟩ := mem_erase.mp hb
          unfold C Ω
          rw [sample_count, Nat.cast_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hnear a ha b hb hne.symm) _
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
            (by positivity)
    have hsub : G \ V ⊆ Ω.filter (keep a) := by
      intro f hf
      obtain ⟨hg, hn⟩ := mem_sdiff.mp hf
      obtain ⟨hf, ho⟩ := mem_filter.mp hg
      refine mem_filter.mpr ⟨hf, ho, ?_⟩
      intro b hb hne hnear'
      exact hn (mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hne.symm, hb⟩,
        mem_filter.mpr ⟨hf, hnear'⟩⟩)
    have h : (G.card : ℝ) ≤ (Ω.filter (keep a)).card + (V.card : ℝ) := by
      exact_mod_cast (show G.card ≤ (Ω.filter (keep a)).card + V.card from
        card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card hsub) _))
    linarith only [hG, hV, h]
  have h := (sum_le_sum hlower).trans
    ((swap_filter S Ω keep).le.trans (sum_le_sum hupper))
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hΩ, div_pow, div_pow] at h
  have he : 0 < (E.card : ℝ) := by exact_mod_cast hE
  apply le_of_mul_le_mul_left _ (pow_pos he k)
  convert h using 1; ring

/-- The fixed-size subset trick avoids a quadratic loss when the initial
class is very large. -/
theorem sample_class_bound {α : Type} (S : Finset α) (E : Finset ℕ) (k m : ℕ)
    (ok : α → ℕ → Prop) (near : α → α → ℕ → Prop)
    {D P : ℝ} (hD : 0 < D) (hE : 0 < E.card)
    (hok : ∀ a ∈ S, E.card ≤ 2 * (E.filter (ok a)).card)
    (hnear : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ((E.filter (near a b)).card : ℝ) ≤ E.card / D)
    (hpack : ∀ f ∈ Fintype.piFinset (fun _ : Fin k => E), ∀ U ⊆ S,
      (∀ a ∈ U, ∀ j, ok a (f j)) →
      (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬∀ j, near a b (f j)) →
      (U.card : ℝ) ≤ P)
    (hbig : 2 * P * 2^k < (m : ℝ)) (hsmall : 2 * (m : ℝ) * 2^k ≤ D^k) :
    S.card < m := by
  apply lt_of_not_ge
  intro hm
  obtain ⟨U, hu, hcard⟩ := exists_subset_card_eq hm
  have h := sample_average U E k ok near hD hE
    (fun a ha => hok a (hu ha))
    (fun a ha b hb => hnear a (hu ha) b (hu hb))
    (fun f hf V hv => hpack f hf V (hv.trans hu))
  rw [hcard] at h
  have h₁ : 2 * P < (m : ℝ) / 2^k := (lt_div_iff₀ (by positivity)).mpr hbig
  have h₂ : 2 * ((m : ℝ)^2 / D^k) ≤ (m : ℝ) / 2^k := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg m)]
  linarith only [h, h₁, h₂]

end P312
