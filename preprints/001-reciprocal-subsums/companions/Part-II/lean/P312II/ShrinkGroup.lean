module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

open scoped BigOperators

@[expose] public section

namespace P312II

noncomputable section

lemma exists_small_grouping {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (w : α → ℕ) (s : ℕ) (hs : 0 < s)
    (hw : ∀ i ∈ S, w i ≤ s / 2) :
    ∃ G : Finset (Finset α),
      (∀ g ∈ G, g ⊆ S ∧ g.Nonempty ∧ (∑ i ∈ g, w i) ≤ s) ∧
      (∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h) ∧
      (∀ i ∈ S, ∃ g ∈ G, i ∈ g) ∧
      G.card ≤ 1 + (2 * (∑ i ∈ S, w i)) / s := by
  classical
  let P : Finset (Finset α) → Prop := fun G =>
    (∀ g ∈ G, g ⊆ S ∧ g.Nonempty ∧ (∑ i ∈ g, w i) ≤ s) ∧
    (∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h)
  have hPempty : P ∅ := by simp [P]
  let cand : Finset (Finset (Finset α)) := S.powerset.powerset.filter P
  have hcand : cand.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [cand, hPempty]
  let B : ℤ := (S.powerset.card : ℤ) + 1
  let meas : Finset (Finset α) → ℤ := fun H =>
    ((H.biUnion id).card : ℤ) * B - (H.card : ℤ)
  obtain ⟨G, hGcand, hGmax⟩ := Finset.exists_max_image cand meas hcand
  have hGP : P G := (Finset.mem_filter.mp hGcand).2
  have mem_cand : ∀ H : Finset (Finset α), (∀ g ∈ H, g ⊆ S) → P H → H ∈ cand := by
    intro H hHS hHP
    rw [Finset.mem_filter]
    refine ⟨?_, hHP⟩
    rw [Finset.mem_powerset]
    intro g hg
    rw [Finset.mem_powerset]
    exact hHS g hg
  refine ⟨G, hGP.1, hGP.2, ?_, ?_⟩
  · intro i hi
    by_contra hnot
    have hnotmem : ∀ g ∈ G, i ∉ g := by
      intro g hg hig
      exact hnot ⟨g, hg, hig⟩
    let g0 : Finset α := {i}
    have hg0not : g0 ∉ G := by
      intro hm
      exact hnot ⟨g0, hm, by simp [g0]⟩
    have hPins : P (insert g0 G) := by
      constructor
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hgG
        · exact ⟨by simpa [g0] using Finset.singleton_subset_iff.mpr hi,
            by simp [g0], by simpa [g0] using (le_trans (hw i hi) (Nat.div_le_self s 2))⟩
        · exact hGP.1 g hgG
      · intro g hg h hh hne
        rcases Finset.mem_insert.mp hg with rfl | hgG
        · rcases Finset.mem_insert.mp hh with rfl | hhG
          · exact (hne rfl).elim
          · have : i ∉ h := hnotmem h hhG
            simp [g0, this]
        · rcases Finset.mem_insert.mp hh with rfl | hhG
          · have : i ∉ g := hnotmem g hgG
            simp [g0, Finset.disjoint_left, this]
          · exact hGP.2 g hgG h hhG hne
    have hsubins : ∀ g ∈ insert g0 G, g ⊆ S := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgG
      · exact Finset.singleton_subset_iff.mpr hi
      · exact (hGP.1 g hgG).1
    have hcandins : insert g0 G ∈ cand := mem_cand _ hsubins hPins
    have hi_not_cover : i ∉ G.biUnion id := by
      intro hm
      rw [Finset.mem_biUnion] at hm
      obtain ⟨k, hk, hik⟩ := hm
      exact hnot ⟨k, hk, hik⟩
    have hcovins : (insert g0 G).biUnion id = insert i (G.biUnion id) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, id_eq]
      constructor
      · rintro ⟨k, hk, hxk⟩
        rcases hk with rfl | hkG
        · exact Or.inl (by simpa [g0] using hxk)
        · exact Or.inr ⟨k, hkG, hxk⟩
      · rintro (rfl | ⟨k, hkG, hxk⟩)
        · exact ⟨g0, Or.inl rfl, by simp [g0]⟩
        · exact ⟨k, Or.inr hkG, hxk⟩
    have hpowpos : 0 < S.powerset.card := Finset.card_pos.mpr ⟨∅, by simp⟩
    have hB2 : (2 : ℤ) ≤ B := by dsimp only [B]; omega
    have hmeasinc : meas (insert g0 G) = meas G + (B - 1) := by
      dsimp only [meas]
      rw [hcovins, Finset.card_insert_of_notMem hi_not_cover,
        Finset.card_insert_of_notMem hg0not]
      push_cast
      ring
    have hle := hGmax _ hcandins
    rw [hmeasinc] at hle
    omega
  · have hatmost : ∀ g ∈ G, ∀ h ∈ G,
        (∑ i ∈ g, w i) ≤ s / 2 → (∑ i ∈ h, w i) ≤ s / 2 → g = h := by
      intro g hg h hh hgsum hhsum
      by_contra hne
      let u : Finset α := g ∪ h
      let R : Finset (Finset α) := (G.erase g).erase h
      have hdisj : Disjoint g h := hGP.2 g hg h hh hne
      have husum : (∑ i ∈ u, w i) ≤ s := by
        dsimp only [u]
        rw [Finset.sum_union hdisj]
        omega
      have hug : g.Nonempty := (hGP.1 g hg).2.1
      have hhne : h.Nonempty := (hGP.1 h hh).2.1
      have huS : u ⊆ S := Finset.union_subset (hGP.1 g hg).1 (hGP.1 h hh).1
      have huNe : u.Nonempty := hug.mono Finset.subset_union_left
      have huNot : u ∉ R := by
        intro huR
        have huG : u ∈ G := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huR)
        have hune_g : u ≠ g := by
          intro heq
          have hsub : h ⊆ g := by
            rw [← heq]
            exact Finset.subset_union_right
          have hdiag : Disjoint h h := Finset.disjoint_of_subset_left hsub hdisj
          exact hhne.ne_empty (by simpa using hdiag)
        have hdug : Disjoint u g := hGP.2 u huG g hg hune_g
        have hdiagg : Disjoint g g := Finset.disjoint_of_subset_left Finset.subset_union_left hdug
        exact hug.ne_empty (by simpa using hdiagg)
      have hG'P : P (insert u R) := by
        constructor
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hkR
          · exact ⟨huS, huNe, husum⟩
          · exact hGP.1 k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkR))
        · intro k hk l hl hkl
          rcases Finset.mem_insert.mp hk with rfl | hkR
          · rcases Finset.mem_insert.mp hl with rfl | hlR
            · exact (hkl rfl).elim
            · have hlG : l ∈ G := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hlR)
              have hlg : l ≠ g := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hlR)).1
              have hlh : l ≠ h := (Finset.mem_erase.mp hlR).1
              have h1 : Disjoint g l := hGP.2 g hg l hlG (Ne.symm hlg)
              have h2 : Disjoint h l := hGP.2 h hh l hlG (Ne.symm hlh)
              rw [Finset.disjoint_union_left]
              exact ⟨h1, h2⟩
          · rcases Finset.mem_insert.mp hl with rfl | hlR
            · have hkG : k ∈ G := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkR)
              have hkg : k ≠ g := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hkR)).1
              have hkh : k ≠ h := (Finset.mem_erase.mp hkR).1
              have h1 : Disjoint k g := hGP.2 k hkG g hg hkg
              have h2 : Disjoint k h := hGP.2 k hkG h hh hkh
              rw [Finset.disjoint_union_right]
              exact ⟨h1, h2⟩
            · have hkG : k ∈ G := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkR)
              have hlG : l ∈ G := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hlR)
              exact hGP.2 k hkG l hlG hkl
      have hsubG' : ∀ k ∈ insert u R, k ⊆ S := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkR
        · exact huS
        · exact (hGP.1 k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkR))).1
      have hcandins : insert u R ∈ cand := mem_cand _ hsubG' hG'P
      have hG2 : 2 ≤ G.card := by
        have hsub : ({g, h} : Finset (Finset α)) ⊆ G := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hg
          · exact hh
        have hpair : ({g, h} : Finset (Finset α)).card = 2 := by simp [hne]
        calc 2 = ({g, h} : Finset (Finset α)).card := hpair.symm
          _ ≤ G.card := Finset.card_le_card hsub
      have hhEr : h ∈ G.erase g := Finset.mem_erase.mpr ⟨Ne.symm hne, hh⟩
      have hcard1 := Finset.card_erase_of_mem hg
      have hcard2 := Finset.card_erase_of_mem hhEr
      have hcardR : R.card = G.card - 2 := by
        dsimp only [R]
        rw [hcard2, hcard1]
        omega
      have hcardG' : (insert u R).card = G.card - 1 := by
        rw [Finset.card_insert_of_notMem huNot, hcardR]
        omega
      have hcov_eq : (insert u R).biUnion id = G.biUnion id := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_insert, id_eq]
        constructor
        · rintro ⟨a, hA, hxa⟩
          rcases hA with rfl | hR
          · rcases Finset.mem_union.mp hxa with hxg | hxh
            · exact ⟨g, hg, hxg⟩
            · exact ⟨h, hh, hxh⟩
          · rw [Finset.mem_erase, Finset.mem_erase] at hR
            exact ⟨a, hR.2.2, hxa⟩
        · rintro ⟨a, haG, hxa⟩
          by_cases haga : a = g
          · rw [haga] at hxa
            exact ⟨g ∪ h, Or.inl rfl, Finset.mem_union_left _ hxa⟩
          · by_cases hah : a = h
            · rw [hah] at hxa
              exact ⟨g ∪ h, Or.inl rfl, Finset.mem_union_right _ hxa⟩
            · exact ⟨a, Or.inr (Finset.mem_erase.mpr ⟨hah,
                Finset.mem_erase.mpr ⟨haga, haG⟩⟩), hxa⟩
      have hmeasinc : meas (insert u R) = meas G + 1 := by
        dsimp only [meas]
        rw [hcov_eq, hcardG']
        have hG1 : (1 : ℤ) ≤ (G.card : ℤ) := by exact_mod_cast (by omega : 1 ≤ G.card)
        rw [Nat.cast_sub (by omega : 1 ≤ G.card)]
        push_cast
        ring
      have hle := hGmax _ hcandins
      rw [hmeasinc] at hle
      omega
    let half := fun g : Finset α => (∑ i ∈ g, w i) ≤ s / 2
    let B : Finset (Finset α) := G.filter half
    let big : Finset (Finset α) := G.filter (fun g => ¬ half g)
    have hBcard : B.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro g hg h hh
      exact hatmost g (Finset.mem_filter.mp hg).1 h (Finset.mem_filter.mp hh).1
        (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hh).2
    have hpart : B.card + big.card = G.card := by
      simpa [B, big, half] using Finset.card_filter_add_card_filter_not (s := G) (p := half)
    have hdisjbig : (big : Set (Finset α)).PairwiseDisjoint id := by
      intro g hg h hh hne
      exact hGP.2 g (Finset.mem_filter.mp hg).1 h (Finset.mem_filter.mp hh).1 hne
    have hsum_big : (∑ g ∈ big, ∑ i ∈ g, w i) = ∑ i ∈ big.biUnion id, w i := by
      exact (Finset.sum_biUnion hdisjbig).symm
    have hbiSub : big.biUnion id ⊆ S := by
      intro i hi
      rw [Finset.mem_biUnion] at hi
      obtain ⟨g, hg, hig⟩ := hi
      exact (hGP.1 g (Finset.mem_filter.mp hg).1).1 hig
    have hsum_le_S : (∑ i ∈ big.biUnion id, w i) ≤ ∑ i ∈ S, w i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hbiSub
      intro i hi hgi
      omega
    have hbigsum_le : (∑ g ∈ big, ∑ i ∈ g, w i) ≤ ∑ i ∈ S, w i := by
      rw [hsum_big]
      exact hsum_le_S
    have hbigmul : big.card * s ≤ 2 * (∑ i ∈ S, w i) := by
      calc big.card * s = ∑ g ∈ big, s := by simp
        _ ≤ ∑ g ∈ big, 2 * (∑ i ∈ g, w i) := by
          apply Finset.sum_le_sum
          intro g hg
          have hnot := (Finset.mem_filter.mp hg).2
          have hgt : s / 2 < ∑ i ∈ g, w i := Nat.lt_of_not_ge hnot
          omega
        _ = 2 * (∑ g ∈ big, ∑ i ∈ g, w i) := by rw [Finset.mul_sum]
        _ ≤ 2 * (∑ i ∈ S, w i) := by nlinarith [hbigsum_le]
    have hbigdiv : big.card ≤ (2 * (∑ i ∈ S, w i)) / s :=
      (Nat.le_div_iff_mul_le hs).mpr hbigmul
    omega

end

end P312II
