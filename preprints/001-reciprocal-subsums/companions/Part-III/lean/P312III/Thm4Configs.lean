import P312III.Thm4Count

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- The zero pair in `ℤ × ℤ`. -/
abbrev zeroPair : ℤ × ℤ := (0, 0)

/-- Allowed local difference-value pairs at a prime `p` for direction `(a,a')`. -/
noncomputable def dirValsAt (p B : ℕ) (a a' : ℤ) : Finset (ℤ × ℤ) :=
  if hp : p.Prime then
    (dirBox B).filter fun uv : ℤ × ℤ =>
      uv ≠ zeroPair ∧
        ((a' : ZMod p) * (uv.1 : ZMod p) - (a : ZMod p) * (uv.2 : ZMod p) = 0)
  else ∅

lemma zero_notMem_dirValsAt (p B : ℕ) (a a' : ℤ) :
    zeroPair ∉ dirValsAt p B a a' := by
  unfold dirValsAt
  split_ifs with hp
  · rw [Finset.mem_filter]
    intro h
    exact h.2.1 rfl
  · simp

lemma card_dirValsAt {p B : ℕ} {a a' : ℤ} (hp : p.Prime) :
    (dirValsAt p B a a').card = dirCountAt B a a' p := by
  unfold dirValsAt
  rw [dite_eq_left hp, dirCountAt_prime hp]
  rfl

/-- Cardinality of functions with values in `{0} ∪ A_i` and support of size `k`
equals the `k`-th elementary symmetric sum of the cardinalities `#A_i`. -/
lemma card_support_piFinset {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → Finset (ℤ × ℤ)) (hzero : ∀ a, zeroPair ∉ A a) (k : ℕ) :
    ((Fintype.piFinset fun a : α => insert zeroPair (A a)).filter
        (fun v => (Finset.univ.filter fun a : α => v a ≠ zeroPair).card = k)).card
      = ∑ S ∈ (Finset.univ : Finset α).powersetCard k,
          ∏ a ∈ S, (A a).card := by
  classical
  let V : Finset (α → ℤ × ℤ) := Fintype.piFinset fun a : α => insert zeroPair (A a)
  let supp : (α → ℤ × ℤ) → Finset α := fun v =>
    Finset.univ.filter fun a : α => v a ≠ zeroPair
  let G : Finset (α → ℤ × ℤ) := V.filter fun v => (supp v).card = k
  let P : Finset (Finset α) := (Finset.univ : Finset α).powersetCard k
  have hmap : Set.MapsTo supp (G : Set (α → ℤ × ℤ)) (P : Set (Finset α)) := by
    intro v hv
    have hvG := Finset.mem_filter.mp hv
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro a ha
      exact Finset.mem_univ a
    · exact hvG.2
  have hcardG : G.card = ∑ S ∈ P, (G.filter fun v => supp v = S).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hfiber : ∀ S ∈ P,
      (G.filter fun v => supp v = S).card =
        ∏ a ∈ S, (A a).card := by
    intro S hS
    have hSsub : S ⊆ (Finset.univ : Finset α) := by
      intro a ha; exact Finset.mem_univ a
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let Fiber := G.filter fun v => supp v = S
    let Cod : Finset (S → ℤ × ℤ) :=
      Fintype.piFinset fun a : S => A (a : α)
    have hbij : Fiber.card = Cod.card := by
      apply Finset.card_bij
        (fun (v : α → ℤ × ℤ) (_hv : v ∈ Fiber) => fun a : S => v (a : α))
      · intro v hv
        have hvG := Finset.mem_filter.mp hv
        have hvS : supp v = S := hvG.2
        have hvV : v ∈ V := (Finset.mem_filter.mp hvG.1).1
        apply Fintype.mem_piFinset.mpr
        intro a
        have haS : (a : α) ∈ S := a.2
        have hne : v (a : α) ≠ zeroPair := by
          have hmem : (a : α) ∈ supp v := by rw [hvS]; exact haS
          exact (Finset.mem_filter.mp hmem).2
        have hvval : v (a : α) ∈ insert zeroPair (A (a : α)) :=
          (Fintype.mem_piFinset.mp hvV) (a : α)
        exact (Finset.mem_insert.mp hvval).resolve_left hne
      · intro v hv w hw heq
        have hvS : supp v = S := (Finset.mem_filter.mp hv).2
        have hwS : supp w = S := (Finset.mem_filter.mp hw).2
        funext a
        by_cases ha : a ∈ S
        · have := congrFun heq ⟨a, ha⟩
          exact this
        · have hva : a ∉ supp v := by rw [hvS]; exact ha
          have hwa : a ∉ supp w := by rw [hwS]; exact ha
          have h1 : v a = zeroPair := by
            by_contra hne
            exact hva (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have h2 : w a = zeroPair := by
            by_contra hne
            exact hwa (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          rw [h1, h2]
      · intro g hg
        let v : α → ℤ × ℤ := fun a =>
          if ha : a ∈ S then g ⟨a, ha⟩ else zeroPair
        have hvV : v ∈ V := by
          apply Fintype.mem_piFinset.mpr
          intro a
          by_cases ha : a ∈ S
          · dsimp only [v]
            rw [dif_pos ha]
            have hgval : g ⟨a, ha⟩ ∈ A a :=
              (Fintype.mem_piFinset.mp hg) ⟨a, ha⟩
            exact Finset.mem_insert_of_mem hgval
          · dsimp only [v]
            rw [dif_neg ha]
            exact Finset.mem_insert_self _ _
        have hvS : supp v = S := by
          ext a
          constructor
          · intro ha
            have hvne := (Finset.mem_filter.mp ha).2
            by_contra hnot
            have : v a = zeroPair := by
              dsimp only [v]; rw [dif_neg hnot]
            exact hvne this
          · intro haS
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp only [v]
            rw [dif_pos haS]
            intro hz
            have hgval : g ⟨a, haS⟩ ∈ A a :=
              (Fintype.mem_piFinset.mp hg) ⟨a, haS⟩
            have hz' : g ⟨a, haS⟩ = zeroPair := hz
            rw [hz'] at hgval
            exact hzero a hgval
        have hvG : v ∈ G := by
          apply Finset.mem_filter.mpr
          refine ⟨hvV, ?_⟩
          rw [hvS, hScard]
        refine ⟨v, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          exact ⟨hvG, hvS⟩
        · funext a
          have ha : (a : α) ∈ S := a.2
          change v (a : α) = g a
          dsimp only [v]
          rw [dif_pos ha]

    rw [hbij]
    rw [Fintype.card_piFinset]
    exact Finset.prod_coe_sort S (fun a : α => (A a).card)
  rw [hcardG]
  apply Finset.sum_congr rfl
  intro S hS
  exact hfiber S hS

/-- Front value assignments on the subtype `F`, taking values in `{0} ∪ local values`. -/
noncomputable def frontValues (F : Finset ℕ) (B : ℕ) (c : ℤ × ℤ) :
    Finset (F → ℤ × ℤ) :=
  Fintype.piFinset fun p : F => insert zeroPair (dirValsAt (p : ℕ) B c.1 c.2)

/-- Front value assignments supported on exactly `f` primes. -/
noncomputable def goodFronts (F : Finset ℕ) (B f : ℕ) (c : ℤ × ℤ) :
    Finset (F → ℤ × ℤ) :=
  (frontValues F B c).filter fun v =>
    (Finset.univ.filter fun p : F => v p ≠ zeroPair).card = f

lemma sum_powersetCard_subtype_val {F : Finset ℕ} (g : ℕ → ℕ) (f : ℕ) :
    (∑ S ∈ (Finset.univ : Finset F).powersetCard f, ∏ a ∈ S, g (a : ℕ)) =
      ∑ T ∈ F.powersetCard f, ∏ p ∈ T, g p := by
  classical
  refine Finset.sum_bij
    (fun (S : Finset F) (_hS : S ∈ (Finset.univ : Finset F).powersetCard f) =>
      S.image Subtype.val)
    ?_ ?_ ?_ ?_
  · intro S hS
    have hS' := Finset.mem_powersetCard.mp hS
    have hScard : S.card = f := hS'.2
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      exact a.2
    · rw [Finset.card_image_of_injective]
      exact hScard
      intro a b hab
      exact Subtype.ext hab
  · intro S hS T hT hST
    ext a
    have hmem : (a : ℕ) ∈ S.image Subtype.val ↔ a ∈ S := by
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨b, hb, hba⟩
        have hba' : b = a := Subtype.ext hba
        rw [← hba']
        exact hb
      · intro ha
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    have hmem' : (a : ℕ) ∈ T.image Subtype.val ↔ a ∈ T := by
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨b, hb, hba⟩
        have hba' : b = a := Subtype.ext hba
        rw [← hba']
        exact hb
      · intro ha
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    rw [← hmem, ← hmem', hST]
  · intro T hT
    have hT' := Finset.mem_powersetCard.mp hT
    have hTsub : T ⊆ F := hT'.1
    have hTcard : T.card = f := hT'.2
    let S : Finset F := Finset.univ.filter fun a : F => (a : ℕ) ∈ T
    have hSval : S.image Subtype.val = T := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        have ha' := Finset.mem_filter.mp ha
        exact ha'.2
      · intro hp
        have hpF : p ∈ F := hTsub hp
        refine Finset.mem_image.mpr ⟨⟨p, hpF⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    have hScard : S.card = f := by
      have hc := Finset.card_image_of_injective S (fun a b hab => Subtype.ext hab)
      rw [hSval, hTcard] at hc
      exact hc.symm
    refine ⟨S, ?_, hSval⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
  · intro S hS
    rw [Finset.prod_image]
    intro a ha b hb hab
    exact Subtype.ext hab

lemma card_goodFronts_nat {F : Finset ℕ} {B f : ℕ} (c : ℤ × ℤ)
    (hFp : ∀ p ∈ F, p.Prime) :
    (goodFronts F B f c).card =
      ∑ S ∈ F.powersetCard f, ∏ p ∈ S, dirCountAt B c.1 c.2 p := by
  classical
  have hzero : ∀ a : F, zeroPair ∉ dirValsAt (a : ℕ) B c.1 c.2 :=
    fun a => zero_notMem_dirValsAt _ _ _ _
  have h1 := card_support_piFinset (α := F)
    (A := fun a : F => dirValsAt (a : ℕ) B c.1 c.2) hzero f
  have hleft : (goodFronts F B f c).card =
      ((Fintype.piFinset fun a : F => insert zeroPair (dirValsAt (a : ℕ) B c.1 c.2)).filter
        (fun v => (Finset.univ.filter fun a : F => v a ≠ zeroPair).card = f)).card := rfl
  rw [hleft, h1]
  have h2 : (∑ S ∈ (Finset.univ : Finset F).powersetCard f,
      ∏ a ∈ S, (dirValsAt (a : ℕ) B c.1 c.2).card) =
      ∑ S ∈ (Finset.univ : Finset F).powersetCard f,
        ∏ a ∈ S, dirCountAt B c.1 c.2 (a : ℕ) := by
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.prod_congr rfl
    intro a ha
    exact card_dirValsAt (hFp (a : ℕ) a.2)
  rw [h2]
  exact sum_powersetCard_subtype_val (fun p => dirCountAt B c.1 c.2 p) f

lemma card_goodFronts_eq_esym {F : Finset ℕ} {B f : ℕ} (c : ℤ × ℤ)
    (hFp : ∀ p ∈ F, p.Prime) :
    ((goodFronts F B f c).card : ℝ) =
      esym F (fun p => (dirCountAt B c.1 c.2 p : ℝ)) f := by
  rw [card_goodFronts_nat c hFp]
  unfold esym
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Nat.cast_prod]

end

end P312III
