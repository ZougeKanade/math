import P312III.Thm4Triples
import Mathlib.Algebra.Order.Chebyshev

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open Finset Filter

noncomputable section

lemma choose_mul_choose_eq {N l j : ℕ} (hjl : j ≤ l) (hlN : l + j ≤ N) :
    Nat.choose N (l - j) * Nat.choose (N - l + j) j =
      Nat.choose N l * Nat.choose l j := by
  have ha := Nat.choose_mul (n := N) (k := l) (s := j) hjl
  have hb := Nat.choose_mul (n := N) (k := N - (l - j)) (s := j)
    (by omega : j ≤ N - (l - j))
  have hkN : N - (l - j) = N - l + j := by omega
  have hsub : N - l + j - j = N - l := by omega
  have hsymN : Nat.choose N (N - l + j) = Nat.choose N (l - j) := by
    have h := Nat.choose_symm (show l - j ≤ N by omega)
    have hsubN : N - (l - j) = N - l + j := by omega
    rwa [hsubN] at h
  have hsymQ : Nat.choose (N - j) (N - l) = Nat.choose (N - j) (l - j) := by
    have hh := Nat.choose_symm (show N - l ≤ N - j by omega)
    have hsub2 : N - j - (N - l) = l - j := by omega
    rw [hsub2] at hh
    exact hh.symm
  rw [hkN, hsub, hsymN, hsymQ] at hb
  rw [ha]
  exact hb

/-- Two-extension counting inequality: the probability that a uniform `l`-subset is
the exact support of a short difference is controlled by the good-union bound at
sizes `l, ..., l+j` and by the reciprocal binomial coefficient. -/
lemma twoExt_core {x : ℝ} {F : Finset ℕ} {B l j : ℕ}
    (hBnn : (0 : ℤ) ≤ (B : ℤ))
    (hj1 : 1 ≤ j) (hjl : j ≤ l)
    (hlN : l + j ≤ F.card)
    (hsmall : ((j + 1 : ℝ) * (2 : ℝ) ^ (4 * l)) ≤
      Real.exp ((marginEta / 2) * x))
    (hgood : ∀ u ∈ Finset.Icc l (l + j),
      ((goodUnions x F B u).card : ℝ) ≤
        (Nat.choose F.card u : ℝ) * Real.exp (- marginEta * x)) :
    ((exactShortSets x F B l).card : ℝ) ^ 2 /
        (Nat.choose F.card l : ℝ) ^ 2 ≤
      Real.exp (- (marginEta / 2) * x) +
        1 / (Nat.choose (F.card - l + j) j : ℝ) := by
  classical
  set N : ℕ := F.card
  set D : Finset (Finset ℕ) := exactShortSets x F B l
  set Bs : Finset (Finset ℕ) := F.powersetCard (l - j)
  set DefExt : Finset ℕ → Finset (Finset ℕ) := fun b =>
    ((F \ b).powersetCard j).filter (fun E => b ∪ E ∈ D)
  set p : Finset ℕ → ℕ := fun b => (DefExt b).card
  set J : ℕ := Nat.choose (N - l + j) j
  have hJpos_nat : 0 < J := by
    dsimp [J]
    apply Nat.choose_pos
    omega
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos_nat
  have hBs_card : Bs.card = Nat.choose N (l - j) := by
    dsimp [Bs, N]; rw [Finset.card_powersetCard]
  have hchooseNl_pos : (0 : ℝ) < (Nat.choose N l : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Nat.choose_pos
    omega
  have hchooseNl_ne : (Nat.choose N l : ℝ) ≠ 0 := ne_of_gt hchooseNl_pos
  have hchoose_lj_pos_nat : 0 < Nat.choose l j := Nat.choose_pos hjl
  have hchoose_lj_pos : (0 : ℝ) < (Nat.choose l j : ℝ) := by exact_mod_cast hchoose_lj_pos_nat
  have hchoose_lj_ne : (Nat.choose l j : ℝ) ≠ 0 := ne_of_gt hchoose_lj_pos
  -- identity for p b
  have hp_eq : ∀ b ∈ Bs, p b = (D.filter (fun V => b ⊆ V)).card := by
    intro b hb
    have hbpow := Finset.mem_powersetCard.mp hb
    have hbF : b ⊆ F := hbpow.1
    have hbcard : b.card = l - j := hbpow.2
    dsimp [p, DefExt]
    apply Finset.card_bij (fun E _ => b ∪ E)
    · intro E hE
      rw [Finset.mem_filter] at hE
      rw [Finset.mem_filter]
      exact ⟨hE.2, Finset.subset_union_left⟩
    · intro E1 hE1 E2 hE2 heq
      have hE1f := Finset.mem_filter.mp hE1
      have hE1pow := Finset.mem_powersetCard.mp hE1f.1
      have hE2f := Finset.mem_filter.mp hE2
      have hE2pow := Finset.mem_powersetCard.mp hE2f.1
      ext p
      constructor
      · intro hp1
        have hpb : p ∉ b := fun h => (Finset.mem_sdiff.mp (hE1pow.1 hp1)).2 h
        have hmem : p ∈ b ∪ E2 := by
          rw [← heq]
          exact Finset.mem_union_right b hp1
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd h hpb
        · exact h
      · intro hp2
        have hpb : p ∉ b := fun h => (Finset.mem_sdiff.mp (hE2pow.1 hp2)).2 h
        have hmem : p ∈ b ∪ E1 := by
          rw [heq]
          exact Finset.mem_union_right b hp2
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd h hpb
        · exact h
    · intro V hV
      rw [Finset.mem_filter] at hV
      have hVmem := Finset.mem_filter.mp hV.1
      have hVpow := Finset.mem_powersetCard.mp hVmem.1
      have hVcard : V.card = l := hVpow.2
      refine ⟨V \ b, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro p hp
            rcases Finset.mem_sdiff.mp hp with ⟨hpV, hpb⟩
            exact Finset.mem_sdiff.mpr ⟨hVpow.1 hpV, hpb⟩
          · rw [Finset.card_sdiff]
            have hinter : V ∩ b = b := by
              ext p
              simp only [Finset.mem_inter]
              constructor
              · rintro ⟨_, hb⟩; exact hb
              · intro hb; exact ⟨hV.2 hb, hb⟩
            rw [Finset.inter_comm b V, hinter, hVcard, hbcard]
            omega
        · have hunion : b ∪ (V \ b) = V := by
            ext p
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (h | ⟨h, _⟩)
              · exact hV.2 h
              · exact h
            · intro hp
              by_cases hpb : p ∈ b
              · exact Or.inl hpb
              · exact Or.inr ⟨hp, hpb⟩
          rw [hunion]
          exact hV.1
      · ext p
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact hV.2 h
          · exact h
        · intro hp
          by_cases hpb : p ∈ b
          · exact Or.inl hpb
          · exact Or.inr ⟨hp, hpb⟩
  -- sum of p b
  have hsum_p_nat : ∑ b ∈ Bs, p b = D.card * Nat.choose l j := by
    have hstep1 : ∀ b ∈ Bs, p b = ∑ V ∈ D, (if b ⊆ V then 1 else 0) := by
      intro b hb
      rw [hp_eq b hb]
      exact Finset.card_filter (p := fun V => b ⊆ V) (s := D)
    calc ∑ b ∈ Bs, p b
        = ∑ b ∈ Bs, ∑ V ∈ D, (if b ⊆ V then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl hstep1
      _ = ∑ V ∈ D, ∑ b ∈ Bs, (if b ⊆ V then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ V ∈ D, Nat.choose l j := by
          apply Finset.sum_congr rfl
          intro V hV
          have hVmem := Finset.mem_filter.mp hV
          have hVpow := Finset.mem_powersetCard.mp hVmem.1
          have hVcard : V.card = l := hVpow.2
          have hcf : (∑ b ∈ Bs, (if b ⊆ V then (1 : ℕ) else 0)) =
              (Bs.filter (fun b => b ⊆ V)).card := by
            rw [Finset.card_filter]
          rw [hcf]
          have hfeq : Bs.filter (fun b => b ⊆ V) = V.powersetCard (l - j) := by
            ext b
            constructor
            · intro hb
              rw [Finset.mem_filter] at hb
              have h1 := Finset.mem_powersetCard.mp hb.1
              exact Finset.mem_powersetCard.mpr ⟨hb.2, h1.2⟩
            · intro hb
              rw [Finset.mem_powersetCard] at hb
              rw [Finset.mem_filter]
              refine ⟨?_, hb.1⟩
              exact Finset.mem_powersetCard.mpr ⟨hb.1.trans hVpow.1, hb.2⟩
          rw [hfeq, Finset.card_powersetCard, hVcard, Nat.choose_symm hjl]
      _ = D.card * Nat.choose l j := by
          rw [Finset.sum_const, smul_eq_mul]
  have hsum_pR : (∑ b ∈ Bs, (p b : ℝ)) = (D.card : ℝ) * (Nat.choose l j : ℝ) := by
    exact_mod_cast hsum_p_nat
  have hpair_total : (Bs.card : ℝ) * (J : ℝ) =
      (Nat.choose N l : ℝ) * (Nat.choose l j : ℝ) := by
    have hnat : Bs.card * J = Nat.choose N l * Nat.choose l j := by
      rw [hBs_card]
      dsimp [J]
      exact choose_mul_choose_eq hjl hlN
    exact_mod_cast hnat
  have hpi_eq : (D.card : ℝ) / (Nat.choose N l : ℝ) =
      (∑ b ∈ Bs, (p b : ℝ)) / ((Bs.card : ℝ) * (J : ℝ)) := by
    rw [hsum_pR, hpair_total]
    field_simp [hchooseNl_ne, hchoose_lj_ne]
  -- diagonal / distinct split of the second moment
  let DistPairs : Finset ℕ → Finset (Finset ℕ × Finset ℕ) := fun b =>
    ((DefExt b).product (DefExt b)).filter (fun uv => uv.1 ≠ uv.2)
  have hp_sq_split : ∀ b ∈ Bs,
      (p b : ℝ) ^ 2 = (p b : ℝ) + ((DistPairs b).card : ℝ) := by
    intro b hb
    have hprod : ((DefExt b).product (DefExt b)).card = p b * p b := by
      have hcp : ((DefExt b).product (DefExt b)).card =
          (DefExt b).card * (DefExt b).card :=
        Finset.card_product (s := DefExt b) (t := DefExt b)
      rw [hcp]
    have hdiag : (((DefExt b).product (DefExt b)).filter
        (fun uv => uv.1 = uv.2)).card = p b := by
      dsimp [p]
      apply Finset.card_bij (fun uv _ => uv.1)
      · intro uv huv
        rw [Finset.mem_filter] at huv
        exact (Finset.mem_product.mp huv.1).1
      · intro uv1 huv1 uv2 huv2 h1
        rw [Finset.mem_filter] at huv1 huv2
        exact Prod.ext h1 (huv1.2.symm.trans (h1.trans huv2.2))
      · intro E hE
        exact ⟨(E, E), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hE, hE⟩, rfl⟩, rfl⟩
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (DefExt b).product (DefExt b)) (p := fun uv : Finset ℕ × Finset ℕ => uv.1 = uv.2)
    have hdist_eq : (((DefExt b).product (DefExt b)).filter
        (fun uv : Finset ℕ × Finset ℕ => ¬ uv.1 = uv.2)).card = (DistPairs b).card := by
      dsimp [DistPairs]
    have hnat_split : p b * p b = p b + (DistPairs b).card := by
      rw [hdist_eq] at hpart
      omega
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat_split
    push_cast at hcast
    linarith [hcast]
  have hsum_splitR : (∑ b ∈ Bs, (p b : ℝ) ^ 2) =
      (∑ b ∈ Bs, (p b : ℝ)) + ∑ b ∈ Bs, ((DistPairs b).card : ℝ) := by
    calc (∑ b ∈ Bs, (p b : ℝ) ^ 2)
        = ∑ b ∈ Bs, ((p b : ℝ) + ((DistPairs b).card : ℝ)) := by
          apply Finset.sum_congr rfl
          intro b hb
          exact hp_sq_split b hb
      _ = (∑ b ∈ Bs, (p b : ℝ)) + ∑ b ∈ Bs, ((DistPairs b).card : ℝ) := by
          rw [Finset.sum_add_distrib]
  -- distinct triples and their union sets
  let DistinctTriples : Finset (Finset ℕ × (Finset ℕ × Finset ℕ)) :=
    Bs.biUnion (fun b => (DistPairs b).image (fun uv => (b, uv)))
  have hDistinct_card : (DistinctTriples.card : ℝ) =
      ∑ b ∈ Bs, ((DistPairs b).card : ℝ) := by
    have hbi : DistinctTriples.card =
        ∑ b ∈ Bs, ((DistPairs b).image (fun uv => (b, uv))).card := by
      dsimp [DistinctTriples]
      rw [Finset.card_biUnion]
      intro b1 hb1 b2 hb2 hne
      apply Finset.disjoint_left.mpr
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨uv1, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨uv2, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
    have himg : ∀ b, ((DistPairs b).image (fun uv => (b, uv))).card = (DistPairs b).card := by
      intro b
      apply Finset.card_image_of_injective
      intro uv1 uv2 h
      exact congrArg Prod.snd h
    have hcard : DistinctTriples.card = ∑ b ∈ Bs, (DistPairs b).card := by
      rw [hbi]
      apply Finset.sum_congr rfl
      intro b hb
      exact himg b
    exact_mod_cast hcard
  let Ufun : Finset ℕ × (Finset ℕ × Finset ℕ) → Finset ℕ :=
    fun t => t.1 ∪ t.2.1 ∪ t.2.2
  let G : ℕ → Finset (Finset ℕ) := fun u => goodUnions x F B u
  let BigG : Finset (Finset ℕ) := (Finset.Icc l (l + j)).biUnion G
  have hDistinct_good : ∀ t ∈ DistinctTriples, Ufun t ∈ BigG := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨b, hb, htb⟩
    rcases Finset.mem_image.mp htb with ⟨uv, huv, rfl⟩
    rcases uv with ⟨E1, E2⟩
    rw [Finset.mem_filter] at huv
    rcases huv with ⟨huvprod, hneE⟩
    rcases Finset.mem_product.mp huvprod with ⟨hE1, hE2⟩
    have hE1m := Finset.mem_filter.mp hE1
    have hE2m := Finset.mem_filter.mp hE2
    have hE1pow := Finset.mem_powersetCard.mp hE1m.1
    have hE2pow := Finset.mem_powersetCard.mp hE2m.1
    have hV1D : b ∪ E1 ∈ exactShortSets x F B l := by simpa [D] using hE1m.2
    have hV2D : b ∪ E2 ∈ exactShortSets x F B l := by simpa [D] using hE2m.2
    have hV1c : (b ∪ E1).card = l := (mem_exactShortSets.mp hV1D).2.1
    have hVne : b ∪ E1 ≠ b ∪ E2 := by
      intro hEq
      apply hneE
      ext p
      constructor
      · intro hp1
        have hpb : p ∉ b := by
          have := hE1pow.1 hp1
          exact (Finset.mem_sdiff.mp this).2
        have hmem : p ∈ b ∪ E2 := by
          rw [← hEq]
          exact Finset.mem_union_right b hp1
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd h hpb
        · exact h
      · intro hp2
        have hpb : p ∉ b := by
          have := hE2pow.1 hp2
          exact (Finset.mem_sdiff.mp this).2
        have hmem : p ∈ b ∪ E1 := by
          rw [hEq]
          exact Finset.mem_union_right b hp2
        rcases Finset.mem_union.mp hmem with h | h
        · exact absurd h hpb
        · exact h
    have hgoodU := goodUnion_union_of_exactShort hBnn hV1D hV2D hVne
    have hUeq : Ufun (b, (E1, E2)) = (b ∪ E1) ∪ (b ∪ E2) := by
      ext p
      simp only [Ufun, Finset.mem_union]
      tauto
    have hcard_ge : l ≤ (Ufun (b, (E1, E2))).card := by
      rw [hUeq]
      rw [← hV1c]
      exact Finset.card_le_card Finset.subset_union_left
    have hcard_le : (Ufun (b, (E1, E2))).card ≤ l + j := by
      rw [hUeq]
      have hU_eq : (b ∪ E1) ∪ (b ∪ E2) = b ∪ (E1 ∪ E2) := by
        ext p
        simp only [Finset.mem_union]
        tauto
      rw [hU_eq]
      have hbcard : b.card = l - j := Finset.mem_powersetCard.mp hb |>.2
      calc (b ∪ (E1 ∪ E2)).card
          ≤ b.card + (E1 ∪ E2).card := Finset.card_union_le _ _
        _ ≤ b.card + (E1.card + E2.card) := by
            have hcu := Finset.card_union_le E1 E2
            omega
        _ = l + j := by
            have hE1card : E1.card = j := by simpa using hE1pow.2
            have hE2card : E2.card = j := by simpa using hE2pow.2
            rw [hbcard, hE1card, hE2card]
            omega
    have hmemBig : Ufun (b, (E1, E2)) ∈ BigG := by
      apply Finset.mem_biUnion.mpr
      refine ⟨(Ufun (b, (E1, E2))).card, Finset.mem_Icc.mpr ⟨hcard_ge, hcard_le⟩, ?_⟩
      have hgoodU' : Ufun (b, (E1, E2)) ∈ goodUnions x F B (Ufun (b, (E1, E2))).card := by
        rw [hUeq]
        exact hgoodU
      exact hgoodU'
    exact hmemBig
  -- fiber bound
  have hfiber_le : ∀ U ∈ BigG,
      (DistinctTriples.filter (fun t => Ufun t = U)).card ≤
        Nat.choose U.card l * (Nat.choose U.card j) ^ 2 := by
    intro U hU
    let Fib : Finset (Finset ℕ × (Finset ℕ × Finset ℕ)) :=
      DistinctTriples.filter (fun t => Ufun t = U)
    let target : Finset (Finset ℕ × (Finset ℕ × Finset ℕ)) :=
      (U.powersetCard l).product ((U.powersetCard j).product (U.powersetCard j))
    have hrecover : ∀ t ∈ Fib, t.1 = (t.1 ∪ t.2.1) \ t.2.1 := by
      intro t ht
      dsimp [Fib] at ht
      rw [Finset.mem_filter] at ht
      rcases Finset.mem_biUnion.mp ht.1 with ⟨b, hb, htb⟩
      rcases Finset.mem_image.mp htb with ⟨uv, huv, rfl⟩
      rcases uv with ⟨E1, E2⟩
      rw [Finset.mem_filter] at huv
      have hE1 : E1 ∈ DefExt b := (Finset.mem_product.mp huv.1).1
      have hE1m := Finset.mem_filter.mp hE1
      have hE1pow := Finset.mem_powersetCard.mp hE1m.1
      ext p
      constructor
      · intro hp
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_union_left _ hp, ?_⟩
        intro hpE
        exact (Finset.mem_sdiff.mp (hE1pow.1 hpE)).2 hp
      · intro hp
        rcases Finset.mem_sdiff.mp hp with ⟨hV, hnotE⟩
        rcases Finset.mem_union.mp hV with h | h
        · exact h
        · exact absurd h hnotE
    have hmap : ∀ t ∈ Fib,
        (t.1 ∪ t.2.1, (t.2.1, t.2.2)) ∈ target := by
      intro t ht
      dsimp [Fib] at ht
      rw [Finset.mem_filter] at ht
      rcases ht with ⟨htD, htU⟩
      rcases Finset.mem_biUnion.mp htD with ⟨b, hb, htb⟩
      rcases Finset.mem_image.mp htb with ⟨uv, huv, rfl⟩
      rcases uv with ⟨E1, E2⟩
      rw [Finset.mem_filter] at huv
      rcases huv with ⟨huvprod, hneE⟩
      rcases Finset.mem_product.mp huvprod with ⟨hE1, hE2⟩
      have hE1m := Finset.mem_filter.mp hE1
      have hE2m := Finset.mem_filter.mp hE2
      have hE1pow := Finset.mem_powersetCard.mp hE1m.1
      have hE2pow := Finset.mem_powersetCard.mp hE2m.1
      have hV1D : b ∪ E1 ∈ exactShortSets x F B l := by simpa [D] using hE1m.2
      have hV1card : (b ∪ E1).card = l := (mem_exactShortSets.mp hV1D).2.1
      have hUeq2 : Ufun (b, (E1, E2)) = U := htU
      have hV1subU : b ∪ E1 ⊆ U := by
        intro p hp
        have hmemU : p ∈ Ufun (b, (E1, E2)) := by
          dsimp [Ufun]
          exact Finset.mem_union_left E2 hp
        rwa [hUeq2] at hmemU
      have hE1subU : E1 ⊆ U := fun p hp =>
        hV1subU (Finset.mem_union_right b hp)
      have hE2subU : E2 ⊆ U := by
        intro p hp
        have hmemU : p ∈ Ufun (b, (E1, E2)) := by
          dsimp [Ufun]
          exact Finset.mem_union_right _ hp
        rwa [hUeq2] at hmemU
      dsimp [target]
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨hV1subU, hV1card⟩
      · rw [Finset.mem_product]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          exact ⟨hE1subU, hE1pow.2⟩
        · rw [Finset.mem_powersetCard]
          exact ⟨hE2subU, hE2pow.2⟩
    have hinj : Set.InjOn (fun t : Finset ℕ × (Finset ℕ × Finset ℕ) =>
        (t.1 ∪ t.2.1, (t.2.1, t.2.2))) (Fib : Set _) := by
      intro t1 ht1 t2 ht2 hEq
      have h1 := hrecover t1 ht1
      have h2 := hrecover t2 ht2
      rcases t1 with ⟨b1, E11, E12⟩
      rcases t2 with ⟨b2, E21, E22⟩
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨hV, hE1, hE2⟩
      subst hE1
      subst hE2
      dsimp at h1 h2
      have hb_eq : b1 = b2 := by
        rw [h1, h2, hV]
      subst hb_eq
      rfl
    have hcard_le := Finset.card_le_card_of_injOn
      (fun t : Finset ℕ × (Finset ℕ × Finset ℕ) =>
        (t.1 ∪ t.2.1, (t.2.1, t.2.2)))
      (s := Fib) (t := target) hmap hinj
    have htarget_card : target.card =
        Nat.choose U.card l * (Nat.choose U.card j) ^ 2 := by
      dsimp [target]
      simp only [Finset.card_product, Finset.card_powersetCard]
      ring
    exact le_trans hcard_le htarget_card.le
  -- sum bound via fibers
  have hcard_fiber := Finset.card_eq_sum_card_fiberwise
    (f := Ufun) (s := DistinctTriples) (t := BigG) hDistinct_good
  have hDistinct_weight : (DistinctTriples.card : ℝ) ≤
      ∑ U ∈ BigG, ((Nat.choose U.card l : ℝ) * (Nat.choose U.card j : ℝ) ^ 2) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hcard_fiber
    push_cast at h
    rw [h]
    apply Finset.sum_le_sum
    intro U hU
    have hf := hfiber_le U hU
    have hf' : ((DistinctTriples.filter (fun t => Ufun t = U)).card : ℝ) ≤
        (Nat.choose U.card l : ℝ) * (Nat.choose U.card j : ℝ) ^ 2 := by
      exact_mod_cast hf
    exact hf'
  -- bound the weighted good-union sum
  have hdisjG : Set.PairwiseDisjoint (Finset.Icc l (l + j) : Set ℕ) G := by
    intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro U hUu hUv
    have hUu' := Finset.mem_filter.mp hUu
    have hUv' := Finset.mem_filter.mp hUv
    have hu_card := (Finset.mem_powersetCard.mp hUu'.1).2
    have hv_card := (Finset.mem_powersetCard.mp hUv'.1).2
    exact huv (hu_card.symm.trans hv_card)
  have hsum_BigG : ∀ f : Finset ℕ → ℝ,
      ∑ U ∈ BigG, f U = ∑ u ∈ Finset.Icc l (l + j), ∑ U ∈ G u, f U := by
    intro f
    dsimp [BigG]
    rw [Finset.sum_biUnion hdisjG]
  have hweight_term : ∀ u ∈ Finset.Icc l (l + j),
      (∑ U ∈ G u,
        ((Nat.choose U.card l : ℝ) * (Nat.choose U.card j : ℝ) ^ 2)) ≤
      ((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
        ((2 : ℝ) ^ (4 * l) * Real.exp (- marginEta * x)) := by
    intro u huI
    have hu_card : ∀ U ∈ G u, U.card = u := by
      intro U hU
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
    have hsum_const : (∑ U ∈ G u,
          ((Nat.choose U.card l : ℝ) * (Nat.choose U.card j : ℝ) ^ 2)) =
        ((G u).card : ℝ) * ((Nat.choose u l : ℝ) * (Nat.choose u j : ℝ) ^ 2) := by
      have : ∀ U ∈ G u,
          ((Nat.choose U.card l : ℝ) * (Nat.choose U.card j : ℝ) ^ 2) =
            (Nat.choose u l : ℝ) * (Nat.choose u j : ℝ) ^ 2 := by
        intro U hU; rw [hu_card U hU]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_const]
    have hGle := hgood u huI
    have huI' := Finset.mem_Icc.mp huI
    set s : ℕ := u - l
    have hul : l + s = u := by omega
    have hs_le : s ≤ j := by omega
    have hW := weight_mul_choose_le (N := N) (l := l) (j := j) (s := s) hs_le hjl hlN
    -- crude fiber weight <= 2^(4l) * exact weight
    have hWexact_nonneg : 0 ≤ (Nat.choose u l : ℝ) * (Nat.choose l s : ℝ) *
        (Nat.choose (l - s) (l - j) : ℝ) := by positivity
    have hW2_le : ((Nat.choose u l : ℝ) * (Nat.choose u j : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (4 * l) *
          ((Nat.choose u l : ℝ) * (Nat.choose l s : ℝ) * (Nat.choose (l - s) (l - j) : ℝ)) := by
      have hule : u ≤ 2 * l := by omega
      have hchoose_le : (Nat.choose u j : ℝ) ≤ (2 : ℝ) ^ u := by
        exact_mod_cast Nat.choose_le_two_pow u j
      have h1 : ((Nat.choose u j : ℝ) ^ 2) ≤ ((2 : ℝ) ^ u) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hchoose_le 2
      have h2 : ((2 : ℝ) ^ u) ^ 2 = (2 : ℝ) ^ (u * 2) := by rw [pow_mul]
      have h3 : (2 : ℝ) ^ (u * 2) ≤ (2 : ℝ) ^ (4 * l) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hsquare : ((Nat.choose u j : ℝ) ^ 2) ≤ (2 : ℝ) ^ (4 * l) := by
        rw [h2] at h1
        exact le_trans h1 h3
      have hpos1 : (1 : ℝ) ≤ (Nat.choose l s : ℝ) := by
        have h : 0 < Nat.choose l s := Nat.choose_pos (by omega : s ≤ l)
        exact_mod_cast h
      have hpos2 : (1 : ℝ) ≤ (Nat.choose (l - s) (l - j) : ℝ) := by
        have h : 0 < Nat.choose (l - s) (l - j) := Nat.choose_pos (by omega : l - j ≤ l - s)
        exact_mod_cast h
      have hden_ge : (1 : ℝ) ≤ (Nat.choose l s : ℝ) * (Nat.choose (l - s) (l - j) : ℝ) := by
        nlinarith [hpos1, hpos2]
      have hsq_le : ((Nat.choose u j : ℝ) ^ 2) ≤
          (2 : ℝ) ^ (4 * l) *
            ((Nat.choose l s : ℝ) * (Nat.choose (l - s) (l - j) : ℝ)) := by
        calc ((Nat.choose u j : ℝ) ^ 2) ≤ (2 : ℝ) ^ (4 * l) := hsquare
          _ = (2 : ℝ) ^ (4 * l) * 1 := by ring
          _ ≤ (2 : ℝ) ^ (4 * l) *
                ((Nat.choose l s : ℝ) * (Nat.choose (l - s) (l - j) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hden_ge (by positivity)
      calc ((Nat.choose u l : ℝ) * (Nat.choose u j : ℝ) ^ 2)
          ≤ (Nat.choose u l : ℝ) * ((2 : ℝ) ^ (4 * l) *
                ((Nat.choose l s : ℝ) * (Nat.choose (l - s) (l - j) : ℝ))) :=
              mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ (4 * l) *
              ((Nat.choose u l : ℝ) * (Nat.choose l s : ℝ) *
                (Nat.choose (l - s) (l - j) : ℝ)) := by ring
    -- real form of the exact weight inequality
    have hW' := hW
    rw [hul] at hW'
    have hWreal' : ((Nat.choose u l : ℝ) * (Nat.choose l s : ℝ) *
          (Nat.choose (l - s) (l - j) : ℝ)) * (Nat.choose N u : ℝ) ≤
        (Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2 := by
      dsimp [J]
      exact_mod_cast hW'
    -- sum term estimate
    calc ((G u).card : ℝ) * ((Nat.choose u l : ℝ) * (Nat.choose u j : ℝ) ^ 2)
        ≤ ((G u).card : ℝ) * ((2 : ℝ) ^ (4 * l) *
            ((Nat.choose u l : ℝ) * (Nat.choose l s : ℝ) *
              (Nat.choose (l - s) (l - j) : ℝ))) :=
            mul_le_mul_of_nonneg_left hW2_le (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ (4 * l) * (((G u).card : ℝ) *
            ((Nat.choose u l : ℝ) * (Nat.choose l s : ℝ) *
              (Nat.choose (l - s) (l - j) : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (4 * l) *
            (((Nat.choose N u : ℝ) * Real.exp (- marginEta * x)) *
              ((Nat.choose u l : ℝ) * (Nat.choose l s : ℝ) *
                (Nat.choose (l - s) (l - j) : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hGle hWexact_nonneg
      _ = (2 : ℝ) ^ (4 * l) *
            (((Nat.choose u l : ℝ) * (Nat.choose l s : ℝ) *
                (Nat.choose (l - s) (l - j) : ℝ)) * (Nat.choose N u : ℝ)) *
            Real.exp (- marginEta * x) := by ring
      _ ≤ (2 : ℝ) ^ (4 * l) *
            ((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
            Real.exp (- marginEta * x) := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simpa [mul_comm, mul_left_comm, mul_assoc] using hWreal'
      _ = ((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
            ((2 : ℝ) ^ (4 * l) * Real.exp (- marginEta * x)) := by ring
  -- sum over good union sizes
  have hIcc_card : (Finset.Icc l (l + j)).card = j + 1 := by
    rw [Nat.card_Icc]
    omega
  have hDistinct_le_Omega : (DistinctTriples.card : ℝ) ≤
      ((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
        Real.exp (- (marginEta / 2) * x) := by
    have hw := hDistinct_weight
    rw [hsum_BigG] at hw
    have hsum_le : (∑ u ∈ Finset.Icc l (l + j), ∑ U ∈ G u,
          ((Nat.choose U.card l : ℝ) * (Nat.choose U.card j : ℝ) ^ 2)) ≤
        ∑ u ∈ Finset.Icc l (l + j),
          (((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
            ((2 : ℝ) ^ (4 * l) * Real.exp (- marginEta * x))) :=
      Finset.sum_le_sum hweight_term
    have h1 := le_trans hw hsum_le
    have hsum_const : (∑ u ∈ Finset.Icc l (l + j),
          (((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
            ((2 : ℝ) ^ (4 * l) * Real.exp (- marginEta * x)))) =
        ((j + 1 : ℝ) * ((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
          (2 : ℝ) ^ (4 * l) * Real.exp (- marginEta * x)) := by
      rw [Finset.sum_const, hIcc_card, nsmul_eq_mul]
      push_cast
      ring
    rw [hsum_const] at h1
    have hfac := hsmall
    have hexp_pos : 0 < Real.exp (- marginEta * x) := Real.exp_pos _
    have hOm_nonneg : (0 : ℝ) ≤ (Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hfac
      (mul_nonneg hOm_nonneg (le_of_lt hexp_pos))
    have hexp_mul : Real.exp ((marginEta / 2) * x) * Real.exp (- marginEta * x) =
        Real.exp (- (marginEta / 2) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc DistinctTriples.card
        ≤ (j + 1 : ℝ) * ((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
            (2 : ℝ) ^ (4 * l) * Real.exp (- marginEta * x) := h1
      _ = ((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
            (((j + 1 : ℝ) * (2 : ℝ) ^ (4 * l)) * Real.exp (- marginEta * x)) := by ring
      _ ≤ ((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
            (Real.exp ((marginEta / 2) * x) * Real.exp (- marginEta * x)) := by
          apply mul_le_mul_of_nonneg_left _ hOm_nonneg
          exact mul_le_mul_of_nonneg_right hfac (le_of_lt hexp_pos)
      _ = ((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
            Real.exp (- (marginEta / 2) * x) := by rw [hexp_mul]
  -- Cauchy--Schwarz and conclusion
  have hBsCard_pos : (0 : ℝ) < (Bs.card : ℝ) := by
    rw [hBs_card]
    exact_mod_cast (Nat.choose_pos (by omega : l - j ≤ N))
  have hBsJ2_pos : (0 : ℝ) < (Bs.card : ℝ) * (J : ℝ) ^ 2 := by positivity
  have hCS := sq_sum_le_card_mul_sum_sq
    (s := Bs) (f := fun b => (p b : ℝ))
  have hCS' : (∑ b ∈ Bs, (p b : ℝ)) ^ 2 ≤
      (Bs.card : ℝ) * (∑ b ∈ Bs, (p b : ℝ) ^ 2) := by
    simpa using hCS
  have hpi_le_one : (D.card : ℝ) / (Nat.choose N l : ℝ) ≤ 1 := by
    rw [div_le_one hchooseNl_pos]
    have hsub : D ⊆ F.powersetCard l := by
      intro U hU
      exact (Finset.mem_filter.mp hU).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_powersetCard] at hc
    exact_mod_cast hc
  have hsum_over_Omega : (∑ b ∈ Bs, (p b : ℝ)) /
      ((Bs.card : ℝ) * (J : ℝ) ^ 2) ≤ 1 / (J : ℝ) := by
    have heq : (∑ b ∈ Bs, (p b : ℝ)) / ((Bs.card : ℝ) * (J : ℝ) ^ 2) =
        ((∑ b ∈ Bs, (p b : ℝ)) / ((Bs.card : ℝ) * (J : ℝ))) * (1 / (J : ℝ)) := by
      field_simp [ne_of_gt hBsCard_pos, ne_of_gt hJpos]
    rw [heq, ← hpi_eq]
    calc ((D.card : ℝ) / (Nat.choose N l : ℝ)) * (1 / (J : ℝ))
        ≤ 1 * (1 / (J : ℝ)) := mul_le_mul_of_nonneg_right hpi_le_one (by positivity)
      _ = 1 / (J : ℝ) := by ring
  have hpi_sq_le_A : ((D.card : ℝ) / (Nat.choose N l : ℝ)) ^ 2 ≤
      (∑ b ∈ Bs, (p b : ℝ) ^ 2) / ((Bs.card : ℝ) * (J : ℝ) ^ 2) := by
    have hpi_sq : ((D.card : ℝ) / (Nat.choose N l : ℝ)) ^ 2 =
        ((∑ b ∈ Bs, (p b : ℝ)) / ((Bs.card : ℝ) * (J : ℝ))) ^ 2 := by rw [hpi_eq]
    rw [hpi_sq, div_pow]
    have hden_sq_pos : (0 : ℝ) < ((Bs.card : ℝ) * (J : ℝ)) ^ 2 := by positivity
    have hnum_le := div_le_div_of_nonneg_right hCS' (le_of_lt hden_sq_pos)
    have hRHS : ((Bs.card : ℝ) * (∑ b ∈ Bs, (p b : ℝ) ^ 2)) /
          ((Bs.card : ℝ) * (J : ℝ)) ^ 2 =
        (∑ b ∈ Bs, (p b : ℝ) ^ 2) / ((Bs.card : ℝ) * (J : ℝ) ^ 2) := by
      field_simp [ne_of_gt hBsCard_pos, ne_of_gt hJpos]
    linarith [hnum_le, hRHS]
  have hsum_split_eq : (∑ b ∈ Bs, (p b : ℝ) ^ 2) =
      (∑ b ∈ Bs, (p b : ℝ)) + (DistinctTriples.card : ℝ) := by
    rw [hsum_splitR, hDistinct_card]
  have hA_div_eq : (∑ b ∈ Bs, (p b : ℝ) ^ 2) / ((Bs.card : ℝ) * (J : ℝ) ^ 2) =
      (∑ b ∈ Bs, (p b : ℝ)) / ((Bs.card : ℝ) * (J : ℝ) ^ 2) +
        (DistinctTriples.card : ℝ) / ((Bs.card : ℝ) * (J : ℝ) ^ 2) := by
    rw [hsum_split_eq]
    exact add_div _ _ _
  have hDistinct_div : (DistinctTriples.card : ℝ) / ((Bs.card : ℝ) * (J : ℝ) ^ 2) ≤
      Real.exp (- (marginEta / 2) * x) := by
    rw [div_le_iff₀ hBsJ2_pos]
    have h := hDistinct_le_Omega
    have hBseq : (Nat.choose N (l - j) : ℝ) = (Bs.card : ℝ) := by rw [hBs_card]
    calc (DistinctTriples.card : ℝ)
        ≤ ((Nat.choose N (l - j) : ℝ) * (J : ℝ) ^ 2) *
            Real.exp (- (marginEta / 2) * x) := h
      _ = ((Bs.card : ℝ) * (J : ℝ) ^ 2) *
            Real.exp (- (marginEta / 2) * x) := by rw [hBseq]
      _ = Real.exp (- (marginEta / 2) * x) *
            ((Bs.card : ℝ) * (J : ℝ) ^ 2) := by ring
  have hfinal : ((D.card : ℝ) / (Nat.choose N l : ℝ)) ^ 2 ≤
      Real.exp (- (marginEta / 2) * x) + 1 / (J : ℝ) := by
    calc ((D.card : ℝ) / (Nat.choose N l : ℝ)) ^ 2
        ≤ (∑ b ∈ Bs, (p b : ℝ) ^ 2) / ((Bs.card : ℝ) * (J : ℝ) ^ 2) := hpi_sq_le_A
      _ = (∑ b ∈ Bs, (p b : ℝ)) / ((Bs.card : ℝ) * (J : ℝ) ^ 2) +
            (DistinctTriples.card : ℝ) / ((Bs.card : ℝ) * (J : ℝ) ^ 2) := hA_div_eq
      _ ≤ 1 / (J : ℝ) + Real.exp (- (marginEta / 2) * x) :=
            add_le_add hsum_over_Omega hDistinct_div
      _ = Real.exp (- (marginEta / 2) * x) + 1 / (J : ℝ) := by rw [add_comm]
  rw [← div_pow]
  simpa [N, J, D] using hfinal

end

end P312III
