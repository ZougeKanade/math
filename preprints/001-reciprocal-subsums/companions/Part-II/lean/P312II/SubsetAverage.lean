module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform averages over injective tuples, the combinatorial core of the random-subset bound. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

section SubsetAverage
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Split an embedding of `Fin (j+1)` into its first value and its tail. -/
def embedSuccEquiv (j : ℕ) :
    (Fin (j + 1) ↪ α) ≃ Σ g : Fin j ↪ α, {p : α // p ∉ Set.range (g : Fin j → α)} where
  toFun f := ⟨Fin.Embedding.tail f, ⟨f 0, by
    rintro ⟨i, hi⟩
    change f i.succ = f 0 at hi
    exact (Fin.succ_ne_zero i) (f.injective hi)⟩⟩
  invFun x := Fin.Embedding.cons x.1 x.2.2
  left_inv f := by
    ext i
    change Fin.cons (f 0) (Fin.tail f) i = f i
    exact congrFun (Fin.cons_self_tail (f : Fin (j + 1) → α)) i
  right_inv x := by
    rcases x with ⟨g, ⟨p, hp⟩⟩
    have ht : Fin.Embedding.tail (Fin.Embedding.cons g hp) = g := Fin.Embedding.tail_cons g hp
    apply Sigma.ext ht
    apply heq_of_eq
    apply Subtype.ext
    change Fin.Embedding.cons g hp 0 = p
    simp

def injSum (j : ℕ) (w : α → ℝ) : ℝ :=
  ∑ f : Fin j ↪ α, ∏ i : Fin j, w (f i)

lemma injSum_succ (j : ℕ) (w : α → ℝ) :
    (∑ f : Fin (j + 1) ↪ α, ∏ i : Fin (j + 1), w (f i)) =
      ∑ g : Fin j ↪ α, (∏ i : Fin j, w (g i)) *
        ∑ p : {p : α // p ∉ Set.range (g : Fin j → α)}, w p.1 := by
  let e := embedSuccEquiv (α := α) j
  calc
    (∑ f : Fin (j + 1) ↪ α, ∏ i : Fin (j + 1), w (f i))
        = ∑ x : Σ g : Fin j ↪ α, {p : α // p ∉ Set.range (g : Fin j → α)},
            ∏ i : Fin (j + 1), w (e.symm x i) := by
          exact (Equiv.sum_comp e.symm (fun f : Fin (j + 1) ↪ α => ∏ i : Fin (j + 1), w (f i))).symm
    _ = ∑ g : Fin j ↪ α, ∑ p : {p : α // p ∉ Set.range (g : Fin j → α)},
            ∏ i : Fin (j + 1), w (e.symm ⟨g, p⟩ i) := by
          rw [Fintype.sum_sigma]
    _ = _ := by
          apply Finset.sum_congr rfl
          intro g hg
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          change (∏ i : Fin (j + 1), w ((Fin.Embedding.cons g p.2 : Fin (j + 1) ↪ α) i)) =
            (∏ i : Fin j, w (g i)) * w p.1
          rw [Fin.prod_univ_succ]
          simp only [Fin.Embedding.coe_cons, Fin.cons_zero, Fin.cons_succ]
          rw [mul_comm]
omit [DecidableEq α] in
lemma card_embedding_fin_succ (j : ℕ) :
    Fintype.card (Fin (j + 1) ↪ α) =
      Fintype.card (Fin j ↪ α) * (Fintype.card α - j) := by
  rw [Fintype.card_embedding_eq, Fintype.card_embedding_eq]
  simp only [Fintype.card_fin]
  rw [Nat.descFactorial_succ, mul_comm]



def subsetQ (c0 : ℝ) : ℝ := 1 - (3 / 4) * c0

omit [Fintype α] in
lemma card_embedding_range (g : Fin j ↪ α) :
    (Finset.univ.image (g : Fin j → α)).card = j := by
  rw [Finset.card_image_of_injective _ g.injective]
  simp

lemma card_subtype_not_range (g : Fin j ↪ α) :
    Fintype.card {p : α // p ∉ Set.range (g : Fin j → α)} =
      Fintype.card α - j := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter (fun p : α => p ∉ Set.range (g : Fin j → α))) =
      Finset.univ \ Finset.univ.image (g : Fin j → α) := by
    ext p
    simp [Set.mem_range]
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_embedding_range]

lemma injSum_le_pow
    (w : α → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (G : Finset α)
    (hG : 7 * Fintype.card α ≤ 8 * G.card)
    {c0 : ℝ} (hc0 : 0 ≤ c0) (hc1 : c0 ≤ 1)
    (hgood : ∀ x ∈ G, w x ≤ 1 - c0)
    {m : ℕ} (hm : 8 * m ≤ Fintype.card α) :
    injSum m w ≤ (Fintype.card (Fin m ↪ α) : ℝ) * subsetQ c0 ^ m := by
  classical
  have hq0 : 0 ≤ subsetQ c0 := by
    rw [subsetQ]
    nlinarith
  have key : ∀ j, j ≤ m → injSum j w ≤
      (Fintype.card (Fin j ↪ α) : ℝ) * subsetQ c0 ^ j := by
    intro j
    induction j with
    | zero =>
        intro _
        simp [injSum]
    | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        have hjm : j < m := by omega
        have h8j : 8 * j ≤ Fintype.card α := by omega
        have hjT : j ≤ Fintype.card α := by omega
        change (∑ f : Fin (j + 1) ↪ α, ∏ i : Fin (j + 1), w (f i)) ≤
          (Fintype.card (Fin (j + 1) ↪ α) : ℝ) * subsetQ c0 ^ (j + 1)
        rw [injSum_succ]
        have hterm : ∀ g : Fin j ↪ α,
            (∏ i : Fin j, w (g i)) *
                (∑ p : {p : α // p ∉ Set.range (g : Fin j → α)}, w p.1) ≤
              (∏ i : Fin j, w (g i)) *
                ((Fintype.card α - j : ℕ) * subsetQ c0 : ℝ) := by
          intro g
          have hprod0 : 0 ≤ ∏ i : Fin j, w (g i) :=
            Finset.prod_nonneg (by intro i hi; exact hw0 _)
          apply mul_le_mul_of_nonneg_left _ hprod0
          let U : Finset α := Finset.univ.filter
            (fun p : α => p ∉ Set.range (g : Fin j → α))
          have hUcard : U.card = Fintype.card α - j := by
            dsimp [U]
            rw [← Fintype.card_subtype]
            exact card_subtype_not_range g
          have hUeq : (∑ p : {p : α // p ∉ Set.range (g : Fin j → α)}, w p.1) =
              ∑ p ∈ U, w p := by
            dsimp [U]
            rw [← Finset.sum_subtype_eq_sum_filter]
            simp
          rw [hUeq]
          have hGU : 3 * Fintype.card α ≤ 4 * (U ∩ G).card := by
            have hsub : G ⊆ (U ∩ G) ∪ Finset.univ.image (g : Fin j → α) := by
              intro p hp
              by_cases hpr : p ∈ Set.range (g : Fin j → α)
              · obtain ⟨i, hi⟩ := hpr
                rw [Finset.mem_union]
                exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
              · rw [Finset.mem_union]
                exact Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpr⟩, hp⟩)
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_union_le (U ∩ G)
              (Finset.univ.image (g : Fin j → α))
            have h3 := card_embedding_range g
            omega
          have hpw : ∀ p ∈ U, w p ≤ 1 - (if p ∈ G then c0 else 0) := by
            intro p hp
            split_ifs with hg
            · exact hgood p hg
            · simpa using hw1 p
          have hsum1 := Finset.sum_le_sum hpw
          rw [Finset.sum_sub_distrib] at hsum1
          have hit : (∑ p ∈ U, (if p ∈ G then c0 else 0)) =
              c0 * ((U ∩ G).card : ℝ) := by
            rw [← Finset.sum_filter]
            rw [show U.filter (fun p => p ∈ G) = U ∩ G by ext p; simp]
            simp
            ring
          rw [hit] at hsum1
          have hsumconst : (∑ p ∈ U, (1 : ℝ)) = (U.card : ℝ) := by simp
          rw [hsumconst, hUcard] at hsum1
          have hGUreal : (3 : ℝ) * (Fintype.card α : ℝ) ≤ 4 * ((U ∩ G).card : ℝ) := by
            exact_mod_cast hGU
          have hle1 : ((Fintype.card α - j : ℕ) : ℝ) =
              (Fintype.card α : ℝ) - (j : ℝ) := by
            rw [Nat.cast_sub hjT]
          rw [hle1]
          rw [subsetQ]
          have hcastj : (j : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hjT
          have hTj : (0 : ℝ) ≤ (Fintype.card α : ℝ) - (j : ℝ) := by linarith
          nlinarith
        calc
          (∑ g : Fin j ↪ α, (∏ i : Fin j, w (g i)) *
              ∑ p : {p : α // p ∉ Set.range (g : Fin j → α)}, w p.1)
              ≤ ∑ g : Fin j ↪ α, (∏ i : Fin j, w (g i)) *
                  ((Fintype.card α - j : ℕ) * subsetQ c0 : ℝ) :=
                Finset.sum_le_sum (fun g _ => hterm g)
          _ = ((Fintype.card α - j : ℕ) * subsetQ c0) * injSum j w := by
                rw [← Finset.sum_mul]
                rw [mul_comm]
                rfl
          _ ≤ ((Fintype.card α - j : ℕ) * subsetQ c0) *
                ((Fintype.card (Fin j ↪ α) : ℝ) * subsetQ c0 ^ j) := by
                apply mul_le_mul_of_nonneg_left hprev
                have hcast : (0 : ℝ) ≤ (Fintype.card α - j : ℕ) := by positivity
                positivity
          _ = ((Fintype.card (Fin j ↪ α) : ℝ) *
                (Fintype.card α - j : ℕ)) * subsetQ c0 ^ (j + 1) := by
                rw [pow_succ]
                ring
          _ = (Fintype.card (Fin (j + 1) ↪ α) : ℝ) * subsetQ c0 ^ (j + 1) := by
                rw [card_embedding_fin_succ j]
                norm_num
  exact key m le_rfl


lemma subsetQ_le_exp {c0 : ℝ} : subsetQ c0 ≤ Real.exp (-(3 / 4) * c0) := by
  have h := Real.add_one_le_exp (-(3 / 4) * c0)
  rw [subsetQ]
  linarith

lemma injSum_le_exp
    (w : α → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (G : Finset α)
    (hG : 7 * Fintype.card α ≤ 8 * G.card)
    {c0 : ℝ} (hc0 : 0 ≤ c0) (hc1 : c0 ≤ 1)
    (hgood : ∀ x ∈ G, w x ≤ 1 - c0)
    {m : ℕ} (hm : 8 * m ≤ Fintype.card α) :
    injSum m w ≤ (Fintype.card (Fin m ↪ α) : ℝ) * Real.exp (-(3 / 4) * c0 * m) := by
  have h := injSum_le_pow w hw0 hw1 G hG hc0 hc1 hgood hm
  have hq0 : 0 ≤ subsetQ c0 := by rw [subsetQ]; nlinarith
  have hpow : subsetQ c0 ^ m ≤ (Real.exp (-(3 / 4) * c0)) ^ m :=
    pow_le_pow_left₀ hq0 subsetQ_le_exp m
  have hexp : (Real.exp (-(3 / 4) * c0)) ^ m = Real.exp (-(3 / 4) * c0 * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hpow
  have hcard : (0 : ℝ) ≤ (Fintype.card (Fin m ↪ α) : ℝ) := by positivity
  nlinarith
end SubsetAverage

end
end P312II
