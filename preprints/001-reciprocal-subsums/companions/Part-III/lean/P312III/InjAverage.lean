import P312III.TupleFourier
import Mathlib.Data.Fintype.CardEmbedding

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- Ordered samples of `m` elements of `E` with all entries distinct. -/
def injSamples (E : Finset ℕ) (m : ℕ) : Finset (Fin m → ℕ) :=
  (samples E m).filter fun f => Function.Injective f

lemma mem_samples_iff {E : Finset ℕ} {m : ℕ} {f : Fin m → ℕ} :
    f ∈ samples E m ↔ ∀ i, f i ∈ E := by
  unfold samples
  simp [Fintype.mem_piFinset]

lemma mem_injSamples_iff {E : Finset ℕ} {m : ℕ} {f : Fin m → ℕ} :
    f ∈ injSamples E m ↔ (∀ i, f i ∈ E) ∧ Function.Injective f := by
  rw [injSamples, mem_filter, mem_samples_iff]

lemma injSamples_subset_samples (E : Finset ℕ) (m : ℕ) :
    injSamples E m ⊆ samples E m := by
  intro f hf
  exact mem_samples_iff.mpr (mem_injSamples_iff.mp hf).1

/-- The number of injective ordered `m`-tuples from `E` is the falling factorial. -/
lemma injSamples_card (E : Finset ℕ) (m : ℕ) :
    (injSamples E m).card = E.card.descFactorial m := by
  classical
  letI : Fintype {p : ℕ // p ∈ E} := Fintype.ofFinset E (fun x => Iff.rfl)
  have hcardE : Fintype.card {p : ℕ // p ∈ E} = E.card := by
    simpa using (Fintype.card_ofFinset E (fun x => Iff.rfl))
  let F : Fintype {f : Fin m → ℕ // f ∈ injSamples E m} :=
    Fintype.ofFinset (injSamples E m) (fun x => Iff.rfl)
  have hcardA : @Fintype.card {f : Fin m → ℕ // f ∈ injSamples E m} F =
      (injSamples E m).card := by
    simpa [F] using (Fintype.card_ofFinset (injSamples E m) (fun x => Iff.rfl))
  let e : {f : Fin m → ℕ // f ∈ injSamples E m} ≃ (Fin m ↪ {p : ℕ // p ∈ E}) :=
  { toFun := fun f =>
      ⟨fun i => ⟨f.1 i, (mem_injSamples_iff.mp f.2).1 i⟩,
       fun i j hij => (mem_injSamples_iff.mp f.2).2 (congrArg Subtype.val hij)⟩
    invFun := fun emb =>
      ⟨fun i => (emb i : ℕ),
       mem_injSamples_iff.mpr ⟨fun i => (emb i).2,
         fun i j hij => emb.injective (Subtype.ext hij)⟩⟩
    left_inv := by
      intro f
      apply Subtype.ext
      funext i
      rfl
    right_inv := by
      intro emb
      ext i
      rfl }
  calc
    (injSamples E m).card = Fintype.card {f : Fin m → ℕ // f ∈ injSamples E m} := hcardA.symm
    _ = Fintype.card (Fin m ↪ {p : ℕ // p ∈ E}) := Fintype.card_congr e
    _ = (Fintype.card {p : ℕ // p ∈ E}).descFactorial (Fintype.card (Fin m)) := by
          exact Fintype.card_embedding_eq
    _ = E.card.descFactorial m := by rw [hcardE]; simp

lemma injSamples_card_ge (E : Finset ℕ) (m : ℕ) (h : 2 * m ≤ E.card) :
    ((E.card : ℝ) / 2) ^ m ≤ ((injSamples E m).card : ℝ) := by
  rw [injSamples_card]
  have hpow : (E.card + 1 - m) ^ m ≤ E.card.descFactorial m :=
    Nat.pow_sub_le_descFactorial E.card m
  have hleNat : E.card ≤ 2 * (E.card + 1 - m) := by omega
  have hleR : (E.card : ℝ) / 2 ≤ ((E.card + 1 - m : ℕ) : ℝ) := by
    have hcast : (E.card : ℝ) ≤ 2 * ((E.card + 1 - m : ℕ) : ℝ) := by
      exact_mod_cast hleNat
    linarith
  calc
    ((E.card : ℝ) / 2) ^ m ≤ (((E.card + 1 - m : ℕ) : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) hleR m
    _ ≤ (E.card.descFactorial m : ℝ) := by exact_mod_cast hpow

lemma sum_prod_samples (E : Finset ℕ) (m : ℕ) (w : ℕ → ℝ) :
    (∑ f ∈ samples E m, ∏ i : Fin m, w (f i)) = (∑ p ∈ E, w p) ^ m := by
  classical
  unfold samples
  calc
    (∑ f ∈ Fintype.piFinset (fun _ : Fin m => E), ∏ i : Fin m, w (f i))
        = ∑ f ∈ Fintype.piFinset (fun _ : Fin m => E),
            ∏ i : Fin m, (fun _ p => w p) i (f i) := rfl
    _ = ∏ _i : Fin m, ∑ p ∈ E, w p := by
          exact (Finset.prod_univ_sum (t := fun _ : Fin m => E)
            (f := fun _ p => w p)).symm
    _ = (∑ p ∈ E, w p) ^ m := by simp

lemma inj_sum_prod_le (E : Finset ℕ) (m : ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ E, 0 ≤ w p) :
    (∑ f ∈ injSamples E m, ∏ i : Fin m, w (f i)) ≤ (∑ p ∈ E, w p) ^ m := by
  rw [← sum_prod_samples E m w]
  refine Finset.sum_le_sum_of_subset_of_nonneg (injSamples_subset_samples E m) ?_
  intro f hf _
  have hmem := mem_samples_iff.mp hf
  exact Finset.prod_nonneg (fun i _ => hw (f i) (hmem i))

/-- Average product of nonnegative weights over injective samples is bounded by
the `m`-th power of `2 * (average weight)`, when `2m ≤ |E|`. -/
lemma inj_avg_prod_le (E : Finset ℕ) (m : ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ E, 0 ≤ w p) (hN : 0 < E.card) (h2m : 2 * m ≤ E.card) :
    (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m, ∏ i : Fin m, w (f i)) ≤
      (2 * (∑ p ∈ E, w p) / (E.card : ℝ)) ^ m := by
  have hNpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hN
  have hcard_ge : ((E.card : ℝ) / 2) ^ m ≤ ((injSamples E m).card : ℝ) :=
    injSamples_card_ge E m h2m
  have hhalf_pos : (0 : ℝ) < (E.card : ℝ) / 2 := by positivity
  have hcardpos : 0 < ((injSamples E m).card : ℝ) := lt_of_lt_of_le (by positivity) hcard_ge
  have hsum := inj_sum_prod_le E m w hw
  have hB : 0 ≤ ∑ p ∈ E, w p := Finset.sum_nonneg hw
  calc
    (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m, ∏ i : Fin m, w (f i))
        ≤ (1 / ((injSamples E m).card : ℝ)) * (∑ p ∈ E, w p) ^ m :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (∑ p ∈ E, w p) ^ m / ((injSamples E m).card : ℝ) := by ring
    _ ≤ (∑ p ∈ E, w p) ^ m / ((E.card : ℝ) / 2) ^ m := by
          refine div_le_div_of_nonneg_left (pow_nonneg hB m) (by positivity) hcard_ge
    _ = (2 * (∑ p ∈ E, w p) / (E.card : ℝ)) ^ m := by
          rw [div_pow, div_pow, mul_pow]
          rw [div_div_eq_mul_div]
          ring

end

end P312III
