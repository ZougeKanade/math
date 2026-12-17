module
public import P312II.SampleIntegral
public import P312.Basic

/-! The integer multiplicities sampled by the finite random model form a submultiset. -/
@[expose] public section
open scoped BigOperators Classical

namespace P312II
noncomputable section

/-- The submultiset encoded by the sampled integer counts. -/
def sampleMultiset (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (ω : SampleDom P x T m J) : Multiset ℕ :=
  ∑ p : PCols P,
    Multiset.replicate (sampleCount P x T m J S ω p).toNat p.val

lemma count_sum_replicate_finset {β : Type*} [DecidableEq β] (s : Finset β)
    (k : β → ℕ) (g : β → ℕ) (n : ℕ) :
    (∑ b ∈ s, Multiset.replicate (k b) (g b)).count n =
      ∑ b ∈ s, if g b = n then k b else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, Multiset.count_add, ih,
        Multiset.count_replicate]

lemma count_sampleMultiset_mem (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (ω : SampleDom P x T m J) (p : PCols P) :
    (sampleMultiset P x T m J S ω).count p.val =
      (sampleCount P x T m J S ω p).toNat := by
  classical
  rw [sampleMultiset]
  have h := count_sum_replicate_finset (Finset.univ : Finset (PCols P))
    (fun q => (sampleCount P x T m J S ω q).toNat) (fun q => q.val) p.val
  rw [h]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    have hne : b.val ≠ p.val := fun hval => hb (Subtype.ext hval)
    simp [hne]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

lemma count_sampleMultiset_of_not_mem (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (ω : SampleDom P x T m J) {n : ℕ} (hn : n ∉ P) :
    (sampleMultiset P x T m J S ω).count n = 0 := by
  classical
  rw [sampleMultiset]
  have h := count_sum_replicate_finset (Finset.univ : Finset (PCols P))
    (fun q => (sampleCount P x T m J S ω q).toNat) (fun q => q.val) n
  rw [h]
  apply Finset.sum_eq_zero
  intro b _
  have hne : b.val ≠ n := fun e => hn (e ▸ b.2)
  simp [hne]

lemma mass_add_multiset (s t : Multiset ℕ) :
    P312.mass (s + t) = P312.mass s + P312.mass t := by
  simp [P312.mass, Multiset.map_add, Multiset.sum_add]

lemma mass_replicate_div (k a : ℕ) :
    P312.mass (Multiset.replicate k a) = (k : ℝ) / (a : ℝ) := by
  rw [P312.mass, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  by_cases ha : a = 0
  · subst a; simp
  · rw [div_eq_mul_inv]

lemma mass_sum_replicate_finset {β : Type*} (s : Finset β)
    (k : β → ℕ) (g : β → ℕ) :
    P312.mass (∑ b ∈ s, Multiset.replicate (k b) (g b)) =
      ∑ b ∈ s, (k b : ℝ) / (g b : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P312.mass]
  | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, mass_add_multiset, mass_replicate_div, ih]

lemma mass_sampleMultiset (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (ω : SampleDom P x T m J) (hq0 : ∀ p, 0 ≤ sampleCount P x T m J S ω p) :
    P312.mass (sampleMultiset P x T m J S ω) = sampleX P x T m J S ω := by
  rw [sampleMultiset, sampleX]
  have h := mass_sum_replicate_finset (Finset.univ : Finset (PCols P))
    (fun p => (sampleCount P x T m J S ω p).toNat) (fun p => p.val)
  rw [h]
  apply Finset.sum_congr rfl
  intro p _
  have hc : ((sampleCount P x T m J S ω p).toNat : ℝ) =
      (sampleCount P x T m J S ω p : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (hq0 p)
  rw [hc]

end
end P312II
