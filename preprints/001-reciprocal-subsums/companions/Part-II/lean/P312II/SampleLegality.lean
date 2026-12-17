module
public import P312II.SampleCountBounds

/-! Legality of sampled submultisets and the vanishing forced by avoidance. -/

@[expose] public section
open scoped BigOperators Classical

namespace P312II
noncomputable section
set_option maxHeartbeats 800000

lemma sampleMultiset_le {P : Finset ℕ} {x : ℝ} {T m J : ℕ}
    {S : Fin m ↪ PCols P} {ω : SampleDom P x T m J} {A : Multiset ℕ}
    (hq0 : ∀ p, 0 ≤ sampleCount P x T m J S ω p)
    (hqle : ∀ p, sampleCount P x T m J S ω p ≤ (A.count p.val : ℤ)) :
    sampleMultiset P x T m J S ω ≤ A := by
  rw [Multiset.le_iff_count]
  intro n
  by_cases hn : n ∈ P
  · let p : PCols P := ⟨n, hn⟩
    rw [count_sampleMultiset_mem P x T m J S ω p]
    have h0 := hq0 p
    have hle := hqle p
    change (sampleCount P x T m J S ω p).toNat ≤ (A.count p.val : ℕ)
    omega
  · rw [count_sampleMultiset_of_not_mem P x T m J S ω hn]
    exact Nat.zero_le _

lemma bumpF_eq_zero_of_le_neg_one {y : ℝ} (hy : y ≤ -1) : bumpF y = 0 := by
  by_contra hne
  have hs : y ∈ Function.support bumpF := hne
  unfold bumpF at hs
  rw [bumpBase.support_normed_eq, Metric.mem_ball, Real.dist_eq] at hs
  rw [abs_lt] at hs
  simp [bumpBase] at hs
  linarith [hs.1]

lemma bumpF_eq_zero_of_nonneg {y : ℝ} (hy : 0 ≤ y) : bumpF y = 0 := by
  by_contra hne
  have hs : y ∈ Function.support bumpF := hne
  unfold bumpF at hs
  rw [bumpBase.support_normed_eq, Metric.mem_ball, Real.dist_eq] at hs
  rw [abs_lt] at hs
  simp [bumpBase] at hs
  linarith [hs.2]

lemma bumpC_eq_zero_of_le_neg_one {y : ℝ} (hy : y ≤ -1) : bumpC y = 0 := by
  simp [bumpC, bumpF_eq_zero_of_le_neg_one hy]

lemma bumpC_eq_zero_of_nonneg {y : ℝ} (hy : 0 ≤ y) : bumpC y = 0 := by
  simp [bumpC, bumpF_eq_zero_of_nonneg hy]

lemma sample_bump_eq_zero {P : Finset ℕ} {x : ℝ} {T m J : ℕ} {A : Multiset ℕ}
    {S : Fin m ↪ PCols P} {ω : SampleDom P x T m J}
    (hA : P312.Bad x A)
    (hq0 : ∀ p, 0 ≤ sampleCount P x T m J S ω p)
    (hqle : ∀ p, sampleCount P x T m J S ω p ≤ (A.count p.val : ℤ)) :
    bumpF (Real.exp x * (sampleX P x T m J S ω - 1)) = 0 := by
  let X := sampleX P x T m J S ω
  change bumpF (Real.exp x * (X - 1)) = 0
  have hle : sampleMultiset P x T m J S ω ≤ A := sampleMultiset_le hq0 hqle
  have hmass : P312.mass (sampleMultiset P x T m J S ω) = X :=
    mass_sampleMultiset P x T m J S ω hq0
  by_cases hXle : X ≤ 1
  · by_cases hlow : 1 - Real.exp (-x) < X
    · exact (hA ⟨sampleMultiset P x T m J S ω, hle, by rw [hmass]; exact hlow,
        by rw [hmass]; exact hXle⟩).elim
    · have hlow2 : X ≤ 1 - Real.exp (-x) := le_of_not_gt hlow
      apply bumpF_eq_zero_of_le_neg_one
      have hExp : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add]
        simp
      nlinarith [Real.exp_pos x]
  · have hXgt : 1 < X := lt_of_not_ge hXle
    apply bumpF_eq_zero_of_nonneg
    nlinarith [Real.exp_pos x]

end
end P312II
