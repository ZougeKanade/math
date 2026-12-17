module
public import P312II.Reduction
public import P312.Bands

/-! Split the avoiding tail and record elementary weight bounds for the counting argument. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

lemma mass_nonneg (s : Multiset ℕ) : 0 ≤ P312.mass s := by
  rw [P312.mass_eq_count_sum]
  exact Finset.sum_nonneg (fun n _ => by positivity)

lemma mass_le_one_of_bad_of_step_le {x δ : ℝ} {s : Multiset ℕ}
    (hB : P312.Bad x s) (hstep : ∀ n ∈ s, (n : ℝ)⁻¹ ≤ δ)
    (hδ : δ ≤ Real.exp (-x)) : P312.mass s ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [P312.mass]
  | cons a s ih =>
    have hsub : s ≤ a ::ₘ s := by
      rw [Multiset.le_iff_count]
      intro p
      by_cases hp : p = a
      · subst p
        rw [Multiset.count_cons_self]
        exact Nat.le_succ _
      · rw [Multiset.count_cons_of_ne hp]
    have hBs : P312.Bad x s := P312.Bad.sub hB hsub
    have ihs : P312.mass s ≤ 1 := ih hBs (fun n hn => hstep n (by simp [hn]))
    by_cases hgt : 1 - Real.exp (-x) < P312.mass s
    · exact False.elim (hB ⟨s, hsub, hgt, ihs⟩)
    · have hle : P312.mass s ≤ 1 - Real.exp (-x) := le_of_not_gt hgt
      have hma : (a : ℝ)⁻¹ ≤ δ := hstep a (by simp)
      have hm : P312.mass (a ::ₘ s) = P312.mass s + (a : ℝ)⁻¹ := by
        simp [P312.mass, add_comm, add_left_comm, add_assoc]
      rw [hm]
      linarith [Real.exp_pos (-x)]

lemma mass_high_le_one {x : ℝ} {s : Multiset ℕ} (hB : P312.Bad x s) :
    P312.mass (s.filter (fun p => Real.exp x ≤ (p : ℝ))) ≤ 1 := by
  apply mass_le_one_of_bad_of_step_le (x := x) (δ := Real.exp (-x))
    (P312.Bad.sub hB (Multiset.filter_le _ _))
  · intro n hn
    obtain ⟨_, hle⟩ := Multiset.mem_filter.mp hn
    have hinv : (n : ℝ)⁻¹ ≤ (Real.exp x)⁻¹ :=
      inv_anti₀ (Real.exp_pos x) hle
    simpa [one_div, Real.exp_neg] using hinv
  · exact le_rfl

lemma weight_lt_one_of_bad {x : ℝ} {A : Multiset ℕ} (hB : P312.Bad x A)
    {p : ℕ} (hp : p.Prime) : weight A p < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_contra h
  have hle : 1 ≤ weight A p := le_of_not_gt h
  have hcountR : (p : ℝ) ≤ (A.count p : ℝ) := by
    unfold weight at hle
    have h2 := (le_div_iff₀ hp0).mp hle
    simpa using h2
  have hcount : p ≤ A.count p := by exact_mod_cast hcountR
  let t : Multiset ℕ := Multiset.replicate p p
  have ht : t ≤ A := by
    rw [Multiset.le_iff_count]
    intro q
    by_cases hq : q = p
    · subst q
      simp [t, hcount]
    · rw [Multiset.count_replicate]
      have hpq : ¬ p = q := by intro h; exact hq h.symm
      simp only [Multiset.count_replicate, hpq, ite_false]
      exact Nat.zero_le _
  have hmass : P312.mass t = 1 := by
    simp [P312.mass, t, hp0.ne']
  have hgood : P312.Good x A :=
    ⟨t, ht, by rw [hmass]; linarith [Real.exp_pos (-x)], hmass.le⟩
  exact hB hgood

lemma weight_filter_eq {s : Multiset ℕ} {f : ℕ → Prop} [DecidablePred f] {p : ℕ}
    (hp : p ∈ s.filter f) : weight (s.filter f) p = weight s p := by
  have h := (Multiset.mem_filter.mp hp).2
  unfold weight
  rw [Multiset.count_filter_of_pos h]

end
end P312II