import P312III.Statements

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- A maximal `h`-separated subset of a finite set of points on the line is
`1/p` large when every closed `h`-neighbourhood contains at most a `p`-fraction
of the finite set. -/
lemma greedy_separated_card {α : Type} [DecidableEq α] (B : Finset α)
    (f : α → ℝ) {h p : ℝ} (hh : 0 < h) (hB : 0 < B.card) (hp : 0 < p)
    (hbound : ∀ z : ℝ,
      ((B.filter fun u => |f u - z| ≤ h).card : ℝ) ≤ p * (B.card : ℝ)) :
    ∃ A : Finset α, A ⊆ B ∧ 1 / p ≤ (A.card : ℝ) ∧
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → h < |f u - f v| := by
  classical
  let fam : Finset (Finset α) := B.powerset.filter fun A =>
    ∀ u ∈ A, ∀ v ∈ A, u ≠ v → h < |f u - f v|
  have hfam_mem {A : Finset α} : A ∈ fam ↔ A ⊆ B ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → h < |f u - f v|) := by
    simp [fam]
  have h0 : (∅ : Finset α) ∈ fam := by
    rw [hfam_mem]
    exact ⟨empty_subset _, by simp⟩
  have h0ne : fam.Nonempty := ⟨∅, h0⟩
  obtain ⟨A, hA, hmax⟩ := fam.exists_max_image (fun A : Finset α => A.card) h0ne
  have hAsub : A ⊆ B := (hfam_mem.mp hA).1
  have hAsep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → h < |f u - f v| := (hfam_mem.mp hA).2
  have hcover : ∀ u ∈ B, ∃ a ∈ A, |f u - f a| ≤ h := by
    intro u hu
    by_cases huA : u ∈ A
    · refine ⟨u, huA, ?_⟩
      simpa using hh.le
    · by_contra hno
      push Not at hno
      have hsep_add : ∀ x ∈ insert u A, ∀ y ∈ insert u A, x ≠ y →
          h < |f x - f y| := by
        intro x hx y hy hxy
        simp only [mem_insert] at hx hy
        rcases hx with rfl | hxA
        · rcases hy with rfl | hyA
          · exact (hxy rfl).elim
          · exact hno y hyA
        · rcases hy with rfl | hyA
          · have := hno x hxA
            rwa [abs_sub_comm]
          · exact hAsep x hxA y hyA hxy
      have hinsert_mem : insert u A ∈ fam := by
        rw [hfam_mem]
        exact ⟨insert_subset hu hAsub, hsep_add⟩
      have hcard_le : (insert u A).card ≤ A.card := hmax _ hinsert_mem
      have hcard_lt : A.card < (insert u A).card := card_lt_card (ssubset_insert huA)
      omega
  let N : α → Finset α := fun a => B.filter fun u => |f u - f a| ≤ h
  have hBsub : B ⊆ A.biUnion N := by
    intro u hu
    obtain ⟨a, haA, hle⟩ := hcover u hu
    exact mem_biUnion.mpr ⟨a, haA, mem_filter.mpr ⟨hu, hle⟩⟩
  have hcardB_nat : B.card ≤ ∑ a ∈ A, (N a).card :=
    (card_le_card hBsub).trans card_biUnion_le
  have hcardB : (B.card : ℝ) ≤ ∑ a ∈ A, ((N a).card : ℝ) := by
    exact_mod_cast hcardB_nat
  have hsum : (∑ a ∈ A, ((N a).card : ℝ)) ≤
      (A.card : ℝ) * (p * (B.card : ℝ)) := by
    calc
      (∑ a ∈ A, ((N a).card : ℝ)) ≤ ∑ _a ∈ A, (p * (B.card : ℝ)) := by
        apply sum_le_sum
        intro a ha
        exact hbound (f a)
      _ = (A.card : ℝ) * (p * (B.card : ℝ)) := by simp
  have hprod : (B.card : ℝ) ≤ (A.card : ℝ) * p * (B.card : ℝ) := by
    calc
      (B.card : ℝ) ≤ ∑ a ∈ A, ((N a).card : ℝ) := hcardB
      _ ≤ (A.card : ℝ) * (p * (B.card : ℝ)) := hsum
      _ = (A.card : ℝ) * p * (B.card : ℝ) := by ring
  have hBposR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB
  have hone : 1 ≤ (A.card : ℝ) * p := by
    have hprod' : (1 : ℝ) * (B.card : ℝ) ≤ ((A.card : ℝ) * p) * (B.card : ℝ) := by
      simpa using hprod
    exact le_of_mul_le_mul_right hprod' hBposR
  have hsize : 1 / p ≤ (A.card : ℝ) := by
    rw [div_le_iff₀ hp]
    simpa [mul_comm] using hone
  exact ⟨A, hAsub, hsize, hAsep⟩

lemma box_card_pos {x a : ℝ} {S : Finset ℕ} : 0 < (box x a S).card := by
  classical
  have hnonempty : (box x a S).Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    rw [box, Fintype.mem_piFinset]
    intro p
    rw [mem_range]
    omega
  exact Finset.card_pos.mpr hnonempty

/-- The greedy-separation corollary follows from Theorem 2. -/
theorem thm2Greedy_of_thm2 {a : ℝ} (h2 : Thm2 a) : Thm2Greedy a := by
  intro ha0 ha htheta ε hε
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨x0, hx0⟩ := h2 ha0 ha ε' hε'
  refine ⟨max x0 (max 1 (2 / ε)), ?_⟩
  intro x hx E hE
  have hxx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := by
    have h1 : 1 ≤ max 1 (2 / ε) := le_max_left _ _
    have h2' : max 1 (2 / ε) ≤ max x0 (max 1 (2 / ε)) := le_max_right _ _
    exact h1.trans (h2'.trans hx)
  have hxε : 2 / ε ≤ x := by
    have h1 : 2 / ε ≤ max 1 (2 / ε) := le_max_right _ _
    have h2' : max 1 (2 / ε) ≤ max x0 (max 1 (2 / ε)) := le_max_right _ _
    exact h1.trans (h2'.trans hx)
  have hxpos : 0 < x := by linarith
  obtain ⟨S, hSE, hScard, hconc⟩ := hx0 x hxx0 E hE
  have hboxpos : 0 < (box x a S).card := box_card_pos
  have hboxposR : (0 : ℝ) < ((box x a S).card : ℝ) := by exact_mod_cast hboxpos
  let p : ℝ := 2 * Real.exp (-(theta a - ε') * x)
  have hp : 0 < p := by dsimp [p]; positivity
  have hbound0 : ∀ z : ℝ,
      (((box x a S).filter fun u => |boxSum S u - z| ≤ eta x).card : ℝ) ≤
        p * ((box x a S).card : ℝ) := by
    intro z
    have hb := hconc 0 (le_refl (0 : ℝ)) z
    have hb' : (((box x a S).filter fun u =>
        |boxSum S u - z| ≤ x ^ (0 : ℝ) * eta x).card : ℝ) ≤
        (2 * x ^ (0 : ℝ) * Real.exp (-(theta a - ε') * x)) *
          ((box x a S).card : ℝ) := by
      unfold boxProb at hb
      exact (div_le_iff₀ hboxposR).mp hb
    have hxpow : x ^ (0 : ℝ) = 1 := Real.rpow_zero x
    rw [hxpow] at hb'
    simpa [p, hxpow] using hb'
  have heta : 0 < eta x := eta_pos x
  obtain ⟨A, hAbox, hAsize, hAsep⟩ :=
    greedy_separated_card (box x a S) (boxSum S) heta hboxpos hp hbound0
  refine ⟨S, hSE, hScard, A, hAbox, ?_, ?_⟩
  · -- The factor `2` and the change from `ε` to `ε/2` are absorbed.
    have htwo : (2 : ℝ) ≤ Real.exp ((ε / 2) * x) := by
      have hprod : 2 ≤ ε * x := by
        rw [div_le_iff₀ hε] at hxε
        linarith [hxε]
      have ht : 1 ≤ (ε / 2) * x := by nlinarith
      have hlow := Real.add_one_le_exp ((ε / 2) * x)
      linarith
    have hsplit : Real.exp ((theta a - ε') * x) =
        Real.exp ((theta a - ε) * x) * Real.exp ((ε / 2) * x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [ε']
      ring
    have hinv : 1 / p = Real.exp ((theta a - ε') * x) / 2 := by
      dsimp [p]
      have harg : (-(theta a - ε')) * x = -((theta a - ε') * x) := by ring
      rw [harg, Real.exp_neg]
      have hne : Real.exp ((theta a - ε') * x) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]
    have hexp_le : Real.exp ((theta a - ε) * x) ≤ 1 / p := by
      rw [hinv, hsplit]
      have hpos : 0 < Real.exp ((theta a - ε) * x) := Real.exp_pos _
      nlinarith
    exact hexp_le.trans hAsize
  · intro u hu v hv huv
    exact hAsep u hu v hv huv

/-- Explicit numerical consequence of Theorem 2 at `a = 0`:
at least `exp(0.99997999 x)` pairwise `η`-separated sums. -/
theorem thm2Greedy_a0_numeric (h20 : Thm2 0) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ, Config x E →
      ∃ S : Finset ℕ, S ⊆ E ∧ S.card = m2 x ∧
        ∃ A : Finset (S → ℕ), A ⊆ box x 0 S ∧
          Real.exp (0.99997999 * x) ≤ (A.card : ℝ) ∧
          ∀ u ∈ A, ∀ v ∈ A, u ≠ v → eta x < |boxSum S u - boxSum S v| := by
  have hg : Thm2Greedy 0 := thm2Greedy_of_thm2 h20
  have htheta : 0 < theta 0 := lt_trans (by norm_num) theta_zero_bounds.1
  have hdelta_half : delta < 1 / 2 := by unfold delta; norm_num
  have hrange : (0 : ℝ) < 1 / 2 - delta := by linarith [delta_pos]
  let ε : ℝ := theta 0 - 0.99997999
  have hε : 0 < ε := by dsimp [ε]; linarith [theta_zero_bounds.1]
  obtain ⟨x0, hx0⟩ := hg (le_refl (0 : ℝ)) hrange htheta ε hε
  refine ⟨x0, ?_⟩
  intro x hx E hE
  obtain ⟨S, hSE, hScard, A, hA, hAcard, hsep⟩ := hx0 x hx E hE
  refine ⟨S, hSE, hScard, A, hA, ?_, hsep⟩
  have hval : theta 0 - ε = 0.99997999 := by dsimp [ε]; ring
  have hbound := hAcard
  rw [hval] at hbound
  exact hbound

end

end P312III
