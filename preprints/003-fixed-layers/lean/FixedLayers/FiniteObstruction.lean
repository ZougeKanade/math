module

public import FixedLayers.Empirical
public import FixedLayers.CommonCutoff

/-! # Finite moment obstruction

At a level above the continuum cutoff a single denominator suffices to
obstruct a proposed family with fixed bounds. All empirical errors in this
statement are finite sums. There is no exceptional-set parameter.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace FixedLayers.Obstruction
open Exclusion Empirical Sampling

variable {K n m r : ℕ} {η α β h a M C : ℝ} {I : Set ℕ}

structure Sample where
  s : Finset ℕ
  m : ℕ → ℕ
  v : ℕ → ℝ

def Sample.eval (d : Sample) (f : ℕ → ℝ) := ∑ p ∈ d.s, d.v p * f (d.m p)

def signedGrid (d : Sample) (n : ℕ) (h : ℝ) : GridWeights := fun _ k =>
  if k ∈ kept _ n h then d.eval (symmetricTest defaultOrdering k) else 0

def atomMoment (d : Sample) (α : ℝ) (k : Counts (r+1)) :=
  d.eval (fun m => projects (visibleBern α k) (orderedCoord m (defaultOrdering m)))

def tolerance (n : ℕ) : ℝ := 1 / (4*n : ℝ)

/-- The first moment is exact when the source is normalized by the actual
prime-pair count. All other tests use one fixed denominator. -/
structure Pass (K n : ℕ) (η α M C : ℝ) (d : Sample) : Prop where
  support : ∀ p ∈ d.s, retained K (d.m p) Set.univ η
  mass : ∑ p ∈ d.s, |d.v p| ≤ M
  first : d.eval (symmetricTest defaultOrdering (fun _ : Fin 1 => n)) = -1
  bounds : ∀ j, 1 ≤ j → j ≤ K → ∀ k ∈ gridPoints j n,
    -(1+tolerance n)*gridMass n k ≤ d.eval (symmetricTest defaultOrdering k) ∧
    d.eval (symmetricTest defaultOrdering k) ≤ C*gridMass n k
  small : ∀ r < K, (∑ k ∈ allCounts (r+1) n, |atomMoment d α k|) ≤ tolerance n

theorem row_eq (hh : 0 < h) (d : Sample) (f : Vec r → ℝ) :
    gridRow K n (signedGrid d n h) f = d.eval (sampleTest defaultOrdering K n h f) := by
  have hx (j : ℕ) :
      (∑ k ∈ gridPoints j n, signedGrid d n h j k * projects f (point n k)) =
        ∑ k ∈ kept j n h, d.eval (symmetricTest defaultOrdering k) *
          projects f (point n k) := by
    rw [← sum_subset (kept_subset_grid (m := j) (n := n) hh)
      (f := fun k => signedGrid d n h j k * projects f (point n k))
      (fun k _ hk => by simp [signedGrid,hk])]
    exact sum_congr rfl fun k hk => by simp [signedGrid,hk]
  simp only [gridRow, hx, sampleTest, Sample.eval, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm (s := d.s)]
  apply sum_congr rfl
  intro k _
  exact sum_congr rfl (fun _ _ => mul_assoc _ _ _)

theorem moment_eq (d : Sample) (f : Vec r → ℝ) :
    d.eval (fun m => projects (polyLift n α f) (orderedCoord m (defaultOrdering m))) =
      ∑ k ∈ allCounts (r+1) n, atomMoment d α k * f (point n k ∘ Fin.succEmb r) := by
  simp only [atomMoment, polyLift, Sample.eval, projects, mul_sum, sum_mul]
  conv_lhs => arg 2; ext p; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro p _
  exact sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

theorem row_le {d : Sample} (hp : Pass K n η α M C d) (hn : 0 < n)
    (hh : 0 < h) (ha : 0 < a) (hgap : h + 2*a ≤ η)
    (hβ : 0 ≤ β) (hsep : β + 2*a ≤ α)
    (hr : r < K) (f : Vec r → ℝ) (hf : TestAt β f) :
    |gridRow K n (signedGrid d n h) f| ≤
      M * (Empirical.cost K r * Real.exp (-(a^2)*n)) + tolerance n := by
  let F := sampleTest defaultOrdering K n h f
  let G := fun m => projects (polyLift n α f) (orderedCoord m (defaultOrdering m))
  rw [row_eq hh]
  have he := abs_sub_le (d.eval F) (d.eval G) 0
  rw [sub_zero,sub_zero] at he
  refine he.trans (add_le_add ?_ ?_)
  · unfold Sample.eval
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp.mass
      (mul_nonneg (Empirical.cost_nonneg _ _) (Real.exp_pos _).le))
    rw [sum_mul]
    apply sum_le_sum
    intro p hmem
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (sample_error defaultOrdering hn (hp.support p hmem) hh.le ha hgap hβ hsep hf)
      (abs_nonneg _)
  · unfold G
    rw [moment_eq]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (hp.small r hr))
    intro k _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf.1 _)


theorem eventual_repair (hK : 0 < K) (hC : 0 ≤ C)
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 < a) (hgap : h+2*a ≤ η)
    (hβ : 0 ≤ β) (hsep : β+2*a ≤ α) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ d, Pass K n η α M C d →
      ∃ z, GridData K n h C β (1/(n : ℝ)) z := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ r ∈ range K,
      4*M*Empirical.cost K r*Real.exp (-(a^2)*n) ≤ 1/(n : ℝ) := by
    apply (eventually_all_finset _).mpr
    intro r _
    filter_upwards [eventually_absorb (4*M*Empirical.cost K r) ha,
      eventually_inverse (show 0 < a^2/2 by positivity)] with n h₁ h₂
    exact h₁.trans h₂
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hsmall hn
  intro d hp
  have hn' : 0 < (n : ℝ) := by positivity
  have hd : 0 ≤ tolerance n := by unfold tolerance; positivity
  have hd' : 2*tolerance n ≤ 1/(2*n : ℝ) := by
    apply le_of_eq
    unfold tolerance
    field_simp
    <;> ring
  refine ⟨_,repair_grid hK hn hh1 hC hd hd' (z := symmWeights (signedGrid d n h))
    ⟨?_,?_,?_⟩⟩
  · have hk : (fun _ : Fin 1 => n) ∈ kept 1 n h := by
      refine mem_filter.mpr ⟨mem_allCounts.mpr (by simp), fun i => ?_⟩
      simpa [point, hn.ne'] using hh1
    rw [symmWeights_single, signedGrid, ite_eq_left hk, hp.first, neg_add_cancel, abs_zero]
    exact hd
  · intro m hm hmK k hk
    refine ⟨symmWeights_bounds (fun σ => ?_), ?_, symmWeights_perm _ _⟩
    · rw [← perm_mass σ n k, signedGrid]
      split
      · exact hp.bounds m hm hmK _ (perm_mem_grid σ hk)
      · have hm' := mass_nonneg n (k ∘ σ)
        exact ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) hm', mul_nonneg hC hm'⟩
    · rintro ⟨i,hi⟩
      have hu (σ : Equiv.Perm (Fin m)) : k ∘ σ ∉ kept m n h := by
        intro hk'
        have ht := (mem_filter.mp hk').2 (σ.symm i)
        exact hi.not_ge (by simpa [point] using ht)
      simp [symmWeights,signedGrid,hu]
  · intro r hr f hf
    rw [symmWeights_row]
    refine (row_le hp hn hh ha hgap hβ hsep hr f hf).trans ?_
    have hb := hsmall r (mem_range.mpr hr)
    unfold tolerance
    rw [show 1/(4*(n:ℝ)) = (1/(n:ℝ))/4 by field_simp,
        show 1/(2*(n:ℝ)) = (1/(n:ℝ))/2 by field_simp]
    linarith

/-- In fact every sufficiently large denominator obstructs these samples. -/
theorem finite_obstruction (hK : 0 < K) (hη : 0 < η) (hη1 : η ≤ 1)
    (hu : α < 1) (hc : cutoff (Continuum K) < α) (M : ℝ)
    (C : ℚ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ d, ¬ Pass K n η α M C d := by
  obtain ⟨β,h₁,h₂⟩ := exists_between hc
  have hb : 0 < β := (cutoff_nonneg (P := Continuum K) (fun _ h => h.1)).trans_lt h₁
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hη
  let a := min ((η-q)/2) ((α-β)/2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have he := eventual_repair hK (by exact_mod_cast hC.le : (0:ℝ) ≤ C)
    hq (hq'.le.trans hη1) ha
    (show (q:ℝ)+2*a ≤ η by linarith [show a ≤ (η-q)/2 from min_le_left _ _])
    hb.le (show β+2*a ≤ α by linarith [show a ≤ (α-β)/2 from min_le_right _ _]) M
  by_contra h
  apply (neither_above hK h₁).2
  refine ⟨⟨hb,h₂.trans hu⟩,q,C,by exact_mod_cast hq,hC,?_⟩
  rw [not_eventually] at h
  refine (h.and_eventually (he.and (eventually_gt_atTop (0 : ℕ)))).mono ?_
  rintro n ⟨h,he,hn⟩
  push Not at h
  obtain ⟨d,hd⟩ := h
  exact ⟨hn,he d hd⟩

end FixedLayers.Obstruction

