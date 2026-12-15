module

public import FixedLayers.FiberDirBase

/-! # Pointwise Dirichlet bounds, including a uniform large-deviation estimate -/

@[expose] public section
noncomputable section
open Finset MeasureTheory
namespace FixedLayers.FiberDir

variable {m r j n : ℕ} {k : Counts (m+1)} {x : Vec (m+1)} {δ : ℝ}

theorem pred_sum (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n) :
    (∑ i, (k i - 1)) + (m+1) = n := by
  have h := sum_congr (s₁ := univ) rfl
    (fun i _ => Nat.sub_add_cancel (hk i))
  simpa [sum_add_distrib, hs] using h

/-- Removing one from every parameter turns the density into a bounded
falling-factorial factor times one multinomial probability. -/
theorem dir_bern (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n) :
    Bernstein.dir n k x = (n-1).descFactorial m *
      Bernstein.bern (fun i => k i - 1) x := by
  have ht := pred_sum hk hs
  have hp : ∑ i, (k i - 1) = n - 1 - m := by omega
  have he : ((n - 1 - m).factorial : ℝ) * (n-1).descFactorial m =
      (n-1).factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (show m ≤ n-1 by omega)
  rw [Bernstein.dir, Bernstein.bern_eq hp, ← he]
  ring

theorem dir_nonneg (hx : ∀ i, 0 ≤ x i) (n : ℕ) (k : Counts (m+1)) :
    0 ≤ Bernstein.dir n k x := by
  unfold Bernstein.dir
  exact mul_nonneg (by positivity) (prod_nonneg fun i _ => pow_nonneg (hx i) _)

theorem falling_le (n m : ℕ) : ((n-1).descFactorial m : ℝ) ≤ (n : ℝ)^m := by
  exact_mod_cast (Nat.descFactorial_le_pow (n-1) m).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

theorem dir_le (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) :
    Bernstein.dir n k x ≤ (n : ℝ)^m := by
  let l := fun i => k i - 1
  have h := Bernstein.sum_bern_le hx hx1 (s := {l}) (n := ∑ i, l i)
    (by simp)
  rw [sum_singleton] at h
  rw [dir_bern hk hs]
  exact (mul_le_of_le_one_right (by positivity) h).trans (falling_le n m)

/-- A set of coordinates has at least δ more empirical mass than its
value at x. Removing one count per coordinate costs at most half this gap. -/
theorem dir_tail (hk : ∀ i, 0 < k i) (hs : ∑ i, k i = n)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (s : Finset (Fin (m+1)))
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hn : 2*(m+1 : ℝ) ≤ (n : ℝ)*δ)
    (hgap : (n : ℝ)*((∑ i ∈ s, x i) + δ) ≤ ∑ i ∈ s, (k i : ℝ)) :
    Bernstein.dir n k x ≤ (n : ℝ)^m * Real.exp (-(δ^2/32)*n) := by
  let l := fun i => k i - 1
  let d := ∑ i, l i
  have hp : (d : ℝ) + (m+1 : ℝ) = n := by exact_mod_cast pred_sum hk hs
  have hn' : 0 < (n : ℝ) := by nlinarith
  have hx' := sum_add_sum_compl s x
  rw [hx1] at hx'
  have hs' := sum_add_sum_compl s (fun i => (k i : ℝ))
  have hk' : ∑ i, (k i : ℝ) = n := by exact_mod_cast hs
  rw [hk'] at hs'
  have hnonneg : 0 ≤ ∑ i ∈ sᶜ, (k i : ℝ) := sum_nonneg fun _ _ => by positivity
  have hxs : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
  let β := (∑ i ∈ sᶜ, x i) - δ/2
  have hβ : 0 ≤ β := by
    apply le_of_mul_le_mul_left _ hn'
    unfold β
    nlinarith [congrArg (fun t => (n : ℝ)*t) hx']
  have hb : β ≤ 1 := by unfold β; linarith
  have hl : ∑ i ∈ sᶜ, (l i : ℝ) ≤ (d : ℝ)*β := by
    refine (sum_le_sum (g := fun i => (k i : ℝ))
      (fun i _ => Nat.cast_le.mpr (Nat.sub_le (k i) 1))).trans ?_
    have h₁ : (∑ i ∈ sᶜ, (k i : ℝ)) ≤ (n : ℝ)*(β - δ/2) := by
      unfold β
      nlinarith [congrArg (fun t => (n : ℝ)*t) hx']
    nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (m+1 : ℝ)),
      congrArg (fun t => t * β) hp]
  have h := Bernstein.bern_lower_tail hx hx1 sᶜ hβ (by linarith : 0 < δ/4)
    (by unfold β; linarith) (n := d) (b := {l}) (by simp [d]) (by simpa using hl)
  rw [sum_singleton] at h
  have hdn : (n : ℝ) ≤ 2*d := by nlinarith
  rw [dir_bern hk hs]
  refine mul_le_mul (falling_le _ _) (h.trans (Real.exp_le_exp.mpr ?_))
    (Bernstein.bern_nonneg hx _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hdn (sq_nonneg δ)]

variable {q : Counts r} {y : Vec r}

theorem marked_counts (hq : ∀ i, 0 < q i) (hnq : ∑ i, q i < n) :
    (∀ i, 0 < (Fin.cons (n - ∑ i, q i) q : Counts (r+1)) i) ∧
      (∑ i, (Fin.cons (n - ∑ i, q i) q : Counts (r+1)) i) = n := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa using Nat.sub_pos_of_lt hnq
    · simpa using hq a
  · simp [Fin.sum_univ_succ, Nat.sub_add_cancel hnq.le]

theorem marked_coords (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1) :
    (∀ i, 0 ≤ chart y i) ∧ (∑ i, chart y i) = 1 :=
  ⟨fun i => (Bernstein.fill_pos (show y ∈ Bernstein.openChart r 1 from ⟨hy,hs⟩) i).le,
    Bernstein.sum_fill _ _⟩

theorem markPdf_nonneg (_hq : ∀ i, 0 < q i) (_hnq : ∑ i, q i < n)
    (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1) : 0 ≤ markPdf n q y :=
  dir_nonneg (marked_coords hy hs).1 _ _

theorem markPdf_le (hq : ∀ i, 0 < q i) (hnq : ∑ i, q i < n)
    (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1) : markPdf n q y ≤ (n : ℝ)^r :=
  dir_le (marked_counts hq hnq).1 (marked_counts hq hnq).2
    (marked_coords hy hs).1 (marked_coords hy hs).2

theorem markPdf_tail (hq : ∀ i, 0 < q i) (hnq : ∑ i, q i < n)
    (hy : ∀ i, 0 < y i) (hs : ∑ i, y i < 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hn : 4*(r+1 : ℝ) ≤ (n : ℝ)*δ)
    (hgap : (n : ℝ)*((∑ i, y i) + δ) ≤ ∑ i, (q i : ℝ)) :
    markPdf n q y ≤ (n : ℝ)^r * Real.exp (-(δ^2/128)*n) := by
  let e : Fin r ↪ Fin (r+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  have h := dir_tail (marked_counts hq hnq).1 (marked_counts hq hnq).2
    (marked_coords hy hs).1 (marked_coords hy hs).2 (univ.map e)
    hd hd1 (by linarith) (by simpa [e,chart] using hgap)
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg δ]) (by positivity)

end FixedLayers.FiberDir
