module

public import FixedLayers.TransferArcs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! # Two explicit analytic inputs for minor arcs

The intended sources are the statements
`OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound` and
`OAI.Problem337.VaughanBilinear.sum_geometricBound_difference_le`
in the upstream Goldbach project, VinogradovPolylogMinorSaving.lean.
Here both are propositions. The application below has to receive proofs.
Only the integer interval special case of the second statement is needed. -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace FixedLayers.Transfer.Minor

def phase (x : ℝ) : ℂ := Real.fourierChar x

def geometric (M : ℕ) (x : ℝ) : ℝ :=
  if phase x = 1 then M else min (M : ℝ) (2 / ‖1 - phase x‖)

def envelope (x q : ℝ) : ℝ :=
  x / Real.sqrt q + x ^ (4/5 : ℝ) + Real.sqrt (x*q)

structure Near (ξ : ℝ) (a : ℤ) (q : ℕ) : Prop where
  pos : 0 < q
  cop : IsCoprime a (q : ℤ)
  approx : |ξ - (a : ℝ)/q| ≤ 1 / (q : ℝ)^2

def VaughanInput : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ (ξ : ℝ) (a : ℤ) (q : ℕ), Near ξ a q → q ≤ N →
    ‖∑ k ∈ Ioc 0 N, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * phase (ξ*k)‖ ≤
      16200 * (Real.log N)^4 * envelope N q

def SpacingInput : Prop :=
  ∀ (ξ : ℝ) (a : ℤ) (q : ℕ), Near ξ a q → ∀ M N n : ℕ,
    (∑ k ∈ Ioc 0 N, geometric M (ξ * ((n : ℝ) - k))) ≤
      (2 * (N : ℝ) / q + 1) *
        (2 * (M : ℝ) + 4 * q * (1 + Real.log (2 * (q : ℝ))))

/-- Specialize the upstream spacing theorem to the positive integer interval.
Here the column set may be much larger than the interval because several
ordered tuples can have the same product. Multiplicity is handled separately. -/
theorem spacing_of_injective
    (source : ∀ (ξ : ℝ) (a : ℤ) (q : ℕ), 0 < q → IsCoprime a (q : ℤ) →
      |ξ - (a : ℝ)/q| ≤ 1 / (q : ℝ)^2 →
      ∀ (M : ℕ) (t : Finset ℕ) (f : ℕ → ℤ) (L : ℤ) (N : ℕ),
      (∀ k ∈ t, f k ∈ Ico L (L + N)) → Set.InjOn f t → ∀ n : ℤ,
      (∑ k ∈ t, geometric M (ξ * ((n - f k : ℤ) : ℝ))) ≤
        (2 * (N : ℝ) / q + 1) *
          (2 * (M : ℝ) + 4 * q * (1 + Real.log (2 * (q : ℝ))))) :
    SpacingInput := by
  intro ξ a q h M N n
  have hr : ∀ k ∈ Ioc 0 N, (k : ℤ) ∈ Ico 1 (1 + (N : ℤ)) := by
    intro k hk
    rw [mem_Ioc] at hk
    rw [mem_Ico]
    omega
  have hi : Set.InjOn (fun k : ℕ => (k : ℤ)) (Ioc 0 N : Finset ℕ) :=
    fun i _ j _ h => by exact_mod_cast (show (i : ℤ) = j from h)
  simpa only [Int.cast_sub, Int.cast_natCast] using
    source ξ a q h.pos h.cop h.approx M _ _ 1 N hr hi n

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Circle.norm_coe _

theorem exp_phase (ξ : ℝ) (u : ℕ) : exponential ξ u = phase (ξ*u) := by
  rw [exponential, phase, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

theorem phase_diff (x y : ℝ) :
    phase x * (starRingEnd ℂ) (phase y) = phase (x-y) := by
  unfold phase
  rw [Circle.starRingEnd_addChar, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

theorem geometric_nonneg (M : ℕ) (x : ℝ) : 0 ≤ geometric M x := by
  unfold geometric
  split <;> positivity

theorem geometric_mono {L M : ℕ} (h : L ≤ M) (x : ℝ) :
    geometric L x ≤ geometric M x := by
  unfold geometric
  split
  · exact_mod_cast h
  · exact min_le_min_right _ (by exact_mod_cast h)

theorem geometric_sum (x : ℝ) (M : ℕ) :
    ‖∑ m ∈ range M, phase (x*m)‖ ≤ geometric M x := by
  have htr : ‖∑ m ∈ range M, phase (x*m)‖ ≤ (M : ℝ) :=
    (norm_sum_le _ _).trans (by simp [phase_norm])
  unfold geometric
  split
  · exact htr
  · rename_i h
    refine le_min htr ((le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h)))).mpr ?_)
    rw [← norm_mul, sum_mul]
    have he (m : ℕ) : phase (x*m) * (1 - phase x) =
        phase (x*m) - phase (x*(m+1 : ℕ)) := by
      push_cast
      rw [mul_add, mul_one, phase_add, mul_sub, mul_one]
    simp_rw [he]
    rw [sum_range_sub']
    exact (norm_sub_le _ _).trans (by simp [phase_norm]; norm_num)

/-- A positive integer interval contained in the row range, possibly empty. -/
structure Segment (M : ℕ) (s : Finset ℕ) : Prop where
  subset : s ⊆ Ioc 0 M
  between : ∀ {i j k}, i ∈ s → k ∈ s → i ≤ j → j ≤ k → j ∈ s

theorem Segment.inter {M : ℕ} {s t : Finset ℕ} (h : Segment M s) (g : Segment M t) :
    Segment M (s ∩ t) :=
  ⟨fun _ hi => h.subset (mem_inter.mp hi).1,
    fun hi hk hij hjk => mem_inter.mpr
      ⟨h.between (mem_inter.mp hi).1 (mem_inter.mp hk).1 hij hjk,
       g.between (mem_inter.mp hi).2 (mem_inter.mp hk).2 hij hjk⟩⟩

theorem Segment.endpoints {M : ℕ} {s : Finset ℕ} (h : Segment M s) (hs : s.Nonempty) :
    ∃ L U : ℕ, 0 < L ∧ L ≤ U ∧ U ≤ M ∧ s = Icc L U := by
  refine ⟨s.min' hs, s.max' hs, (mem_Ioc.mp (h.subset (min'_mem _ _))).1,
    min'_le _ _ (max'_mem _ _), (mem_Ioc.mp (h.subset (max'_mem _ _))).2, ?_⟩
  ext i
  exact ⟨fun hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩,
    fun hi => h.between (min'_mem _ _) (max'_mem _ _) (mem_Icc.mp hi).1 (mem_Icc.mp hi).2⟩

theorem Segment.geometric {M : ℕ} {s : Finset ℕ} (h : Segment M s) (x : ℝ) :
    ‖∑ p ∈ s, phase (x*p)‖ ≤ Minor.geometric M x := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simpa using geometric_nonneg M x
  obtain ⟨L,U,hL,hLU,hU,rfl⟩ := h.endpoints hs
  rw [show Icc L U = Ico L (U+1) by ext; simp, sum_Ico_eq_sum_range]
  simp only [Nat.cast_add, mul_add, phase_add]
  rw [← mul_sum, norm_mul, phase_norm, one_mul]
  exact (geometric_sum _ _).trans (geometric_mono (by omega) _)

end FixedLayers.Transfer.Minor
