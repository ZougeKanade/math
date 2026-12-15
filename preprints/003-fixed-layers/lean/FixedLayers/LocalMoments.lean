module

public import FixedLayers.FiniteObstruction

/-! # Ordinary interval rows control all the local moments -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace FixedLayers.Obstruction
open Exclusion Sampling

variable {K N r n B : ℕ} {η α θ H C R : ℝ} {I : Set ℕ} {w : ℕ → ℝ}

def source (K N : ℕ) (I : Set ℕ) (η : ℝ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ retained K (N-p) I η

def localSample (K N : ℕ) (I : Set ℕ) (η R : ℝ) (w : ℕ → ℝ) : Sample :=
  ⟨source K N I η, fun p => N-p, fun p => (w p - 1) / R⟩

theorem empirical_source (f : Vec r → ℝ) :
    empirical defaultOrdering K N w I η f =
      ∑ p ∈ source K N I η, (w p - 1) *
        projects f (orderedCoord (N-p) (defaultOrdering (N-p))) := by
  rw [source, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : p.Prime <;> simp [changeAt,h]

def marked (K N r : ℕ) (I : Set ℕ) (η : ℝ) : Finset (Exclusion.Atom N r) :=
  (source K N I η).sigma fun p =>
    (univ : Finset (Fin r ↪ Fin (N-p).primeFactors.card))

theorem empirical_marked (f : Vec r → ℝ) :
    empirical defaultOrdering K N w I η f =
      ∑ a ∈ marked K N r I η, (w a.1 - 1) * f (projected defaultOrdering a) := by
  rw [empirical_source, marked, sum_sigma]
  simp only [projects, projected, mul_sum]

theorem subprob {a : Exclusion.Atom N r} (ha : a ∈ marked K N r I η) :
    (∀ i, 0 ≤ projected defaultOrdering a i) ∧
    (∑ i, projected defaultOrdering a i) ≤ 1 := by
  have hr : retained K (N-a.1) I η := (mem_filter.mp (mem_sigma.mp ha).1).2.2
  have hx := orderedCoord_mem_simplex hr.1 hr.2.2.1 (defaultOrdering (N-a.1))
  refine ⟨fun i => (hx.1 (a.2 i)).le, ?_⟩
  unfold projected
  simp only [Function.comp_apply]
  rw [← sum_image a.2.injective.injOn]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => (hx.1 i).le)).trans_eq hx.2

theorem local_moment_eq (k : Counts (r+1)) :
    atomMoment (localSample K N I η R w) α k =
      (Nat.multinomial univ k : ℝ) *
        empirical defaultOrdering K N w I η (visibleMono α (fun i => k i.succ) (k 0)) / R := by
  rw [empirical_source]
  simp only [atomMoment, Sample.eval, localSample, projects, visibleBern_eq, mul_sum,
    sum_div]
  refine sum_congr rfl fun p _ => sum_congr rfl fun e _ => ?_
  ring_nf
  rfl

theorem local_moment_le (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hgap : α + K*η ≤ θ)
    (hC : 0 ≤ C) (hw : Admissible K N C w)
    (hr : RowsAt N (level N θ) 1 w H) (hR : 0 < R)
    (hI : I.OrdConnected) (hB : 0 < B)
    (hsize : ∀ m ∈ I, 1 < m → (B : ℝ) < (m : ℝ)^η)
    (k : Counts (r+1)) :
    |atomMoment (localSample K N I η R w) α k| ≤
      (Nat.multinomial univ k : ℝ) *
        ((K : ℝ)^r * H + ((N : ℝ)/B)*((C+1)*(K : ℝ)^r)) / R := by
  have hH : 0 ≤ H := by
    obtain ⟨e,he,hs⟩ := hr
    exact (sum_nonneg fun i hi => (he i hi).1).trans hs
  rw [local_moment_eq, abs_div, abs_of_pos hR, abs_mul, Nat.abs_cast, empirical_marked]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hR.le
  apply abs_visibleMono_le (by positivity) _ (fun _ ha => subprob ha)
  intro γ hγ W hW
  rw [← empirical_marked]
  exact abs_empirical_box_le defaultOrdering hη hθ
    ((add_le_add hγ le_rfl).trans hgap) hC hw le_rfl hr hI hW hB hsize

def charge (K n r : ℕ) (C : ℝ) : ℝ :=
  ∑ k ∈ allCounts (r+1) n, (Nat.multinomial univ k : ℝ) *
    ((K : ℝ)^r + (C+1)*(K : ℝ)^r)

theorem small_of_rows {t : ℝ} (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hgap : α + K*η ≤ θ)
    (hC : 0 ≤ C) (hw : Admissible K N C w)
    (hr : RowsAt N (level N θ) 1 w H) (hR : 0 < R)
    (hI : I.OrdConnected) (hB : 0 < B)
    (hsize : ∀ m ∈ I, 1 < m → (B : ℝ) < (m : ℝ)^η)
    (hH : H ≤ t * R) (hN : (N : ℝ)/B ≤ t * R)
    (ht : charge K n r C * t ≤ tolerance n) :
    (∑ k ∈ allCounts (r+1) n, |atomMoment (localSample K N I η R w) α k|) ≤
      tolerance n := by
  refine le_trans ?_ ht
  rw [charge, sum_mul]
  apply sum_le_sum
  intro k _
  refine (local_moment_le hη hθ hgap hC hw hr hR hI hB hsize k).trans ?_
  rw [div_le_iff₀ hR]
  have hi := add_le_add (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ (K : ℝ)^r))
    (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (C+1)*(K : ℝ)^r))
  exact (mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ (Nat.multinomial univ k : ℝ))).trans_eq (by ring)

end FixedLayers.Obstruction
