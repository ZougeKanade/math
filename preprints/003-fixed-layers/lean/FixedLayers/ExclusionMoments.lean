module

public import FixedLayers.ExclusionSlots
import Mathlib.Data.Fin.Tuple.Finset

/-!
# Product-window moments for ordered prime tuples

The finite sets of primes may depend on the outer scale. Once the smallest
allowed prime is sufficiently large, all estimates below hold simultaneously
for every intermediate scale X greater than one.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Nat Classical Topology

namespace FixedLayers.Exclusion

variable {j : ℕ} {X L : ℝ} {S : Finset ℕ}

def logWeight (k : Counts j) (v : Fin j → ℕ) : ℝ :=
  ∏ i, Real.log (v i) ^ k i

def momentSum (S : Finset ℕ) (k : Counts j) (X : ℝ) : ℝ :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin j => S),
    if inWindow X (∏ i, v i) then logWeight k v else 0

def factWeight (k : Counts j) : ℝ := ∏ i, ((k i - 1)! : ℝ)

/-- Both controls come from the ordinary prime number theorem. -/
structure Controlled (L : ℝ) (S : Finset ℕ) : Prop where
  slot : ∀ p ∈ S, p.Prime ∧ Slot L p
  count : ∀ X : ℝ, 1 < X → ((S.filter (inWindow X)).card : ℝ) * Real.log X ≤ L/10 * X

theorem eventually_controlled (hL : 1 < L) :
    ∃ B : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ B ≤ p) → Controlled L S := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (eventually_slots hL)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (tendsto_sources.eventually
    (gt_mem_nhds (show (1/10 : ℝ) < L/10 by linarith)))
  refine ⟨max A ⌈T⌉₊, fun S hS => ⟨fun p hp =>
    ⟨(hS p hp).1, hA p (le_trans (le_max_left _ _) (hS p hp).2) (hS p hp).1⟩, ?_⟩⟩
  intro X hX
  have hX0 := zero_lt_one.trans hX
  by_cases hne : (S.filter (inWindow X)).Nonempty
  · obtain ⟨p,hp⟩ := hne
    obtain ⟨hps,_,hpx⟩ := mem_filter.mp hp
    have ht : T ≤ (p : ℝ) :=
      (Nat.le_ceil T).trans (by exact_mod_cast le_trans (le_max_right _ _) (hS p hps).2)
    have hsub : S.filter (inWindow X) ⊆ sources X := by
      intro q hq
      obtain ⟨hqs,hw⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (by linarith [hw.2])),
        (hS q hqs).1,hw⟩
    apply le_trans _ ((div_lt_iff₀ hX0).mp (hT X (by linarith))).le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (Real.log_pos hX).le
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul]
    have hL0 := zero_lt_one.trans hL
    positivity

theorem logWeight_nonneg (k : Counts j) (v : Fin j → ℕ) (hv : ∀ i, (v i).Prime) :
    0 ≤ logWeight k v :=
  prod_nonneg fun i _ => pow_nonneg (Real.log_nonneg (by exact_mod_cast (hv i).one_lt.le)) _

theorem factWeight_pos (k : Counts j) : 0 < factWeight k :=
  prod_pos fun _ _ => by positivity

private theorem moment_one (S : Finset ℕ) (k : Counts 1) (X : ℝ) :
    momentSum S k X = ∑ p ∈ S.filter (inWindow X), Real.log p ^ k 0 := by
  rw [momentSum, sum_filter]
  refine sum_nbij' (fun v => v 0) (fun p _ => p) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => Fintype.mem_piFinset.mp h _
  · exact fun _ h => Fintype.mem_piFinset.mpr fun _ => h
  · intro v _
    funext i
    rw [Subsingleton.elim i 0]
  · exact fun _ _ => rfl
  · intro v _
    simp only [Fin.prod_univ_one,logWeight]

private theorem tuple_sum (S : Finset ℕ) (f : (Fin (j+1) → ℕ) → ℝ) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin (j+1) => S), f v) =
      ∑ p ∈ S, ∑ v ∈ Fintype.piFinset (fun _ : Fin j => S), f (Fin.cons p v) := by
  have he := filter_piFinset_eq_map_consEquiv (α := fun _ : Fin (j+1) => ℕ)
    (fun _ => S) (fun _ => True)
  simp only [filter_true] at he
  rw [he, sum_map, sum_product]
  rfl

private theorem window_mul {p v : ℕ} (hp : 0 < (p : ℝ)) :
    inWindow X (p*v) ↔ inWindow (X/p) v := by
  unfold inWindow
  rw [Nat.cast_mul, show 11*(X/p)/20 = (11*X/20)/p by ring,
    show 13*(X/p)/20 = (13*X/20)/p by ring, div_lt_iff₀ hp, le_div_iff₀ hp, mul_comm (p : ℝ)]

/-- Peel off the first prime. Values p ≥ X cannot occur. -/
theorem moment_succ (hS : Controlled L S) (k : Counts (j+1)) (hX : 1 < X) :
    momentSum S k X = ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) < X),
      Real.log p ^ k 0 * momentSum S (fun i => k i.succ) (X/p) := by
  rw [momentSum, tuple_sum, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hS.slot p hp).1.pos
  simp only [logWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases hx : (p : ℝ) < X
  · rw [ite_eq_left hx, momentSum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [window_mul hp0, logWeight, mul_ite, mul_zero]
  · rw [ite_eq_right hx]
    refine sum_eq_zero fun v hv => ite_eq_right ?_
    intro hw
    have hv1 : 1 ≤ ∏ i, v i := one_le_prod (fun i _ =>
      (hS.slot _ (Fintype.mem_piFinset.mp hv i)).1.pos)
    have ht : (p : ℝ) ≤ ((p * ∏ i, v i : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right p hv1
    exact hx (by linarith [hw.2])

private theorem moment_base (hS : Controlled L S) (hL : 1 < L)
    (k : Counts 1) (hk : 0 < k 0) (hX : 1 < X) :
    momentSum S k X ≤ L/10 * L^(k 0) * X * Real.log X^(k 0-1) := by
  have hlog := Real.log_pos hX
  have hX0 := zero_lt_one.trans hX
  have hL0 := zero_lt_one.trans hL
  rw [moment_one]
  calc
    _ ≤ ∑ _p ∈ S.filter (inWindow X), Real.log X ^ k 0 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hs,_,hu⟩ := mem_filter.mp hp
      have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (hS.slot p hs).1.one_lt.le
      exact pow_le_pow_left₀ (Real.log_nonneg hp1)
        (Real.log_le_log (by linarith) (by linarith)) _
    _ = ((S.filter (inWindow X)).card : ℝ) * Real.log X * Real.log X^(k 0-1) := by
      rw [sum_const, nsmul_eq_mul, mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
    _ ≤ L/10 * X * Real.log X^(k 0-1) :=
      mul_le_mul_of_nonneg_right (hS.count X hX) (by positivity)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL.le)) hX0.le) (by positivity)

theorem degree_pos {k : Counts j} (hj : 1 ≤ j) (hk : ∀ i, 0 < k i) :
    0 < ∑ i, k i := by
  let i : Fin j := ⟨0,hj⟩
  exact (hk i).trans_le (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i))

private theorem moment_step (hS : Controlled L S) (hL : 1 < L)
    (k : Counts (j+1)) (hk : ∀ i, 0 < k i)
    (t : ℕ) (ht : 0 < t) (hX : 1 < X)
    (ih : ∀ Z : ℝ, 1 < Z →
      momentSum S (fun i => k i.succ) Z ≤
        L/10 * L^t * Z * Real.log Z^(t-1) * factWeight (fun i => k i.succ) / ((t-1)! : ℝ)) :
    momentSum S k X ≤
      L/10 * L^(k 0 + t) * X * Real.log X^(k 0 + t - 1) * factWeight k /
        ((k 0 + t - 1)! : ℝ) := by
  have hL0 := zero_lt_one.trans hL
  have hX0 := zero_lt_one.trans hX
  have hlog := Real.log_pos hX
  have h0 := hk 0
  let A := L/10 * L^t * X * factWeight (fun i => k i.succ) / ((t-1)! : ℝ)
  have ha : 0 ≤ A := by
    have hf := factWeight_pos (fun i => k i.succ)
    unfold A
    positivity
  let P := S.filter fun p : ℕ => (p : ℝ) < X
  have hs : ∀ p ∈ P, p.Prime ∧ Slot L p ∧ Real.log p ≤ Real.log X := by
    intro p hp
    obtain ⟨hps,hpx⟩ := mem_filter.mp hp
    obtain ⟨hpr,hl⟩ := hS.slot p hps
    exact ⟨hpr,hl,Real.log_le_log (by exact_mod_cast hpr.pos) hpx.le⟩
  have hb := slot_moment (k 0 - 1) (t-1) P hL0 hlog hs
  rw [Nat.sub_add_cancel h0, show k 0 - 1 + (t-1) + 1 = k 0 + t - 1 by omega] at hb
  calc
    _ ≤ A * (∑ p ∈ P, Real.log p ^ k 0 / p * (Real.log X - Real.log p)^(t-1)) := by
      rw [moment_succ hS k hX, mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast (hs p hp).1.one_lt
      have hp0 := zero_lt_one.trans hp1
      have hh := ih (X/p) ((one_lt_div hp0).mpr (mem_filter.mp hp).2)
      apply (mul_le_mul_of_nonneg_left hh (pow_nonneg (Real.log_pos hp1).le _)).trans_eq
      rw [Real.log_div hX0.ne' hp0.ne']
      unfold A
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hb ha).trans_eq
      unfold A
      unfold factWeight
      rw [pow_add, Fin.prod_univ_succ (fun i => ((k i-1)! : ℝ))]
      field_simp

theorem moment_bound (hS : Controlled L S) (hL : 1 < L)
    (hj : 1 ≤ j) (k : Counts j) (hk : ∀ i, 0 < k i) (hX : 1 < X) :
    momentSum S k X ≤
      L/10 * L^(∑ i, k i) * X * Real.log X^((∑ i, k i)-1) * factWeight k /
        (((∑ i, k i)-1)! : ℝ) := by
  induction j, hj using Nat.le_induction generalizing X with
  | base =>
    rw [Fin.sum_univ_one, factWeight, Fin.prod_univ_one, mul_div_cancel_right₀ _ (by positivity)]
    exact moment_base hS hL k (hk 0) hX
  | succ j hj ih =>
    rw [Fin.sum_univ_succ]
    exact moment_step hS hL k hk _ (degree_pos hj (fun i => hk i.succ)) hX
      (fun _ h => ih _ (fun i => hk i.succ) h)

end FixedLayers.Exclusion
