module

public import FixedLayers.ExclusionBridge
public import FixedLayers.BernsteinBase

/-!
# Symmetric tests of one fixed factor layer

The average over all full injections avoids transporting count vectors
across an equality of dimensions. It is independent of the ordering.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace FixedLayers.Exclusion

variable {K j m n : ℕ} {I : Set ℕ} {η : ℝ}

/-- Average a multinomial basis function over all orderings of a layer. -/
def symmetricTest (order : Ordering) (k : Counts j) (m : ℕ) : ℝ :=
  if m.primeFactors.card = j then
    projects (Bernstein.bern k) (orderedCoord m (order m)) / (j.factorial : ℝ)
  else 0

theorem symmetricTest_eq_marks (order : Ordering) (k : Counts j) (m : ℕ)
    (hj : m.primeFactors.card = j) :
    symmetricTest order k m =
      (∑ a ∈ marks m.primeFactors j, Bernstein.bern k (coord m ∘ a)) / (j.factorial : ℝ) := by
  rw [symmetricTest, ite_eq_left hj, enum_marks _ (order m)]
  rfl

theorem symmetricTest_order (o p : Ordering) (k : Counts j) (m : ℕ) :
    symmetricTest o k m = symmetricTest p k m := by
  by_cases hj : m.primeFactors.card = j
  · rw [symmetricTest_eq_marks o k m hj, symmetricTest_eq_marks p k m hj]
  · simp [symmetricTest, hj]

private theorem full_simplex {d : ℕ} {x : Vec d} (hx : x ∈ simplex d)
    (h : d = j) (e : Fin j ↪ Fin d) : x ∘ e ∈ simplex j := by
  have hb := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective, by simp [h]⟩
  exact ⟨fun i => hx.1 _, ((Equiv.ofBijective e hb).sum_comp x).trans hx.2⟩

private theorem full_count {d : ℕ} (h : d = j) :
    Fintype.card (Fin j ↪ Fin d) = j.factorial := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, h, Nat.descFactorial_self]

theorem symmetricTest_unit (order : Ordering) (k : Counts j) (hm : retained K m I η) :
    symmetricTest order k m ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hj : m.primeFactors.card = j
  · rw [symmetricTest, ite_eq_left hj, projects]
    have hx := orderedCoord_mem_simplex hm.1 hm.2.2.1 (order m)
    have hp : 0 < (j.factorial : ℝ) := by positivity
    refine ⟨div_nonneg (sum_nonneg fun e _ =>
      Bernstein.bern_nonneg (fun i => ((full_simplex hx hj e).1 i).le) k) hp.le,
      (div_le_iff₀ hp).mpr ?_⟩
    calc
      _ ≤ ∑ _e : Fin j ↪ Fin m.primeFactors.card, (1 : ℝ) := by
        refine sum_le_sum fun e _ => ?_
        have hy := full_simplex hx hj e
        have hb := Bernstein.sum_bern_le (n := ∑ i, k i) (s := {k})
          (fun i => (hy.1 i).le) hy.2 (by simp)
        simpa only [sum_singleton] using hb
      _ = _ := by rw [sum_const, card_univ, full_count hj, nsmul_eq_mul, mul_one, one_mul]
  · simp [symmetricTest, hj]

theorem squarefree_card_eq_one (hs : Squarefree m) :
    m.primeFactors.card = 1 ↔ m.Prime := by
  rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero).mpr hs,
    ArithmeticFunction.cardFactors_eq_one_iff_prime]

theorem symmetricTest_one (order : Ordering) (n : ℕ) (hm : retained K m I η) :
    symmetricTest order (fun _ : Fin 1 => n) m = if m.Prime then 1 else 0 := by
  by_cases hp : m.Prime
  · have hj := (squarefree_card_eq_one hm.2.2.1).mpr hp
    rw [symmetricTest, ite_eq_left hj, ite_eq_left hp, projects]
    have hx := orderedCoord_mem_simplex hm.1 hm.2.2.1 (order m)
    have he : ∀ e : Fin 1 ↪ Fin m.primeFactors.card,
        Bernstein.bern (fun _ => n) (orderedCoord m (order m) ∘ e) = 1 := by
      intro e
      have h := (full_simplex hx hj e).2
      rw [Fin.sum_univ_one] at h
      rw [Bernstein.bern, Fin.prod_univ_one, h, one_pow, mul_one]
      rw [Finset.univ_unique, Nat.multinomial_singleton, Nat.cast_one]
    simp only [he, sum_const, card_univ, full_count hj, nsmul_eq_mul]
    norm_num
  · have hj := mt (squarefree_card_eq_one hm.2.2.1).mp hp
    simp [symmetricTest, hp, hj]

theorem symmetricTest_ones_lower (order : Ordering) (hm : retained K m I η)
    (hη : 0 ≤ η) (hj : m.primeFactors.card = j) :
    η^j ≤ symmetricTest order (fun _ : Fin j => 1) m := by
  rw [symmetricTest, ite_eq_left hj, projects]
  have hp : 0 < (j.factorial : ℝ) := by positivity
  apply (le_div_iff₀ hp).mpr
  have he := (rough_iff_min_coord m (order m) η).mp hm.2.2.2.2
  calc
    _ = ∑ _e : Fin j ↪ Fin m.primeFactors.card, η^j := by
      rw [sum_const, card_univ, full_count hj, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun e _ => ?_
      rw [Bernstein.bern]
      have hn : (1 : ℝ) ≤ (Nat.multinomial univ (fun _ : Fin j => 1) : ℝ) := by
        exact_mod_cast (Nat.multinomial_pos univ (fun _ : Fin j => 1))
      have hprod : η^j ≤ ∏ i, (orderedCoord m (order m) ∘ e) i ^ 1 := by
        calc
          _ = ∏ _i : Fin j, η := by simp
          _ ≤ _ := prod_le_prod₀ (fun _ _ => hη) (fun i _ => by
            rw [pow_one]
            exact he (e i))
      exact hprod.trans (le_mul_of_one_le_left (by exact (pow_nonneg hη _).trans hprod) hn)

end FixedLayers.Exclusion
