module

public import P312II.RankStep

/-! Proposition 5.2: the rank iteration and its final capacity consequence. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

lemma rank_iteration
    (x y T0 a0 : ℝ) (k : ℕ) (M : ℕ → ℝ) (N : ℕ)
    (hN : N = Nat.ceil (10 * L x))
    (hx : 1 ≤ x) (hL : 2 ≤ L x) (hy : 0 < y) (hylog2 : Real.log 2 < y)
    (ha0 : 20 * L x ≤ a0)
    (hT0 : (Nat.ceil (7 * (x / y)) : ℝ) ≤ T0)
    (hMpos : ∀ i ≤ k, 0 < M i)
    (hM0 : M 0 ≤ a0 / (5 * L x))
    (hnum : ∀ i ≤ k,
      (2 * L x + y / 2 + 4 * x * (iterDeg x i : ℝ) ≤
        5 * (iterDeg x i : ℝ) * x) ∧
      (Real.log 2 + 2 * L x + y / 2 + 4 * (iterDeg x i : ℝ) * L x < y) ∧
      (2 + y / 2 + 4 * (iterDeg x i : ℝ) * L x + 2 * L x ≤ (3 / 5 : ℝ) * y))
    (hratio : ∀ i < k,
      40 * (N : ℝ) * (1 + M (i + 1) / M i) < a0 ∧
      40 * (N : ℝ) *
          (Nat.ceil (7 * (iterDeg x i : ℝ) * (x / y)) : ℝ) *
          (1 + M (i + 1) / M i) < T0) :
    ∀ i ≤ k, ∀ S : TableData, Level x y T0 a0 i S →
      M i ≤ (Hd S S.P (iterDeg x i) : ℝ) := by
  classical
  have hL1 : 1 ≤ L x := by linarith
  have hLpos : 0 < L x := by linarith
  have hxgt : 1 < x := by
    by_contra hle
    replace hle : x ≤ 1 := le_of_not_gt hle
    have hxe : x = 1 := le_antisymm hle hx
    rw [hxe] at hL
    norm_num [L] at hL
  have hind : ∀ i, i ≤ k → ∀ S : TableData, Level x y T0 a0 i S →
      M i ≤ (Hd S S.P (iterDeg x i) : ℝ) := by
    intro i
    induction i with
    | zero =>
        intro hi S hS
        have hb := level_Hd_one_ge_a0_div S hS hxgt hy hL ha0 hT0
        have hle := le_trans hM0 hb
        simpa [iterDeg_zero] using hle
    | succ i ih =>
        intro hik S hS
        have hiklt : i < k := Nat.lt_of_succ_le hik
        have hbase := ih (Nat.le_of_lt hiklt)
        have hnumi := hnum i (Nat.le_of_lt hiklt)
        have hri := hratio i hiklt
        exact rank_step x y T0 a0 (M i) (M (i + 1)) i N
          (Nat.ceil (7 * (iterDeg x i : ℝ) * (x / y))) hN rfl hx hL hy hylog2
          ha0 hT0 (hMpos i (Nat.le_of_lt hiklt)) (hMpos (i + 1) hik)
          hnumi.1 hnumi.2.1 hnumi.2.2 hbase hri.1 hri.2 S hS
  intro i hi S hS
  exact hind i hi S hS

lemma rank_iteration_capacity
    (x y T0 a0 : ℝ) (k : ℕ) (M : ℕ → ℝ) (N : ℕ)
    (hN : N = Nat.ceil (10 * L x))
    (hx : 1 ≤ x) (hL : 2 ≤ L x) (hy : 0 < y) (hylog2 : Real.log 2 < y)
    (ha0 : 20 * L x ≤ a0)
    (hT0 : (Nat.ceil (7 * (x / y)) : ℝ) ≤ T0)
    (hMpos : ∀ i ≤ k, 0 < M i)
    (hM0 : M 0 ≤ a0 / (5 * L x))
    (hnum : ∀ i ≤ k,
      (2 * L x + y / 2 + 4 * x * (iterDeg x i : ℝ) ≤
        5 * (iterDeg x i : ℝ) * x) ∧
      (Real.log 2 + 2 * L x + y / 2 + 4 * (iterDeg x i : ℝ) * L x < y) ∧
      (2 + y / 2 + 4 * (iterDeg x i : ℝ) * L x + 2 * L x ≤ (3 / 5 : ℝ) * y))
    (hratio : ∀ i < k,
      40 * (N : ℝ) * (1 + M (i + 1) / M i) < a0 ∧
      40 * (N : ℝ) *
          (Nat.ceil (7 * (iterDeg x i : ℝ) * (x / y)) : ℝ) *
          (1 + M (i + 1) / M i) < T0)
    (S : TableData) (hS : Level x y T0 a0 k S) :
    M k ≤ 12 * (iterDeg x k : ℝ) * (x / y) := by
  have hk := rank_iteration x y T0 a0 k M N hN hx hL hy hylog2 ha0 hT0 hMpos hM0
    hnum hratio k le_rfl S hS
  have hdk1 : 1 ≤ iterDeg x k := iterDeg_pos (by linarith) k
  have hnumk := hnum k le_rfl
  have hbd := Hd_le_twelve_dg_of S hS.1 hx hy (iterDeg x k) hdk1
    hnumk.1 hnumk.2.1
  exact le_trans hk hbd

end
end P312II
