module

public import FixedLayers.Domains
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.NormNum

/-!
# A finite linear program for each denominator

Aggregate projected masses at a point *before* taking absolute values. The
same point can receive contributions from different layers and injections.
The proof includes the empty projection and does not assume measurability of
a finite test. Auxiliary upper bounds on both signs give linear constraints.
-/

@[expose] public section
noncomputable section
open Finset
namespace FixedLayers

def projectedPoints (r n : ℕ) : Finset (Vec r) := by
  classical
  exact (Fintype.piFinset fun _ : Fin r => Icc 0 n).image (point n)

def visiblePoints (r n : ℕ) (θ : ℝ) : Finset (Vec r) :=
  (projectedPoints r n).filter fun y => ∑ i, y i < θ

theorem point_project_mem {m n r : ℕ} {k : Counts m}
    (hk : k ∈ gridPoints m n) (e : Fin r ↪ Fin m) :
    point n k ∘ e ∈ projectedPoints r n := by
  classical
  have h : ∀ i, k i ∈ Icc 1 n := Fintype.mem_piFinset.mp (mem_filter.mp hk).1
  exact mem_image.mpr ⟨k ∘ e, Fintype.mem_piFinset.mpr
    (fun i => mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp (h (e i))).2⟩), rfl⟩

def atomTest {r : ℕ} (y x : Vec r) : ℝ := by
  classical
  exact if x = y then 1 else 0

def projectedMass (K n : ℕ) (z : GridWeights) {r : ℕ} (y : Vec r) : ℝ :=
  gridRow K n z (atomTest y)

theorem test_as_sum {r n : ℕ} {θ : ℝ} {f : Vec r → ℝ} (hf : TestAt θ f)
    {x : Vec r} (hx : x ∈ projectedPoints r n) :
    f x = ∑ y ∈ visiblePoints r n θ, f y * atomTest y x := by
  classical
  by_cases h : ∑ i, x i < θ
  · have hx' : x ∈ visiblePoints r n θ := mem_filter.mpr ⟨hx, h⟩
    simp [atomTest, hx']
  · have hx' : x ∉ visiblePoints r n θ := fun h' => h (mem_filter.mp h').2
    simp [atomTest, hx', hf.2 x (le_of_not_gt h)]

theorem gridRow_as_sum {K n r : ℕ} {θ : ℝ} {f : Vec r → ℝ}
    (z : GridWeights) (hf : TestAt θ f) :
    gridRow K n z f =
      ∑ y ∈ visiblePoints r n θ, f y * projectedMass K n z y := by
  classical
  unfold projectedMass gridRow projects
  simp only [mul_sum]
  rw [sum_comm (s := visiblePoints r n θ)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm (s := visiblePoints r n θ)]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm (s := visiblePoints r n θ)]
  apply sum_congr rfl
  intro e _
  rw [test_as_sum hf (point_project_mem hk e), mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem gridRow_dual_iff (K n r : ℕ) (θ δ : ℝ) (z : GridWeights) :
    (∀ f : Vec r → ℝ, TestAt θ f → |gridRow K n z f| ≤ δ) ↔
      ∑ y ∈ visiblePoints r n θ, |projectedMass K n z y| ≤ δ := by
  classical
  constructor
  · intro h
    let f : Vec r → ℝ := fun y =>
      if (∑ i, y i) < θ then (if projectedMass K n z y < 0 then -1 else 1) else 0
    have hf : TestAt θ f := by
      constructor
      · intro y
        simp only [f]
        split_ifs <;> norm_num
      · intro y hy
        simp [f, not_lt_of_ge hy]
    have hh := (le_abs_self _).trans (h f hf)
    rw [gridRow_as_sum z hf] at hh
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
    intro y hy
    have ht : (∑ i, y i) < θ := (mem_filter.mp hy).2
    simp only [f, ite_eq_left ht]
    split
    · rename_i hn
      simp [abs_of_neg hn]
    · rename_i hn
      simp [abs_of_nonneg (le_of_not_gt hn)]
  · intro h f hf
    rw [gridRow_as_sum z hf]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans h)
    intro y _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf.1 _)

def LinearBudget (K n r : ℕ) (θ δ : ℝ) (z : GridWeights) : Prop :=
  ∃ b : Vec r → ℝ, (∑ y ∈ visiblePoints r n θ, b y) ≤ δ ∧
    ∀ y ∈ visiblePoints r n θ,
      -b y ≤ projectedMass K n z y ∧ projectedMass K n z y ≤ b y

theorem linearBudget_iff (K n r : ℕ) (θ δ : ℝ) (z : GridWeights) :
    LinearBudget K n r θ δ z ↔
      ∀ f : Vec r → ℝ, TestAt θ f → |gridRow K n z f| ≤ δ := by
  rw [gridRow_dual_iff]
  constructor
  · rintro ⟨b, hb, h⟩
    exact (sum_le_sum (fun y hy => abs_le.mpr (h y hy))).trans hb
  · intro h
    exact ⟨fun y => |projectedMass K n z y|, h, fun _ _ => abs_le.mp le_rfl⟩

theorem gridMass_rat {m : ℕ} (n : ℕ) (k : Counts m) :
    gridMass n k =
      ((n / ((m.factorial : ℚ) * ∏ i, (k i : ℚ)) : ℚ) : ℝ) := by
  simp [gridMass, Rat.cast_prod]

theorem point_rat {m : ℕ} (n : ℕ) (k : Counts m) (i : Fin m) :
    point n k i = ((k i / (n : ℚ) : ℚ) : ℝ) := by
  simp [point]

end FixedLayers
