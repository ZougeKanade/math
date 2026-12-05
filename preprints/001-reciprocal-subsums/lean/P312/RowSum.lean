module

public import P312.Small
public import P312.Telescope

/-! The number of low rows is logarithmic. The high rows are controlled
by two telescoping sums. Rows beyond the support can be assigned zero. -/

@[expose] public section
namespace P312.Composite
open Finset
noncomputable section

def highCost (x : ℝ) (i : ℕ) : ℝ :=
  x / Y i / (lam x (Y i))^2 + x / Y i * Real.sqrt (Real.log x / Y i)

def RowBound (D x : ℝ) (i : ℕ) (b : ℝ) : Prop :=
  ∃ cost : ℕ → ℝ, (∀ j : ℕ, j ≤ i → 0 ≤ cost j ∧
    ∀ F : Finset ℕ, Group D x (2^i) (2^j) F → ratio (2^i) (2^j) * F.card ≤ cost j) ∧
    (∑ j ∈ range (i+1), cost j) ≤ b

def HighRows : Prop := ∀ D : ℝ, 0 < D → ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X ≤ x →
  ∀ i : ℕ, 10^6 * Real.log x < Y i → Y i ≤ x + Real.log 2 →
    RowBound D x i (C * highCost x i)

private theorem out_of_range {D x : ℝ} {i : ℕ} (h : x + Real.log 2 < Y i) :
    RowBound D x i 0 := by
  refine ⟨fun _ => 0,fun j _ => ⟨le_rfl,?_⟩,by simp⟩
  intro F hg
  have hl := Real.log_lt_log (by positivity) hg.small
  rw [Real.log_exp] at hl
  unfold Y at h
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  linarith

private theorem height_Y {x : ℝ} (hx : 0 ≤ x) {i : ℕ} (hi : i ∈ range (height x)) :
    Y i ≤ x + Real.log 2 := by
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  have hf := (Nat.le_floor_iff (div_nonneg hx log2pos.le)).mp h
  rw [Y_eq,add_mul,one_mul]
  exact add_le_add ((le_div_iff₀ log2pos).mp hf) le_rfl

private theorem low_count {x : ℝ} (hl : 0 < Real.log x) (A : Finset ℕ)
    (ha : ∀ i ∈ A, Y i ≤ 10^6 * Real.log x) :
    (A.card : ℝ) ≤ (10^6 / Real.log 2) * Real.log x := by
  have hp := log2pos
  let z := (10^6 / Real.log 2) * Real.log x
  have hsub : A ⊆ range ⌊z⌋₊ := by
    intro i hi
    have h := ha i hi
    rw [Y_eq] at h
    apply mem_range.mpr
    apply Nat.le_floor
    push_cast
    unfold z
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hp).mpr h
  have h := card_le_card hsub
  rw [card_range] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem budget_of_rows (hh : HighRows) : Budget := by
  classical
  intro D hd
  obtain ⟨A,X,ha,low⟩ := small_rows D hd
  obtain ⟨B,Z,hb,high⟩ := hh D hd
  obtain ⟨C,W,hc,tel⟩ := telescope
  have hp := log2pos
  let M := (10:ℝ)^6 / Real.log 2
  refine ⟨M*A+B*C,max 2 (max X (max Z W)),by unfold M; positivity,?_⟩
  intro x hx
  simp only [max_le_iff] at hx
  obtain ⟨hx₂,hX,hZ,hW⟩ := hx
  have hx : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  let p := fun i => Y i ≤ 10^6 * Real.log x
  let q := fun i => Y i ≤ x + Real.log 2
  let b := fun i => if p i then A*x/Real.log x else if q i then B * highCost x i else 0
  have hr (i) : RowBound D x i (b i) := by
    unfold b
    split
    · next h => exact low x hX i h
    · next h =>
        split
        · next h' => exact high x hZ i (lt_of_not_ge h) h'
        · next h' => exact out_of_range (lt_of_not_ge h')
  unfold RowBound at hr
  choose cost hc' hs using hr
  refine ⟨cost,hc', (sum_le_sum (fun i _ => hs i)).trans ?_⟩
  let R := range (height x)
  have hlow : (∑ i ∈ R.filter p, b i) ≤ M*A*x := by
    have he : (∑ i ∈ R.filter p, b i) = ((R.filter p).card : ℝ) * (A*x/Real.log x) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => ite_eq_left (mem_filter.mp hi).2
    rw [he]
    have hc₁ := low_count hl (R.filter p) (fun _ hi => (mem_filter.mp hi).2)
    exact (mul_le_mul_of_nonneg_right hc₁ (by positivity : 0 ≤ A*x/Real.log x)).trans_eq
      (by unfold M; field_simp)
  have hhigh : (∑ i ∈ R.filter (fun i => ¬ p i), b i) ≤ B*C*x := by
    have ht (i) (hi : i ∈ R.filter (fun i => ¬ p i)) :
        10^6 * Real.log x < Y i ∧ Y i ≤ x + Real.log 2 :=
      ⟨lt_of_not_ge (mem_filter.mp hi).2,height_Y hx.le (mem_filter.mp hi).1⟩
    have he : (∑ i ∈ R.filter (fun i => ¬ p i), b i) =
        B * ∑ i ∈ R.filter (fun i => ¬ p i), highCost x i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      exact (ite_eq_right (mem_filter.mp hi).2).trans (ite_eq_left (show q i from (ht i hi).2))
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (tel x hW _ ht) hb.le
  rw [← sum_filter_add_sum_filter_not R p,add_mul]
  exact add_le_add hlow hhigh

end
end P312.Composite
