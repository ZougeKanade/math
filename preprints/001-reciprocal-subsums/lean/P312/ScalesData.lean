module

public import P312.FourierDef
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! A finite family of scales. We use a prescribed contribution to twice the
mean on every scale except the last, which receives the entire remainder. -/

@[expose] public section

namespace P312.Layers

open Finset

noncomputable def width (R : ℝ) (j : ℕ) := (2 : ℝ)^j * R

noncomputable def copies (R : ℝ) (j p : ℕ) := ⌊(p : ℝ) / width R j⌋₊

theorem width_mono {R : ℝ} (hR : 0 < R) : Monotone (width R) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hR.le

theorem le_width {R : ℝ} (hR : 0 < R) (j : ℕ) : R ≤ width R j := by
  simpa [width] using width_mono hR (Nat.zero_le j)

theorem sizes {R : ℝ} {p j : ℕ} (hR : 0 < R) (hp : 2*width R j ≤ p) :
    (p : ℝ) ≤ 2*width R j*(copies R j p : ℝ) ∧
    1/(2*width R j) ≤ (copies R j p : ℝ)/p ∧ (copies R j p : ℝ)/p ≤ 1/width R j := by
  have hw := hR.trans_le (le_width hR j)
  have hp0 : (0 : ℝ) < p := by linarith
  have hlo := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one ((p : ℝ)/width R j))
  have hup := (le_div_iff₀ hw).mp (Nat.floor_le (show 0 ≤ (p : ℝ)/width R j by positivity))
  unfold copies
  exact ⟨by linarith,(div_le_div_iff₀ (by positivity) hp0).mpr (by linarith),
    (div_le_div_iff₀ hp0 hw).mpr (by linarith)⟩

private theorem geom (k : ℕ) :
    (∑ j ∈ range k, 1/(2 : ℝ)^j) = 2 - 2/2^k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring

private noncomputable def early (j : ℕ) : ℝ := (j+1)/(4*2^j)

private theorem early_sum (k : ℕ) :
    (∑ j ∈ range k, early j) = 1 - ((k : ℝ)+2)/(2*2^k) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ, ih, early, Nat.cast_succ, pow_succ]; ring

private noncomputable def weight (J j : ℕ) : ℝ :=
  if j < J then early j else 2 - ∑ i ∈ range J, early i

private theorem weight_last (J : ℕ) : 1 ≤ weight J J := by
  rw [weight, ite_eq_right (lt_irrefl _), early_sum]
  linarith [show 0 ≤ ((J : ℝ)+2)/(2*2^J) by positivity]

private theorem weight_sum (J : ℕ) : (∑ j ∈ range (J+1), weight J j) = 2 := by
  rw [sum_range_succ, sum_congr (g := early) rfl
    (fun j hj => show weight J j = early j from ite_eq_left (mem_range.mp hj)),
    weight, ite_eq_right (lt_irrefl _)]
  ring

private theorem weight_nonneg (J j : ℕ) : 0 ≤ weight J j := by
  by_cases h : j < J
  · rw [weight, ite_eq_left h, early]
    positivity
  · rw [weight, ite_eq_right h]
    have h' := weight_last J
    rw [weight, ite_eq_right (lt_irrefl _)] at h'
    linarith

private theorem weight_le {J j : ℕ} (hj : j ≤ J) : weight J j ≤ 2 := by
  rw [← weight_sum J]
  exact single_le_sum (fun i _ => weight_nonneg J i) (mem_range.mpr (Nat.lt_succ_of_le hj))

private theorem reserve {s : Multiset ℕ} {R : ℝ} (hR : 0 < R)
    (E : Finset ℕ) (J : ℕ) (hs : ∀ p ∈ E, 2*(p : ℝ)/R ≤ s.count p) :
    (∑ a ∈ range (J+1) ×ˢ E, Multiset.replicate (copies R a.1 a.2) a.2) ≤ s := by
  refine Multiset.le_iff_count.mpr fun p => ?_
  change Multiset.count p (((range (J+1) ×ˢ E).val).map
    (fun a : ℕ × ℕ => Multiset.replicate (copies R a.1 a.2) a.2)).sum ≤ _
  rw [Multiset.count_sum]
  change (∑ a ∈ range (J+1) ×ˢ E,
    Multiset.count p (Multiset.replicate (copies R a.1 a.2) a.2)) ≤ _
  rw [sum_product]
  by_cases hp : p ∈ E
  · simp only [Multiset.count_replicate, sum_ite_eq', ite_eq_left hp]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ j ∈ range (J+1), ((p : ℝ)/R)*(1/2^j) := by
        refine sum_le_sum fun j _ => ?_
        have hw := hR.trans_le (le_width hR j)
        exact (Nat.floor_le (show 0 ≤ (p : ℝ)/width R j by positivity)).trans_eq
          (by unfold width; ring)
      _ ≤ 2*(p : ℝ)/R := by
        rw [← mul_sum, geom]
        have h := mul_le_mul_of_nonneg_left
          (show 2 - 2/(2:ℝ)^(J+1) ≤ 2 by exact sub_le_self _ (by positivity))
          (show 0 ≤ (p : ℝ)/R by positivity)
        exact h.trans_eq (by ring)
      _ ≤ _ := hs p hp
  · simp [Multiset.count_replicate,hp]

/-- The lower bounds on the activated counts will control the Fourier tails. -/
structure Plan (R : ℝ) (J : ℕ) (E : Finset ℕ) (s : Multiset ℕ) (θ : ℕ → ℝ) : Prop where
  data : BlockData (range (J+1) ×ˢ E) Prod.snd (fun a => copies R a.1 a.2)
    (fun a => θ a.1) s R
  prob : ∀ j ≤ J, 0 ≤ θ j ∧ θ j ≤ 1
  early_count : ∀ j < J, ((j : ℝ)+1)*R/4 ≤ θ j * (E.card : ℝ)
  last_count : width R J ≤ θ J * (E.card : ℝ)

/-- Choose the activation probabilities, and check all the hypotheses for
the Fourier criterion, including the supply of copies and the second moment. -/
theorem plan_exists {s : Multiset ℕ} {R : ℝ} {J : ℕ} {E : Finset ℕ}
    (hR : 0 < R) (hJ : 0 < J) (hT : 4*width R J ≤ (E.card : ℝ))
    (hp : ∀ p ∈ E, 2*width R J ≤ (p : ℝ) ∧ 2*(p : ℝ)/R ≤ s.count p) :
    ∃ θ, Plan R J E s θ := by
  let v := fun j p => (copies R j p : ℝ)/p
  let S := fun j => ∑ p ∈ E, v j p
  let θ := fun j => weight J j / S j
  have hw (j : ℕ) := hR.trans_le (le_width hR j)
  have hp' (j : ℕ) (hj : j ≤ J) (p : ℕ) (hm : p ∈ E) : 2*width R j ≤ (p : ℝ) :=
    (mul_le_mul_of_nonneg_left (width_mono hR hj) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (hp p hm).1
  have hS (j : ℕ) (hj : j ≤ J) : 2 ≤ S j ∧ S j ≤ (E.card : ℝ)*(1/width R j) := by
    have h0 := hw j
    constructor
    · calc
        _ ≤ (E.card : ℝ)*(1/(2*width R j)) := by
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          linarith [width_mono hR hj]
        _ ≤ _ := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum fun p hm => (sizes hR (hp' j hj p hm)).2.1
    · rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun p hm => (sizes hR (hp' j hj p hm)).2.2
  have hS0 (j : ℕ) (hj : j ≤ J) : 0 < S j := by linarith [(hS j hj).1]
  have hprob (j : ℕ) (hj : j ≤ J) : 0 ≤ θ j ∧ θ j ≤ 1 :=
    ⟨div_nonneg (weight_nonneg _ _) (hS0 j hj).le,
      (div_le_one (hS0 j hj)).mpr ((weight_le hj).trans (hS j hj).1)⟩
  have hmean (j : ℕ) (hj : j ≤ J) : (∑ p ∈ E, θ j * v j p) = weight J j := by
    rw [← mul_sum]
    exact div_mul_cancel₀ _ (hS0 j hj).ne'
  have hcount (j : ℕ) (hj : j ≤ J) : weight J j * width R j ≤ θ j * (E.card : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hS j hj).2 (hprob j hj).1
    rw [show θ j * S j = weight J j from div_mul_cancel₀ _ (hS0 j hj).ne',
      ← mul_assoc, ← mul_div_assoc, le_div_iff₀ (hw j)] at h
    simpa using h
  refine ⟨θ,?_,hprob,?_,?_⟩
  · refine ⟨reserve hR E J (fun p hm => (hp p hm).2),?_,?_,?_,?_,?_⟩
    · intro a ha
      have ha' := mem_product.mp ha
      change 0 < a.2
      exact_mod_cast (show (0 : ℝ) < a.2 by linarith [(hp a.2 ha'.2).1,hw J])
    · intro a ha
      exact hprob a.1 (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp ha).1))
    · intro a ha
      obtain ⟨hj,hm⟩ := mem_product.mp ha
      have h := hp' a.1 (Nat.le_of_lt_succ (mem_range.mp hj)) a.2 hm
      exact (sizes hR h).2.2.trans (one_div_le_one_div_of_le hR (le_width hR _))
    · rw [sum_product]
      exact (sum_congr rfl (fun j hj => hmean j (Nat.le_of_lt_succ (mem_range.mp hj)))).trans
        (weight_sum J)
    · rw [sum_product]
      change 1/(32*R) ≤ ∑ j ∈ range (J+1), ∑ p ∈ E, θ j * v j p ^ 2
      refine le_trans ?_ (single_le_sum (fun j hj => sum_nonneg fun p _ =>
        mul_nonneg (hprob j (Nat.le_of_lt_succ (mem_range.mp hj))).1 (sq_nonneg _))
        (show 0 ∈ range (J+1) by simp))
      calc
        _ ≤ (∑ p ∈ E, θ 0 * v 0 p)*(1/(2*R)) := by
          rw [hmean 0 (Nat.zero_le _), weight, ite_eq_left hJ, early]
          norm_num
          field_simp
          linarith
        _ ≤ _ := by
          rw [sum_mul]
          refine sum_le_sum fun p hm => ?_
          have h : 1/(2*R) ≤ v 0 p := by
            simpa [width,v] using (sizes hR (hp' 0 (Nat.zero_le _) p hm)).2.1
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left h
            (mul_nonneg (hprob 0 (Nat.zero_le _)).1 (le_trans (by positivity) h))
  · intro j hj
    refine le_trans (le_of_eq ?_) (hcount j hj.le)
    rw [weight, ite_eq_left hj, early, width]
    field_simp
  · exact le_trans (by simpa using mul_le_mul_of_nonneg_right (weight_last J) (hw J).le)
      (hcount J le_rfl)

end P312.Layers
