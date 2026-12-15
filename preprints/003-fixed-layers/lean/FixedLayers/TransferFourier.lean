module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A finite Fourier estimate for reflected sums

The transform uses the counting measure.  The proof derives Parseval from
the adjoint identity and Mathlib's DFT inversion, then bounds the sum of
absolute values of a convolution.  The last results remove cyclic wraparound.
-/

@[expose] public section
noncomputable section

open Finset
open scoped ComplexConjugate

namespace FixedLayers
namespace Transfer

variable {M : ℕ} [NeZero M]

/-- Circular convolution with counting measure. -/
def cyclic (f g : ZMod M → ℂ) (t : ZMod M) : ℂ :=
  ∑ x, f x * g (t - x)

/-- Reciprocity for the unnormalised DFT. -/
theorem adjoint (f g : ZMod M → ℂ) :
    ∑ k, ZMod.dft f k * conj (g k) =
      ∑ x, f x * conj (ZMod.dft g (-x)) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
  have h : conj (ZMod.stdAddChar (k * x)) = ZMod.stdAddChar (-(k * x)) :=
    (AddChar.map_neg_eq_conj ZMod.stdAddChar (k * x)).symm
  rw [mul_neg, neg_neg, h, mul_comm k x]
  ring

/-- Parseval with no primality restriction on the modulus. -/
theorem parseval (f : ZMod M → ℂ) :
    ∑ k, ‖ZMod.dft f k‖ ^ 2 = (M : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  have h := adjoint f (ZMod.dft f)
  have id (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have id' (x : ZMod M) :
      f x * conj (ZMod.dft (ZMod.dft f) (-x)) = (M : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [ZMod.dft_dft]
    simp only [neg_neg, smul_eq_mul, map_mul, map_natCast, ← id]
    ring
  simp only [id', id, ← mul_sum] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using h

theorem cyclic_dft (f g : ZMod M → ℂ) (k : ZMod M) :
    ZMod.dft (cyclic f g) k = ZMod.dft f k * ZMod.dft g k := by
  simp only [ZMod.dft_apply, smul_eq_mul, cyclic]
  rw [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, add_mul, neg_add, AddChar.map_add_eq_mul]
  ring

theorem cyclic_l2 (f g : ZMod M → ℂ) {U : ℝ}
    (hg : ∀ k, ‖ZMod.dft g k‖ ≤ U) :
    ∑ n, ‖cyclic f g n‖ ^ 2 ≤ U ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  apply (mul_le_mul_iff_right₀ hM).mp
  rw [← parseval, mul_left_comm (M : ℝ), ← parseval, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [cyclic_dft, norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hg k) 2) (sq_nonneg _)

/-- One bounded source and one uniformly Fourier-small factor. -/
theorem cyclic_l1 (f g : ZMod M → ℂ) {U : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ k, ‖ZMod.dft g k‖ ≤ U) :
    ∑ n, ‖cyclic f g n‖ ≤ (M : ℝ) * U := by
  have hu : 0 ≤ U := (norm_nonneg _).trans (hg 0)
  have hs : ∑ x, ‖f x‖ ^ 2 ≤ (M : ℝ) := by
    calc
      _ ≤ ∑ _ : ZMod M, (1 : ℝ) ^ 2 :=
        sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
      _ = _ := by simp [ZMod.card]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ (univ : Finset (ZMod M)).card * ∑ n, ‖cyclic f g n‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (M : ℝ) * (U ^ 2 * (M : ℝ)) := by
      rw [card_univ, ZMod.card]
      exact mul_le_mul_of_nonneg_left
        ((cyclic_l2 f g hg).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _)))
        (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Summation over all representatives of a cyclic group. -/
theorem sum_reps {α : Type*} [AddCommMonoid α] (f : ZMod M → α) :
    ∑ i ∈ range M, f (i : ZMod M) = ∑ x, f x := by
  refine sum_bij (fun i _ => (i : ZMod M)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
      ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val h
  · exact fun x _ => ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

/-- Extend a bounded sequence by zero above its cutoff. -/
def pad (M L : ℕ) (a : ℕ → ℂ) (x : ZMod M) : ℂ :=
  if x.val < L then a x.val else 0

theorem pad_sum {L : ℕ} (hL : L ≤ M) (a : ℕ → ℂ) (b : ZMod M → ℂ) :
    ∑ x, pad M L a x * b x = ∑ i ∈ range L, a i * b i := by
  rw [← sum_reps]
  calc
    _ = ∑ i ∈ range M, if i < L then a i * b i else 0 := by
      refine sum_congr rfl fun i hi => ?_
      simp [pad, ZMod.val_natCast_of_lt (mem_range.mp hi)]
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext i
      simp only [mem_filter, mem_range]
      omega

theorem pad_dft {L : ℕ} (hL : L ≤ M) (a : ℕ → ℂ) (k : ZMod M) :
    ZMod.dft (pad M L a) k =
      ∑ m ∈ range L, a m * ZMod.stdAddChar (-((m : ZMod M) * k)) := by
  rw [ZMod.dft_apply]
  refine Eq.trans ?_ (pad_sum hL a (fun x => ZMod.stdAddChar (-(x * k))))
  exact sum_congr rfl fun x _ => by rw [smul_eq_mul, mul_comm]

/-- A guard interval of length at least L removes all wraparound, including
the term with negative integer difference. -/
theorem pad_cyclic {L n : ℕ} (hM : 2 * L ≤ M) (hn : n < L)
    (a b : ℕ → ℂ) (hb : b 0 = 0) :
    cyclic (pad M L a) (pad M L b) n =
      ∑ i ∈ range n, a i * b (n - i) := by
  have hL : L ≤ M := by omega
  have hdiff (i : ℕ) (hi : i < L) :
      pad M L b ((n : ZMod M) - i) = b (n - i) := by
    by_cases h : i ≤ n
    · rw [← Nat.cast_sub h]
      simp [pad, ZMod.val_natCast_of_lt (show n - i < M by omega),
        show n - i < L by omega]
    · have he : (n : ZMod M) - i = ((M + n - i : ℕ) : ZMod M) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [he, Nat.sub_eq_zero_of_le (by omega : n ≤ i), hb]
      simp [pad, ZMod.val_natCast_of_lt (show M + n - i < M by omega),
        show ¬ M + n - i < L by omega]
  unfold cyclic
  rw [pad_sum hL a (fun x => pad M L b ((n : ZMod M) - x))]
  calc
    _ = ∑ i ∈ range L, a i * b (n - i) := by
      exact sum_congr rfl fun i hi => congrArg (a i * ·) (hdiff i (mem_range.mp hi))
    _ = _ := by
      symm
      apply sum_subset (range_mono hn.le)
      intro i _ hi
      rw [Nat.sub_eq_zero_of_le (by simp only [mem_range] at hi; omega), hb, mul_zero]

/-- Uniform additive estimates at a single integer modulus imply an L¹
bound on every linearly reflected sum, including arbitrary source masks. -/
theorem reflected_l1 {L : ℕ} (hM : 2 * L ≤ M) (a b : ℕ → ℂ) (hb : b 0 = 0)
    {U : ℝ} (ha : ∀ i, ‖a i‖ ≤ 1)
    (hfourier : ∀ k : ZMod M,
      ‖∑ m ∈ range L, b m * ZMod.stdAddChar (-((m : ZMod M) * k))‖ ≤ U) :
    ∑ n ∈ range L, ‖∑ i ∈ range n, a i * b (n - i)‖ ≤ (M : ℝ) * U := by
  have hL : L ≤ M := by omega
  have ha' (x : ZMod M) : ‖pad M L a x‖ ≤ 1 := by
    unfold pad
    split
    · exact ha _
    · simp
  have hb' (k : ZMod M) : ‖ZMod.dft (pad M L b) k‖ ≤ U := by
    rw [pad_dft hL]
    exact hfourier k
  calc
    _ = ∑ n ∈ range L, ‖cyclic (pad M L a) (pad M L b) n‖ := by
      refine sum_congr rfl fun n hn => ?_
      rw [pad_cyclic hM (mem_range.mp hn) a b hb]
    _ ≤ ∑ n ∈ range M, ‖cyclic (pad M L a) (pad M L b) n‖ :=
      sum_le_sum_of_subset_of_nonneg (range_mono hL) (fun _ _ _ => norm_nonneg _)
    _ = ∑ n, ‖cyclic (pad M L a) (pad M L b) n‖ :=
      sum_reps (fun n : ZMod M => ‖cyclic (pad M L a) (pad M L b) n‖)
    _ ≤ _ := cyclic_l1 _ _ ha' hb'

end Transfer
end FixedLayers

