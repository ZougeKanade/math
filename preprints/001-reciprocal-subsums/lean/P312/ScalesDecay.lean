module

public import P312.ScalesDef
public import P312.ScalesData
public import P312.Light
import Mathlib.Tactic.Ring

/-! Pointwise bounds from one layer, and exclusion of too many near multiples
in the smaller window at the bottom scale. -/

@[expose] public section

namespace P312.Layers

open Finset
open scoped Real Classical

noncomputable def amplitude (E : Finset ℕ) (R : ℝ) (J : ℕ) (θ : ℕ → ℝ) (t : ℝ) :=
  ‖∏ a ∈ range (J+1) ×ˢ E, blockChar (θ a.1) (copies R a.1 a.2) (t/a.2)‖

theorem decay {E : Finset ℕ} {R : ℝ} {J : ℕ} {θ : ℕ → ℝ} {s : Multiset ℕ}
    (hR : 0 < R) (hp : ∀ p ∈ E, 2*width R J ≤ (p : ℝ)) (plan : Plan R J E s θ)
    {j : ℕ} (hj : j ≤ J) {δ t : ℝ} (hd : 0 ≤ δ) (hdw : δ ≤ width R j)
    (hf : 2*(closePrimes E t δ).card ≤ E.card) :
    amplitude E R J θ t ≤ Real.exp (-(θ j * (E.card : ℝ) * (δ/width R j)^2 / 256)) := by
  let z := fun i p => ‖blockChar (θ i) (copies R i p) (t/p)‖
  have lattice (i : ℕ) (hi : i ≤ J) (p : ℕ) (hm : p ∈ E) (d : ℝ) (hd : 0 ≤ d)
      (hd' : ∀ k : ℤ, d ≤ |t/(2*π) - k*(p : ℝ)|) :
      z i p ≤ Real.exp (-(θ i * (min 1 (d/width R i))^2 / 128)) := by
    have hw := hR.trans_le (le_width hR i)
    have h : 2*width R i ≤ (p : ℝ) := by linarith [hp p hm,width_mono hR hi]
    exact blockChar_lattice (plan.prob i hi).1 (plan.prob i hi).2 (by linarith)
      hw (sizes hR h).1 hd hd'
  have hz (i : ℕ) (hi : i ≤ J) (p : ℕ) (hm : p ∈ E) : z i p ≤ 1 := by
    simpa using lattice i hi p hm 0 le_rfl (fun _ => abs_nonneg _)
  have hsingle : amplitude E R J θ t ≤ ∏ p ∈ E, z j p := by
    rw [amplitude,norm_prod,prod_product]
    change (∏ i ∈ range (J+1), ∏ p ∈ E, z i p) ≤ _
    rw [← mul_prod_erase _ _ (show j ∈ range (J+1) by simp [hj])]
    refine mul_le_of_le_one_right (prod_nonneg (fun _ _ => norm_nonneg _))
      (prod_le_one₀ (fun _ _ => prod_nonneg (fun _ _ => norm_nonneg _)) ?_)
    intro i hi
    exact prod_le_one₀ (fun _ _ => norm_nonneg _)
      (hz i (Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hi))))
  let F := closePrimes E t δ
  let c := θ j * (δ/width R j)^2 / 128
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (plan.prob j hj).1 (sq_nonneg _)) (by norm_num)
  have hc' : E.card ≤ 2*(E \ F).card := by
    rw [card_sdiff_of_subset (show F ⊆ E from filter_subset _ _)]
    change 2*F.card ≤ E.card at hf
    omega
  calc
    _ ≤ ∏ p ∈ E, z j p := hsingle
    _ ≤ ∏ p ∈ E, Real.exp (if p ∈ E \ F then -c else 0) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro p hm
      split
      next h =>
        have hd' : ∀ k : ℤ, δ ≤ |t/(2*π) - k*(p : ℝ)| := by
          intro k
          by_contra! h'
          exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hm,k,h'.le⟩)
        have hl := lattice j hj p hm δ hd hd'
        rw [min_eq_right ((div_le_one (hR.trans_le (le_width hR j))).mpr hdw)] at hl
        exact hl
      next => simpa using hz j hj p hm
    _ = Real.exp (((E \ F).card : ℝ)*(-c)) := by
      have he : E.filter (fun p => p ∈ E \ F) = E \ F := by ext; simp
      rw [← Real.exp_sum, ← sum_filter, he, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hh : (E.card : ℝ) ≤ 2*((E \ F).card : ℝ) := by exact_mod_cast hc'
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hh hc
      unfold c at *
      linarith

private theorem multiple_in_window {p : ℕ} {u d : ℝ} (hu : 1 ≤ u-d)
    (h : ∃ k : ℤ, |u - k*(p : ℝ)| ≤ d) :
    ∃ q : ℕ, u-d ≤ (q : ℝ) ∧ (q : ℝ) ≤ u+d ∧ p ∣ q := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨hlo,hhi⟩ := abs_le.mp hk
  have hk0 : 0 ≤ k := by
    by_contra! hk'
    have hk'' : (k : ℝ) < 0 := by exact_mod_cast hk'
    linarith [mul_nonpos_of_nonpos_of_nonneg hk''.le (Nat.cast_nonneg (α := ℝ) p)]
  refine ⟨k.toNat*p,?_,?_,dvd_mul_left _ _⟩
  · rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hk0]
    linarith
  · rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hk0]
    linarith

theorem bottom_count {E : Finset ℕ} {R x h t : ℝ}
    (hR : 32 ≤ R) (hx : 0 < x) (hh : 0 < h)
    (hT : 128*R*h ≤ (E.card : ℝ))
    (hp : ∀ p ∈ E, p.Prime ∧ Real.exp (x/h) ≤ (p : ℝ))
    (ht : R ≤ t) (ht' : t ≤ Real.exp (3*x)) :
    2*(closePrimes E t (R/32)).card ≤ E.card := by
  let a := t/(2*π)-R/32
  let b := t/(2*π)+R/32
  have hπ := Real.two_le_pi
  have hp0 : 0 < 2*π := by linarith
  have ha : 1 ≤ a := by
    have h : R/8 ≤ t/(2*π) := (le_div_iff₀ hp0).mpr (by nlinarith [Real.pi_le_four])
    unfold a
    linarith
  have hab : a ≤ b := by unfold a b; linarith
  have hb : b ≤ Real.exp (3*x) := by
    have h : t/(2*π) ≤ t/4 := (div_le_iff₀ hp0).mpr (by nlinarith)
    unfold b
    linarith
  let Q := Icc ⌈a⌉₊ ⌊b⌋₊
  let F := fun q : ℕ => E.filter (fun p => p ∣ q)
  have hsub : closePrimes E t (R/32) ⊆ Q.biUnion F := by
    intro p hm
    obtain ⟨hp',hk⟩ := mem_filter.mp hm
    obtain ⟨q,hqa,hqb,hd⟩ := multiple_in_window ha hk
    exact mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨Nat.ceil_le.mpr hqa,Nat.le_floor hqb⟩,
      mem_filter.mpr ⟨hp',hd⟩⟩
  have hq : (Q.card : ℝ) ≤ R := by
    refine (interval_card_le ha hab).trans ?_
    unfold a b
    linarith
  have hcount : ((closePrimes E t (R/32)).card : ℝ) ≤ R*(3*h) := by
    calc
      _ ≤ ((∑ q ∈ Q, (F q).card : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _q ∈ Q, 3*h := by
        rw [Nat.cast_sum]
        refine sum_le_sum fun q hm => ?_
        obtain ⟨hqa,hqb⟩ := mem_Icc.mp hm
        have hq1 := ha.trans (Nat.ceil_le.mp hqa)
        have hq0 : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith)
        have hqe : (q : ℝ) ≤ Real.exp (3*x) :=
          (Nat.cast_le.mpr hqb).trans ((Nat.floor_le (by linarith)).trans hb)
        refine (large_prime_divisors hq0 hqe (div_pos hx hh) (F q) ?_).trans_eq ?_
        · intro p hm'
          obtain ⟨hm',hd⟩ := mem_filter.mp hm'
          exact ⟨(hp p hm').1,hd,(hp p hm').2⟩
        · field_simp
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hq (by positivity)
  exact_mod_cast (show 2*((closePrimes E t (R/32)).card : ℝ) ≤ (E.card : ℝ) by nlinarith)

end P312.Layers
