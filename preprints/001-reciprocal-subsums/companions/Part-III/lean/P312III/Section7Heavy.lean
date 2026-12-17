import P312.Results

/-! Reused (with small strengthening) from Part I P312.Scales:
choose_last and heavy_both.  The only change is that the conclusion of
heavy_both bounds the support cardinality s.toFinset.card rather than
mass s; the proof is otherwise identical, using Nat.ceil_le.mpr hm.le.
-/

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open P312
open Layers

noncomputable section

theorem choose_last_iii {R x : ℝ} (hR : 0 < R) (hRx : R ≤ x) :
    ∃ J : ℕ, 0 < J ∧ 1024*x ≤ width R J ∧ width R J ≤ 2048*x := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    (show 1 ≤ 1024*x/R from (le_div_iff₀ hR).mpr (by linarith))
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n+1,Nat.succ_pos _,((div_lt_iff₀ hR).mp hn').le,?_⟩
  rw [width,pow_succ]
  linarith [(le_div_iff₀ hR).mp hn]

theorem heavy_card_both (hf : FourierCriterion) (hc : FrequencyCover) :
    ∃ A : ℝ, 0 < A ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ h P : ℝ, PrimeRange x h P →
      ∀ s : Multiset ℕ, Bad x s → Stable x s →
        (∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ 1/h < (s.count p : ℝ)/p) →
        (s.toFinset.card : ℝ) ≤ A*h^2 := by
  obtain ⟨D₀,hD₀,hf⟩ := hf
  obtain ⟨A₀,hc⟩ := hc 1024 (by norm_num)
  let A := max A₀ 68719476736
  have hA : 68719476736 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  obtain ⟨Y,hY⟩ := hc A (le_max_left _ _)
  let K := max A D₀
  have hKA : A ≤ K := le_max_left _ _
  have hKD : D₀ ≤ K := le_max_right _ _
  obtain ⟨Z,hZ⟩ := prime_range_large K
  refine ⟨A,hA0,max Y Z,?_⟩
  intro x hx h P hr s hb hs hp
  obtain ⟨hxY,hxZ⟩ := max_le_iff.mp hx
  obtain ⟨hx1,_,hhK,hx2,hKh,hKx,hP⟩ := hZ x hxZ h P hr
  have hx0 : 0 < x := by linarith
  have hh : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  let R := A*h/128
  have hR : 536870912*h ≤ R := by
    unfold R
    linarith [mul_le_mul_of_nonneg_right hA hh0.le]
  have hR0 : 0 < R := by linarith
  have hRx : R ≤ x := by
    unfold R
    linarith [mul_le_mul_of_nonneg_right hKA hh0.le]
  have hRe : R ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  obtain ⟨J,hJ,hJx,hJx'⟩ := choose_last_iii hR0 hRx
  by_contra! hm
  have hcard : ⌈A*h^2⌉₊ ≤ s.toFinset.card :=
    Nat.ceil_le.mpr hm.le
  obtain ⟨E,hsub,hE⟩ := Finset.exists_subset_card_eq hcard
  have hm' (p : ℕ) (he : p ∈ E) := hp p (Multiset.mem_toFinset.mp (hsub he))
  have hT : A*h^2 ≤ (E.card : ℝ) := by rw [hE]; exact Nat.le_ceil _
  have hT' : 4*width R J ≤ (E.card : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hx2 hA0.le,mul_le_mul_of_nonneg_right hA hx0.le]
  have hlarge (p : ℕ) (he : p ∈ E) : 2*width R J ≤ (p : ℝ) := by
    linarith [(hm' p he).2.1,mul_le_mul_of_nonneg_right (hA.trans hKA) hx0.le]
  have hprime (p : ℕ) (he : p ∈ E) : p.Prime ∧ Real.exp (x/h) ≤ (p : ℝ) :=
    ⟨(hm' p he).1,hP.trans (hm' p he).2.1⟩
  obtain ⟨θ,plan⟩ := plan_exists (s := s) hR0 hJ hT' (by
    intro p he
    refine ⟨hlarge p he,?_⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hm' p he).1.pos
    have hmp := (div_lt_div_iff₀ hh0 hp0).mp (hm' p he).2.2
    have hhr : 2*h ≤ R := by linarith
    apply (div_le_iff₀ hR0).mpr
    linarith [mul_le_mul_of_nonneg_left hhr (Nat.cast_nonneg (α := ℝ) (s.count p))])
  have hcov : Covered E x h R J := by
    intro j hj
    exact hY x hxY h P hr E hE (fun p he => ⟨(hm' p he).1,(hm' p he).2.1⟩)
      (width R j) (le_width hR0 j) (by linarith [width_mono hR0 hj])
  have hlow := hf x R (by linarith) hRe s hb _ _ _ _ _ plan.data
  have hhigh := tail_small hx1 hh hR (hRe.trans (Real.exp_le_exp.mpr (by linarith)))
    hJ hJx (by unfold R; linarith : 128*R*h ≤ (E.card : ℝ)) hprime hlarge plan hcov
  exact (not_lt_of_ge hlow) hhigh


theorem heavy_card_both_uncond :
    ∃ A : ℝ, 0 < A ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ h P : ℝ, P312.PrimeRange x h P →
      ∀ s : Multiset ℕ, P312.Bad x s → P312.Stable x s →
        (∀ p ∈ s, p.Prime ∧ P ≤ (p : ℝ) ∧ 1/h < (s.count p : ℝ)/p) →
        (s.toFinset.card : ℝ) ≤ A*h^2 :=
  heavy_card_both P312.fourierCriterion P312.frequency_cover

end

end P312III
