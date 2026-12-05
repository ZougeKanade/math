module

public import P312.ScalesDecay
public import P312.ScalesIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! The first scale at which many primes are close supplies the covering
intervals. The preceding scale supplies decay. At scale zero a smaller
window supplies decay, and the final scale covers the remaining frequencies. -/

@[expose] public section

namespace P312.Layers

open Finset
open scoped Real Classical

noncomputable def envelope (R : ℝ) (j : ℕ) :=
  Real.exp (-(((j : ℝ)+1)*R/1048576))

private theorem envelope_cost {R h : ℝ} (hh : 1 ≤ h) (hR : 536870912*h ≤ R)
    (j : ℕ) (Q : Finset ℕ)
    (hq : (Q.card : ℝ) ≤ Real.exp (400*h*(1 + Real.log (width R j / R)))) :
    (Q.card : ℝ) * (16*envelope R j) ≤ 1/(8*2^j) := by
  have hR0 : 0 < R := by linarith
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [width, mul_div_cancel_right₀ _ hR0.ne', Real.log_pow] at hq
  refine (mul_le_mul_of_nonneg_right hq (show 0 ≤ 16*envelope R j by unfold envelope; positivity)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  have hlog : Real.log (128 * (2 : ℝ)^j) ≤ 7 + (j : ℝ) := by
    rw [show (128 : ℝ) = 2^7 by norm_num, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  unfold envelope
  rw [show ∀ u v : ℝ, u*(16*v)*(8*2^j) = 128*2^j*(u*v) from fun _ _ => by ring,
    ← Real.exp_add, ← Real.exp_log (show 0 < 128*(2:ℝ)^j by positivity),
    ← Real.exp_add, Real.exp_le_one_iff]
  have h1 := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ h*(j : ℝ) by exact mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have h2 := mul_le_mul_of_nonneg_right hR (show 0 ≤ (j : ℝ)+1 by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) j)]

/-- A finite integer cover at each dyadic scale. -/
def Covered (E : Finset ℕ) (x h R : ℝ) (J : ℕ) : Prop :=
  ∀ j ≤ J, ∃ Q : Finset ℕ,
    (Q.card : ℝ) ≤ Real.exp (400*h*(1 + Real.log (width R j / R))) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ Real.exp (3*x) →
      E.card ≤ 2*(closePrimes E t (width R j)).card →
      ∃ q ∈ Q, |t/(2*π) - (q : ℝ)| ≤ 1

theorem tail_small {E : Finset ℕ} {R x h : ℝ} {J : ℕ} {θ : ℕ → ℝ} {s : Multiset ℕ}
    (hx : 1 ≤ x) (hh : 1 ≤ h) (hR : 536870912*h ≤ R) (hRx : R ≤ Real.exp (3*x))
    (hJ : 0 < J) (hJx : 1024*x ≤ width R J)
    (hT : 128*R*h ≤ (E.card : ℝ))
    (hprime : ∀ p ∈ E, p.Prime ∧ Real.exp (x/h) ≤ (p : ℝ))
    (hp : ∀ p ∈ E, 2*width R J ≤ (p : ℝ))
    (plan : Plan R J E s θ) (hc : Covered E x h R J) :
    (∫ t in R..Real.exp (3*x), amplitude E R J θ t) < 1 := by
  have hR0 : 0 < R := by linarith
  have hw (i : ℕ) := hR0.trans_le (le_width hR0 i)
  unfold Covered at hc
  choose! Q hQ hhit using hc
  refine integral_small hx hR0 hRx J Q (envelope R) (fun _ => (Real.exp_pos _).le)
    (fun j hj => envelope_cost hh hR j _ (hQ j hj)) _ (fun _ => norm_nonneg _) ?_
  intro t ht ht'
  let meet := fun j => E.card ≤ 2*(closePrimes E t (width R j)).card
  by_cases hm : ∃ j, j ≤ J ∧ meet j
  · right
    let j := Nat.find hm
    obtain ⟨hj,hmeet⟩ : j ≤ J ∧ meet j := Nat.find_spec hm
    obtain ⟨q,hq,hnear⟩ := hhit j hj t (hR0.le.trans ht) ht' hmeet
    refine ⟨j,hj,q,hq,hnear,?_⟩
    have hprev : ∀ i < j, ¬ meet i := by
      intro i hi hi'
      exact Nat.find_min hm hi ⟨hi.le.trans hj,hi'⟩
    cases hj' : j with
    | zero =>
      have hbot := bottom_count (by linarith : 32 ≤ R) (by linarith : 0 < x)
        (by linarith : 0 < h) hT hprime ht ht'
      refine (decay hR0 hp plan (Nat.zero_le J) (by positivity : 0 ≤ R/32)
        (by simp [width]; linarith) hbot).trans ?_
      apply Real.exp_le_exp.mpr
      rw [width,pow_zero,one_mul,div_right_comm R 32 R,div_self hR0.ne']
      have he := plan.early_count 0 hJ
      push_cast at he ⊢
      linarith
    | succ i =>
      have hi : i < j := by omega
      have hmiss := (lt_of_not_ge (show ¬ E.card ≤ 2*(closePrimes E t (width R i)).card
        from hprev i hi)).le
      refine (decay hR0 hp plan (hi.le.trans hj) (hw i).le le_rfl hmiss).trans ?_
      apply Real.exp_le_exp.mpr
      rw [div_self (hw i).ne',Nat.cast_succ]
      linarith [plan.early_count i (hi.trans_le hj),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hR0.le]
  · left
    have hmiss : 2*(closePrimes E t (width R J)).card ≤ E.card :=
      (lt_of_not_ge (fun h => hm ⟨J,le_rfl,h⟩)).le
    refine (decay hR0 hp plan le_rfl (hw J).le le_rfl hmiss).trans ?_
    rw [div_self (hw J).ne',Real.exp_le_exp]
    linarith [plan.last_count]

end P312.Layers
