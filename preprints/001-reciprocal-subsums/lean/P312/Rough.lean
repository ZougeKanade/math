module

public import P312.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! Elementary estimates for integers without small prime factors.
Multiplication by an arbitrary integer up to the cutoff is injective on
pairs. This gives the reciprocal bound without a sieve. -/

@[expose] public section

namespace P312
open Finset

def Rough (u n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → u < p

theorem Rough.coprime {u n j : ℕ} (h : Rough u n) (hj : 0 < j) (hj' : j ≤ u) :
    n.Coprime j := by
  apply Nat.coprime_of_dvd
  intro p hp hn hd
  exact (not_le_of_gt (h.2 p hp hn)) ((Nat.le_of_dvd hj hd).trans hj')

theorem Rough.dvd {u n d : ℕ} (h : Rough u n) (hd : d ∣ n) : Rough u d :=
  ⟨Nat.pos_of_dvd_of_pos hd h.1, fun p hp hpd => h.2 p hp (hpd.trans hd)⟩

theorem Rough.mul {u a b : ℕ} (ha : Rough u a) (hb : Rough u b) : Rough u (a*b) := by
  refine ⟨mul_pos ha.1 hb.1, ?_⟩
  intro p hp h
  exact (hp.dvd_mul.mp h).elim (ha.2 p hp) (hb.2 p hp)

noncomputable def harm (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹

private theorem harm_step (n : ℕ) : harm (n+1) = (n+1 : ℝ)⁻¹ + harm n := by
  have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  simp [harm,e]

theorem log_le_harm (n : ℕ) : Real.log (n+1 : ℝ) ≤ harm n := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    rw [harm_step, Nat.cast_succ]
    have hp : 0 < (n:ℝ)+1 := by positivity
    have hq : 0 < (n:ℝ)+1+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne',add_div,div_self hp.ne',one_div] at h
    linarith

theorem harm_le_log {n : ℕ} (hn : 0 < n) : harm n ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      simp [harm]
    have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hq : 0 < (n:ℝ)+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at h
    have eq : (n:ℝ) / ((n:ℝ)+1) - 1 = -((n:ℝ)+1)⁻¹ := by
      field_simp
      ring
    rw [eq] at h
    rw [harm_step, Nat.cast_succ]
    linarith [ih (Nat.pos_of_ne_zero hz)]

theorem rough_harm_mul {u Z : ℕ} (S : Finset ℕ)
    (hs : ∀ n ∈ S, Rough u n ∧ n ≤ Z) :
    (∑ n ∈ S, (n : ℝ)⁻¹) * harm u ≤ harm (Z*u) := by
  let T := S ×ˢ Icc 1 u
  let f := fun z : ℕ × ℕ => z.1 * z.2
  have mem (z) (hz : z ∈ T) : Rough u z.1 ∧ z.1 ≤ Z ∧ 0 < z.2 ∧ z.2 ≤ u := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    exact ⟨(hs _ h₁).1,(hs _ h₁).2,(mem_Icc.mp h₂).1,(mem_Icc.mp h₂).2⟩
  have sub : T.image f ⊆ Icc 1 (Z*u) := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hb,hc,hd⟩ := mem z hz
    exact mem_Icc.mpr ⟨mul_pos ha.1 hc,Nat.mul_le_mul hb hd⟩
  have divs (a b) (ha : a ∈ T) (hb : b ∈ T) (e : f a = f b) : a.1 ∣ b.1 := by
    obtain ⟨hr,_,_,_⟩ := mem a ha
    obtain ⟨_,_,hp,hq⟩ := mem b hb
    apply (hr.coprime hp hq).dvd_of_dvd_mul_right
    change a.1 ∣ f b
    rw [← e]
    exact dvd_mul_right _ _
  have inj : Set.InjOn f T := by
    intro a ha b hb e
    have he := Nat.dvd_antisymm (divs _ _ ha hb e) (divs _ _ hb ha e.symm)
    refine Prod.ext he (Nat.eq_of_mul_eq_mul_left (mem a ha).1.1 ?_)
    exact e.trans (congrArg (fun k => k * b.2) he.symm)
  calc
    _ = ∑ z ∈ T, ((f z : ℕ) : ℝ)⁻¹ := by
      simp only [T,f,harm,sum_product,sum_mul,mul_sum,Nat.cast_mul,mul_inv]
      exact sum_comm
    _ = ∑ n ∈ T.image f, (n : ℝ)⁻¹ := by rw [sum_image inj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem rough_harm {u Z : ℕ} (hu : 1 < u) (hZ : 0 < Z) (S : Finset ℕ)
    (hs : ∀ n ∈ S, Rough u n ∧ n ≤ Z) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ (1 + Real.log Z + Real.log u) / Real.log u := by
  have hu' : (1:ℝ) < u := by exact_mod_cast hu
  have hz' : (0:ℝ) < Z := by exact_mod_cast hZ
  have hl : Real.log (u:ℝ) ≤ harm u :=
    (Real.log_le_log (by linarith) (by linarith : (u:ℝ) ≤ u+1)).trans (log_le_harm u)
  apply (le_div_iff₀ (Real.log_pos hu')).mpr
  apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans
  have h := (rough_harm_mul S hs).trans (harm_le_log (mul_pos hZ (by omega : 0 < u)))
  rw [Nat.cast_mul,Real.log_mul hz'.ne' (by linarith : (u:ℝ) ≠ 0)] at h
  linarith

end P312
