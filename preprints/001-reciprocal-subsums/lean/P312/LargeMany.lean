module

public import P312.LargeParam
import Mathlib.Tactic.Ring

/-! The two bounds for the part with many prime factors. In the first
range use a count over the entire dyadic interval. In the second range
keep two powers of the inverse multiplicity for dyadic summation. -/

@[expose] public section
namespace P312.Composite.LargeRow

variable {x : ℝ} {i : ℕ} (r : LargeRow x i)

include r

private theorem root_bound {v : ℝ} (hv : lam x (Y i)/10 ≤ v) :
    Real.sqrt (2*((1+2*Y i+v)/v)) / cut x (Y i) ≤ 32000*rho x (Y i) := by
  have hl := r.lpos
  have hy := r.y1
  have hy0 : 0 < Y i := by linarith
  have hv0 : 0 < v := by linarith
  have hly : lam x (Y i) ≤ Y i := by linarith [r.large,r.log8,r.lam_bounds.2]
  have h : 2*((1+2*Y i+v)/v) ≤ 256*(Y i/lam x (Y i)) := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hv0 hl]
    nlinarith [mul_le_mul_of_nonneg_left hv hy0.le,mul_le_mul_of_nonneg_right hly hv0.le]
  have hr : Real.sqrt (lam x (Y i)/Y i) ≤ 2*rho x (Y i) := by
    apply Real.sqrt_le_iff.mpr
    unfold rho
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (div_nonneg (by linarith [r.log8]) hy0.le)]
    have h4 : lam x (Y i) ≤ 4*Real.log x := by linarith [r.log8,r.lam_bounds.2]
    norm_num
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h4 hy0.le
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (show (0:ℝ) ≤ 256 by norm_num),
    show Real.sqrt 256 = 16 by rw [show (256:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hs
  refine (div_le_div_of_nonneg_right hs (show 0 ≤ cut x (Y i) by linarith [r.cut12])).trans ?_
  have he : Real.sqrt (Y i/lam x (Y i)) * (lam x (Y i)/Y i) =
      Real.sqrt (lam x (Y i)/Y i) := by
    rw [← inv_div (lam x (Y i)) (Y i),Real.sqrt_inv]
    field_simp
    rw [Real.sq_sqrt (div_pos hl hy0).le]
    field_simp
  rw [cut]
  refine le_trans (le_of_eq ?_) (show 16000*Real.sqrt (lam x (Y i)/Y i) ≤
    32000*rho x (Y i) by linarith)
  rw [← he,div_div_eq_mul_div]
  ring

theorem many_direct {u : ℕ} (hu : beta x (Y i)/(lam x (Y i))^2 < u)
    (F : Finset ℕ) (hf : ∀ n ∈ F, Rough u n ∧ n ≤ 2*2^i ∧
      cut x (Y i) ≤ n.primeFactorsList.length) :
    ratio (2^i) u * F.card ≤ (256000*rho x (Y i)) * u := by
  obtain ⟨hu1,hv⟩ := r.log_u hu
  have hp : 0 < ((2^i : ℕ) : ℝ) := by positivity
  have hc := many_rough hu1 (show 0 < 2*2^i by positivity)
    (show 0 < cut x (Y i) by linarith [r.cut12]) F hf
  rw [Nat.cast_mul (m := 2),Nat.cast_ofNat,← Y] at hc
  rw [ratio]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*(u:ℝ)/((2^i : ℕ) : ℝ))).trans ?_
  have h := mul_le_mul_of_nonneg_left (root_bound r hv) (show 0 ≤ 8*(u:ℝ) by positivity)
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  field_simp
  ring

theorem many_geometric {u : ℕ} (hu : 2*(10^6*beta x (Y i)) < (u : ℝ)) :
    4*(u:ℝ)*((10^6*beta x (Y i))/u)^⌊cut x (Y i)/3⌋₊ ≤
      (96000*rho x (Y i)*(10^6*beta x (Y i))^2) * (u:ℝ)⁻¹ := by
  let z := 10^6*beta x (Y i)
  let k := ⌊cut x (Y i)/3⌋₊
  have hb := r.bpos
  have hz : 0 < z := by unfold z; positivity
  change 2*z < (u : ℝ) at hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hc := r.cut12
  have hc0 : 0 < cut x (Y i) := by linarith
  have hk : 2 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk' : cut x (Y i)/3 < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hp : (k : ℝ)+1 ≤ 2^k := by
    exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
  have hpow : (1/2 : ℝ)^(k-2) ≤ 24000*rho x (Y i) := by
    have he : (2:ℝ)^k = 4*2^(k-2) := by
      conv_lhs => rw [← Nat.add_sub_of_le hk, pow_add]
      norm_num
    have hi : (1/2 : ℝ)^(k-2) ≤ 12/cut x (Y i) := by
      rw [one_div,inv_pow,← one_div,div_le_div_iff₀ (by positivity) hc0]
      linarith
    refine hi.trans ?_
    rw [cut]
    exact le_trans (le_of_eq (show 12/(Y i/(1000*lam x (Y i))) =
      12000*(lam x (Y i)/Y i) by rw [div_div_eq_mul_div]; ring)) (by linarith [r.rho_bounds.2])
  have hz' : z/(u : ℝ) ≤ 1/2 := (div_le_div_iff₀ hu0 (by norm_num : (0:ℝ)<2)).mpr
    (by linarith)
  change 4*(u:ℝ)*(z/u)^k ≤ 96000*rho x (Y i)*z^2*(u:ℝ)⁻¹
  have he : (z/u)^k = (z/u)^2 * (z/u)^(k-2) := by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [he,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) hz' (k-2)).trans hpow)
    (show 0 ≤ 4*(u:ℝ)*(z/u)^2 by positivity)).trans_eq ?_
  field_simp
  ring

end P312.Composite.LargeRow
