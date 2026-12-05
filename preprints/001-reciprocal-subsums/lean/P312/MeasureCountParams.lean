module

public import P312.ScalesParam
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Scalar inequalities for the dimension argument in both prime ranges.
We use M = floor(exp(x/(6h))) and the fourth moment. -/

@[expose] public section

namespace P312

private theorem poly_exp_margin (C : ℝ) :
    ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y → C * y^11 < Real.exp (y/3) := by
  refine ⟨max 1 (C * (3^12 * (Nat.factorial 12 : ℝ)) + 1), ?_⟩
  intro y hy
  obtain ⟨hy1, hy⟩ := max_le_iff.mp hy
  have hy0 : 0 < y := by linarith
  have h := Real.pow_div_factorial_le_exp (y/3) (by positivity) 12
  refine lt_of_lt_of_le ?_ h
  apply (lt_div_iff₀ (by positivity)).mpr
  rw [div_pow, lt_div_iff₀ (by positivity)]
  have h' : C * (3^12 * (Nat.factorial 12 : ℝ)) < y := by linarith only [hy]
  linarith only [mul_lt_mul_of_pos_right h' (pow_pos hy0 11)]

private theorem scale_margin {x h P C : ℝ} (hx : 1 ≤ x) (hh : 1 ≤ h)
    (hr : PrimeRange x h P) (hy : 1 ≤ x/h) (hc : 0 ≤ C)
    (he : C * (x/h)^11 < Real.exp ((x/h)/3)) :
    C * h^3 * x^4 * Real.exp (2*(x/h)/3) < P^4 := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  rcases hr with ⟨hdef, rfl⟩ | ⟨hdef, rfl⟩
  · have hl : 0 < Real.log x := by
      have hn : Real.log x ≠ 0 := by
        intro h
        rw [h, div_zero] at hdef
        linarith
      exact lt_of_le_of_ne (Real.log_nonneg hx) hn.symm
    have hy' : x/h = Real.log x := by rw [hdef]; field_simp
    have h5 : (x/h)^5 ≤ (x/h)^11 := pow_le_pow_right₀ hy (by decide)
    have hbound := mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_left h5 hc).trans_lt he) (Real.exp_pos (2*(x/h)/3))
    rw [← Real.exp_add, show (x/h)/3 + 2*(x/h)/3 = x/h by ring, hy',
      Real.exp_log hx0] at hbound
    rw [hy', hdef, scale]
    field_simp
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hbound
  · have hx' : x = h^2 := by rw [hdef, Real.sq_sqrt hx0.le]
    have hy' : x/h = h := by rw [hx']; field_simp
    have hbound := mul_lt_mul_of_pos_right he (Real.exp_pos (2*(x/h)/3))
    rw [← Real.exp_add, show (x/h)/3 + 2*(x/h)/3 = x/h by ring, hy'] at hbound
    rw [← hdef, hy']
    calc
      _ = C * h^11 * Real.exp (2*h/3) := by rw [hx']; ring
      _ < Real.exp h := hbound
      _ ≤ Real.exp h ^ 4 := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        norm_num
        linarith

/-- The fourth-moment condition holds uniformly up to H = 2Bx. -/
theorem dimension_small_eventually (B : ℝ) (hB : 1 ≤ B) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ h P : ℝ, PrimeRange x h P →
      ∀ H : ℝ, 0 ≤ H → H ≤ 2*B*x →
      96 * (⌈200*h⌉₊ : ℝ) * (⌈24*h⌉₊ : ℝ)^2 *
        ((⌊Real.exp (x/(6*h))⌋₊ : ℝ) * (H+1))^4 < P^4 := by
  let C := 96 * 201 * 25^2 * (3*B)^4
  obtain ⟨Y, hy⟩ := poly_exp_margin C
  obtain ⟨X, hx⟩ := prime_range_large (max Y 1)
  refine ⟨X, ?_⟩
  intro x hX h P hr H hH hu
  obtain ⟨hx1, _, hh, _, hxh, _, _⟩ := hx x hX h P hr
  have hh1 := (le_max_right Y 1).trans hh
  have hh0 : 0 < h := by linarith
  have hxy := (le_div_iff₀ hh0).mpr hxh
  have hmain := scale_margin hx1 hh1 hr ((le_max_right Y 1).trans hxy)
    (show 0 ≤ C by unfold C; positivity) (hy _ ((le_max_left Y 1).trans hxy))
  have hk : (⌈200*h⌉₊ : ℝ) ≤ 201*h := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 200*h by positivity)]
  have hd : (⌈24*h⌉₊ : ℝ) ≤ 25*h := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 24*h by positivity)]
  have hM := Nat.floor_le (Real.exp_pos (x/(6*h))).le
  have hH' : H+1 ≤ 3*B*x := by nlinarith
  refine lt_of_le_of_lt ?_ hmain
  have he : Real.exp (2*(x/h)/3) = Real.exp (x/(6*h)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  calc
    _ ≤ 96 * (201*h) * (25*h)^2 * (Real.exp (x/(6*h)) * (3*B*x))^4 := by gcongr
    _ = _ := by unfold C; ring

/-- With d = ceil(24h) the box has at least exp(4x) elements. -/
theorem dimension_large {x h : ℝ} (hx : 1000 ≤ x) (hh : 1 ≤ h) (hhx : h ≤ x) :
    let d := ⌈24*h⌉₊
    let M := ⌊Real.exp (x/(6*h))⌋₊
    let T := ⌊Real.exp (3*x)⌋₊
    2 * (2 * (d * (M * T)) + 1) ≤ (2*M + 1)^d := by
  intro d M T
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hd : (d : ℝ) ≤ 25*x := by
    unfold d
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 24*h by positivity)]
  have hM : (M : ℝ) ≤ Real.exp (x/6) := by
    apply (Nat.floor_le (Real.exp_pos _).le).trans
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hx0.le (by norm_num) (by linarith)
  have hT : (T : ℝ) ≤ Real.exp (3*x) := Nat.floor_le (Real.exp_pos _).le
  have hM' : Real.exp (x/(6*h)) ≤ 2*(M : ℝ)+1 := by
    unfold M
    linarith [Nat.lt_floor_add_one (Real.exp (x/(6*h))),
      Nat.cast_nonneg (α := ℝ) ⌊Real.exp (x/(6*h))⌋₊]
  have h1 : 1 ≤ Real.exp (x/6) * Real.exp (3*x) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hc : 100*x+2 ≤ Real.exp (5*x/6) := by
    nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 5*x/6 by positivity)]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ 2 * (2 * ((25*x) * (Real.exp (x/6) * Real.exp (3*x))) + 1) := by gcongr
    _ ≤ (100*x+2) * (Real.exp (x/6) * Real.exp (3*x)) := by linarith only [h1]
    _ ≤ Real.exp (5*x/6) * (Real.exp (x/6) * Real.exp (3*x)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = Real.exp (4*x) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (x/(6*h)) ^ d := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have hdl : 24*h ≤ (d : ℝ) := Nat.le_ceil _
      linarith only [mul_le_mul_of_nonneg_right hdl hx0.le]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hM' _

/-- One common integer threshold works for packing, pair deletion, and the
final exponential estimate. Rounding the packing base up to 128 simplifies
the comparison of powers. -/
theorem sample_threshold {h z s : ℝ} (hh : 1 ≤ h) (hz : 1 ≤ z)
    (hs : 0 ≤ s) (hsu : s ≤ h^2) :
    let k := ⌈200*h⌉₊
    let d := ⌈24*h⌉₊
    let V := (128*z^2)^d
    ∃ m : ℕ, 2 * V * 2^k < (m : ℝ) ∧ 2 * (m : ℝ) * 2^k ≤ (128*z)^k ∧
      ((⌊s⌋₊ : ℝ)+1) * m ≤ Real.exp (400*h*(1+Real.log z)) := by
  intro k d V
  have hh0 : 0 < h := by linarith
  have hz0 : 0 < z := by linarith
  have hk : (k : ℝ) ≤ 201*h := by
    unfold k
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 200*h by positivity)]
  have hkl : 200*h ≤ (k : ℝ) := Nat.le_ceil _
  have hd : (d : ℝ) ≤ 25*h := by
    unfold d
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 24*h by positivity)]
  have hv : 1 ≤ V := one_le_pow₀ (by nlinarith : (1 : ℝ) ≤ 128*z^2)
  have h2 : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have hprod := one_le_mul_of_one_le_of_one_le hv h2
  let m := ⌈4 * V * 2^k⌉₊
  have hml : 4 * V * 2^k ≤ (m : ℝ) := Nat.le_ceil _
  have hmu : (m : ℝ) ≤ 8 * V * 2^k := by
    have hpos : 0 ≤ 4 * V * 2^k := by positivity
    unfold m
    linarith only [Nat.ceil_lt_add_one hpos, hprod]
  have he : V = (2 : ℝ)^(7*d) * z^(2*d) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    norm_num [V]
  refine ⟨m, by linarith only [hml, hprod], ?_, ?_⟩
  · have hpow : 4 + 7*d + k + k ≤ 7*k := by
      exact_mod_cast (show (4 : ℝ) + 7*d + k + k ≤ 7*k by linarith)
    have hzpow : 2*d ≤ k := by
      exact_mod_cast (show (2 : ℝ)*d ≤ k by linarith)
    calc
      _ ≤ 2 * (8 * V * 2^k) * 2^k := by gcongr
      _ = (2 : ℝ)^(4+7*d+k+k) * z^(2*d) := by rw [he]; ring
      _ ≤ (2 : ℝ)^(7*k) * z^k := mul_le_mul
        (pow_le_pow_right₀ (by norm_num) hpow) (pow_le_pow_right₀ hz hzpow)
        (by positivity) (by positivity)
      _ = _ := by rw [pow_mul, ← mul_pow]; norm_num
  · have hc : (⌊s⌋₊ : ℝ)+1 ≤ Real.exp (2*h) := by
      nlinarith [Nat.floor_le hs, Real.quadratic_le_exp_of_nonneg
        (show 0 ≤ 2*h by positivity)]
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hl := Real.log_nonneg hz
    calc
      _ ≤ Real.exp (2*h) * (8 * V * 2^k) := mul_le_mul hc hmu (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2*h) * (2^(3+7*d+k) * z^(2*d)) := by rw [he]; ring
      _ ≤ Real.exp (2*h) * (Real.exp 1 ^ (3+7*d+k) * Real.exp (Real.log z) ^ (2*d)) := by
        rw [Real.exp_log hz0]
        gcongr
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
          Real.exp_le_exp]
        push_cast
        linarith only [hh, hk, hd, mul_le_mul_of_nonneg_right hd hl,
          mul_nonneg hh0.le hl]

/-- Uniform geometry for the split into congruence classes. -/
theorem separation_parameters {B A x h H : ℝ} (hb : 1 ≤ B)
    (ha : 1048576*B ≤ A) (hah : A ≤ h) (hx : 1 ≤ x)
    (hhx : h ≤ x) (hxh : x ≤ h^2) (hlo : A*h/128 ≤ H) (hhi : H ≤ 2*B*x) :
    let z := H/(A*h/128)
    let s := (A*h/128)/(16*z)
    1 ≤ z ∧ 1 ≤ s ∧ s ≤ h^2 ∧ Real.exp (3*x) + s ≤ Real.exp (4*x) ∧
      1 + 2*(H+1)/s ≤ 128*z^2 ∧ (2*s+1)*(4*x/(x/h)) ≤ A*h^2/(128*z) := by
  intro z s
  have ha1 : 256 ≤ A := by linarith
  have hh1 : 1 ≤ h := by linarith
  have ha0 : 0 < A := by linarith
  have hh0 : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  have hR : 0 < A*h/128 := by positivity
  have hH : 1 ≤ H := by nlinarith
  have hH0 : 0 < H := by linarith
  have hz : 1 ≤ z := (one_le_div hR).mpr hlo
  have hz0 : 0 < z := by linarith
  have hs0 : 0 < s := div_pos hR (by positivity)
  have hsz : s * (16*z) = A*h/128 := div_mul_cancel₀ _ (by positivity)
  have hRz : z * (A*h/128) = H := div_mul_cancel₀ _ hR.ne'
  have hs1 : 1 ≤ s := by
    apply (one_le_div (by positivity : 0 < 16*z)).mpr
    apply le_of_mul_le_mul_right _ hR
    have ha2 : 524288*B ≤ A^2 := by nlinarith
    have ht := mul_le_mul ha2 hxh hx0.le (sq_nonneg A)
    linarith only [hRz, hhi, ht]
  have hsu : s ≤ h^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hz hs0.le,
      mul_le_mul_of_nonneg_right hah hh0.le]
  refine ⟨hz, hs1, hsu, ?_, ?_, ?_⟩
  · have he : s ≤ Real.exp (3*x) := by
      nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3*x by positivity),
        pow_le_pow_left₀ hh0.le hhx 2]
    have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    rw [show 4*x = 3*x+x by ring, Real.exp_add]
    linarith only [he, mul_le_mul_of_nonneg_left h2 (Real.exp_pos (3*x)).le]
  · have he : 16*s*z^2 = H := by
      linarith only [congrArg (fun t : ℝ => z*t) hsz, hRz]
    rw [add_comm (1 : ℝ), ← le_sub_iff_add_le, div_le_iff₀ hs0]
    have hsz' := mul_le_mul_of_nonneg_left
      (show 1 ≤ z^2 by nlinarith) hs0.le
    linarith only [he, hsz', hH]
  · rw [show 4*x/(x/h) = 4*h by field_simp, le_div_iff₀ (by positivity)]
    have ht := mul_le_mul_of_nonneg_right (show 2*s+1 ≤ 3*s by linarith)
      (show 0 ≤ h*z by positivity)
    have he : s*(16*z)*h = A*h/128*h := congrArg (fun t : ℝ => t*h) hsz
    linarith only [ht, he, mul_pos ha0 (sq_pos_of_pos hh0)]

end P312
