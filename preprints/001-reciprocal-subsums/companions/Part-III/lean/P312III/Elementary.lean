import P312III.Defs

@[expose] public section

namespace P312III

open Finset

noncomputable section

lemma delta_pos : 0 < delta := by
  unfold delta
  norm_num

lemma theta_zero : theta 0 = 1 - 1 / 49999 := by
  unfold theta delta
  norm_num

lemma theta_zero_bounds : (0.99997999 : ℝ) < theta 0 ∧ theta 0 < 0.99998 := by
  rw [theta_zero]
  norm_num

lemma theta_pos_iff {a : ℝ} (ha : a < 1 / 2 - delta) :
    0 < theta a ↔ a < 1 / 4 - delta := by
  have hd : 0 < 1 / 2 - delta - a := by linarith [delta_pos]
  unfold theta
  rw [sub_pos, div_lt_one hd]
  constructor <;> intro h <;> linarith [delta_pos]

lemma L_pos {x : ℝ} (hx : 1 < x) : 0 < L x := by
  unfold L
  exact Real.log_pos hx

lemma eta_pos (x : ℝ) : 0 < eta x := Real.exp_pos _

lemma lam_pos {x a : ℝ} (hx : 1 < x) : 0 < lam x a := by
  unfold lam
  have hL : 0 < L x := L_pos hx
  have hxpos : 0 < x := by linarith
  positivity

lemma alpha_pos {x : ℝ} (hx : 1 < x) : 0 < alpha x := by
  unfold alpha
  positivity

lemma b0_pos {x : ℝ} (hx : 1 < x) : 0 < b0 x := by
  unfold b0
  have hL : 0 < L x := L_pos hx
  have : 0 < 3 * x / L x := by positivity
  exact Nat.ceil_pos.mpr this

lemma m2_pos {x : ℝ} (hx : 1 < x) : 0 < m2 x := by
  unfold m2
  exact Nat.ceil_pos.mpr (by linarith)

lemma N_pos {x : ℝ} (hx : 1 < x) : 0 < N x := by
  unfold N
  have hL : 0 < L x := L_pos hx
  have hx0 : 0 < x := by linarith
  have hpow : 0 < x ^ (2 - delta) := Real.rpow_pos_of_pos hx0 _
  have hceil : 0 < (⌈x ^ (2 - delta)⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr hpow
  exact Nat.ceil_pos.mpr (div_pos hceil hL)

lemma Config.hx {x : ℝ} {E : Finset ℕ} (h : Config x E) : 0 < x := h.1

lemma Config.primes {x : ℝ} {E : Finset ℕ} (h : Config x E) :
    ∀ p ∈ E, p.Prime := h.2.1

lemma Config.card_eq {x : ℝ} {E : Finset ℕ} (h : Config x E) :
    E.card = N x := h.2.2.1

lemma Config.lower {x : ℝ} {E : Finset ℕ} (h : Config x E) :
    ∀ p ∈ E, (N x : ℝ) * (L x) ^ 2 ≤ (p : ℝ) := h.2.2.2

lemma Config.nonempty {x : ℝ} {E : Finset ℕ} (h : Config x E) (hx : 1 < x) :
    E.Nonempty := by
  apply Finset.card_pos.mp
  rw [Config.card_eq h]
  exact N_pos hx

lemma Config.two_le {x : ℝ} {E : Finset ℕ} (h : Config x E) {p : ℕ} (hp : p ∈ E) :
    2 ≤ p := (Config.primes h p hp).two_le

lemma Config.pos {x : ℝ} {E : Finset ℕ} (h : Config x E) {p : ℕ} (hp : p ∈ E) :
    0 < p := by
  have := Config.two_le h hp
  omega

/-- The deterministic mass cap in Theorem 1: using the original prefix length `m`,
the sum of the caps over any retained subset of at most `m` terms is at most two. -/
lemma theorem1_cap_mass_le_two {m : ℕ} (hm : 0 < m) {S : Finset ℕ}
    (hS : S.card ≤ m) (hp : ∀ p ∈ S, 0 < p) :
    (∑ p ∈ S, ((⌊(2 : ℝ) * (p : ℝ) / (m : ℝ)⌋₊ : ℕ) : ℝ) / (p : ℝ)) ≤ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have term (p : ℕ) (hp' : p ∈ S) :
      ((⌊(2 : ℝ) * (p : ℝ) / (m : ℝ)⌋₊ : ℕ) : ℝ) / (p : ℝ) ≤ 2 / (m : ℝ) := by
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp p hp'
    have hfl : ((⌊(2 : ℝ) * (p : ℝ) / (m : ℝ)⌋₊ : ℕ) : ℝ) ≤
        (2 : ℝ) * (p : ℝ) / (m : ℝ) := Nat.floor_le (by positivity)
    calc
      _ ≤ ((2 : ℝ) * (p : ℝ) / (m : ℝ)) / (p : ℝ) :=
        div_le_div_of_nonneg_right hfl hpR.le
      _ = 2 / (m : ℝ) := by field_simp
  calc
    _ ≤ ∑ _p ∈ S, (2 / (m : ℝ)) := sum_le_sum term
    _ = (S.card : ℝ) * (2 / (m : ℝ)) := by simp
    _ ≤ (m : ℝ) * (2 / (m : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
    _ = 2 := by field_simp

/-- The threshold identity separating the informative range of `θ`. -/
lemma theta_denominator_pos {a : ℝ} (ha : a < 1 / 2 - delta) :
    0 < 1 / 2 - delta - a := by linarith [delta_pos]

lemma theta_pos_of_lt {a : ℝ} (_ha : 0 ≤ a) (hb : a < 1 / 4 - delta) :
    0 < theta a := by
  rw [theta_pos_iff (by linarith [delta_pos])]
  exact hb

end

end P312III
