module

public import P312.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! Bounds for classes of denominators can be combined without changing
the multiplicities of retained values. The classes need not be disjoint. -/

@[expose] public section

namespace P312

abbrev Band := ℝ → ℕ → ℝ → Prop

def InBand (P : Band) (x : ℝ) (s : Multiset ℕ) : Prop :=
  ∀ n ∈ s, P x n ((s.count n : ℝ) / n)

def Estimate (f : ℝ → ℝ) (P : Band) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ s, Bad x s → Stable x s →
    InBand P x s → mass s ≤ C * f x

theorem Bad.sub {x : ℝ} {s t : Multiset ℕ} (h : Bad x s) (ht : t ≤ s) : Bad x t :=
  fun ⟨u, hu, hm⟩ => h ⟨u, hu.trans ht, hm⟩

theorem Stable.sub {x : ℝ} {s t : Multiset ℕ} (h : Stable x s) (ht : t ≤ s) : Stable x t := by
  intro n hn
  obtain ⟨ha, hb, hc⟩ := h n (Multiset.mem_of_le ht hn)
  exact ⟨ha, hb, lt_of_le_of_lt (Multiset.count_le_of_le n ht) hc⟩

theorem Stable.prime_ratio_lt {x : ℝ} {s : Multiset ℕ} (h : Stable x s)
    {n : ℕ} (hn : n ∈ s) (hp : n.Prime) : (s.count n : ℝ) / n < 1 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hp.pos
  rw [div_lt_iff₀ hpos, one_mul]
  have hc := (h n hn).2.2
  rw [hp.minFac_eq] at hc
  exact_mod_cast hc

theorem Estimate.weaken {P Q : Band} {f : ℝ → ℝ} (h : Estimate f P)
    (w : ∀ x n r, Q x n r → P x n r) : Estimate f Q := by
  obtain ⟨C, hc, X, h⟩ := h
  exact ⟨C, hc, X, fun x hx s hb hs hq =>
    h x hx s hb hs (fun n hn => w x n _ (hq n hn))⟩

theorem Estimate.union {P Q : Band} {f : ℝ → ℝ}
    (hp : Estimate f P) (hq : Estimate f Q) :
    Estimate f (fun x n r => P x n r ∨ Q x n r) := by
  classical
  obtain ⟨C, hc, X, hp⟩ := hp
  obtain ⟨D, hd, Y, hq⟩ := hq
  refine ⟨C + D, add_pos hc hd, max X Y, ?_⟩
  intro x hx s hb hs hall
  let b := fun n : ℕ => P x n ((s.count n : ℝ) / n)
  have left := Multiset.filter_le b s
  have right := Multiset.filter_le (fun n => ¬ b n) s
  have h₁ := hp x ((le_max_left _ _).trans hx) _ (hb.sub left) (hs.sub left) (by
    intro n hn
    have hn' := (Multiset.mem_filter.mp hn).2
    rw [Multiset.count_filter_of_pos hn']
    exact hn')
  have h₂ := hq x ((le_max_right _ _).trans hx) _ (hb.sub right) (hs.sub right) (by
    intro n hn
    obtain ⟨hn', hn''⟩ := Multiset.mem_filter.mp hn
    rw [Multiset.count_filter_of_pos (p := fun n => ¬ b n) hn'']
    exact (hall n hn').resolve_left hn'')
  have hsum : mass (s.filter b) + mass (s.filter fun n => ¬ b n) = mass s := by
    have ha (u v : Multiset ℕ) : mass (u + v) = mass u + mass v := by simp [mass]
    rw [← ha, Multiset.filter_add_not]
  rw [← hsum, add_mul]
  exact add_le_add h₁ h₂

noncomputable def scale (x : ℝ) : ℝ := (x / Real.log x)^2

theorem le_four_scale {x : ℝ} (hx : 1 < x) : x ≤ 4 * scale x := by
  have h0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h0)
  rw [Real.log_sqrt h0.le] at h
  have hu : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have hq := pow_le_pow_left₀ hl.le hu 2
  rw [mul_pow, Real.sq_sqrt h0.le] at hq
  unfold scale
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hl 2)]
  nlinarith [mul_le_mul_of_nonneg_left hq h0.le]

theorem Estimate.lift {P : Band} (h : Estimate id P) : Estimate scale P := by
  obtain ⟨C, hc, X, h⟩ := h
  refine ⟨C * 4, by positivity, max X 2, ?_⟩
  intro x hx s hb hs hP
  have hl := (le_max_right X 2).trans hx
  rw [mul_assoc]
  exact (h x ((le_max_left _ _).trans hx) s hb hs hP).trans
    (mul_le_mul_of_nonneg_left (le_four_scale (x := x) (by linarith)) hc.le)

def CompositeBand : Band := fun _ n _ => ¬ n.Prime
def LightBand : Band := fun x p r => p.Prime ∧ r ≤ Real.log x / x
def TailLight : Band := fun x p r => p.Prime ∧ Real.exp (Real.sqrt x) ≤ p ∧ r ≤ 1 / Real.sqrt x
def HeavyA : Band := fun x p r => p.Prime ∧ scale x ≤ p ∧ Real.log x / x < r
def HeavyB : Band := fun x p r => p.Prime ∧ Real.exp (Real.sqrt x) ≤ p ∧ 1 / Real.sqrt x < r
def Middle : Band := fun x p r => p.Prime ∧ x * Real.log x < p ∧
  (p : ℝ) < Real.exp (Real.sqrt x) ∧ Real.log x / x < r

theorem middle_estimate (h : LinearBound Restricted) : Estimate id Middle := by
  obtain ⟨C, hc, X, h⟩ := h
  refine ⟨C, hc, X, ?_⟩
  intro x hx s hb hs hm
  apply h x hx s hb
  intro p hp
  obtain ⟨ha, hd, he, hf⟩ := hm p hp
  exact ⟨ha, hd, he, hf, hs.prime_ratio_lt hp ha⟩

theorem linear_restrict (h : LinearBound (fun _ _ => True)) : LinearBound Restricted := by
  obtain ⟨C, hc, X, h⟩ := h
  exact ⟨C, hc, X, fun x hx s hb _ => h x hx s hb trivial⟩

end P312
