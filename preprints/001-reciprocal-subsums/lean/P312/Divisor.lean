module

public import P312.DivisorWeight
public import P312.DivisorSplit
public import P312.DivisorParam
public import P312.DivisorWidth
import Mathlib.Tactic.Choose

/-! Large denominator groups, split by the number of prime factors.
All denominators in a group use a single interval. -/

@[expose] public section

open Finset

namespace P312

variable {D x Y β L s h a b : ℝ} {P u : ℕ} {F : Finset ℕ}

private lemma few_bound (g : DivisorGroup D x P u Y β L s h a b F)
    (hD : 0 < D) (hx : Real.exp 8 ≤ x)
    (hf : ∀ n ∈ F, (n.primeFactorsList.length : ℝ) ≤ s) :
    h * F.card ≤ (2*D+4) * Real.sqrt x * Real.exp (-3*Y/16) := by
  have p := divisor_params g hx
  have hh := g.hpos
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp only [card_empty, Nat.cast_zero, mul_zero]
    positivity
  choose! q hq using fun n hn => (g.members n hn).2.2.2
  have hab : a ≤ b := by
    obtain ⟨n, hn⟩ := hF
    exact (hq n hn).2.1.trans (hq n hn).2.2.1
  have hcard : ((F.image q).card : ℝ) ≤ D * Real.sqrt (x/h)+1 := by
    apply le_trans _ (add_le_add_left g.width 1)
    apply divisor_interval_card _ hab
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    exact ⟨(hq n hn).2.1, (hq n hn).2.2.1⟩
  apply le_trans _ (g.few_cost hD hx)
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard (Real.exp_pos (Y/16)).le)
  apply divisor_fibers
  intro t ht
  obtain ⟨l, hl, rfl⟩ := mem_image.mp ht
  apply le_trans _ (Real.exp_le_exp.mpr p.few)
  have hlog := Real.log_pos (show (1:ℝ) < u by exact_mod_cast p.one)
  apply count_short_divisors p.one (hq l hl).1 ((hq l hl).2.2.1.trans g.right) p.beta
    (p.cutoff.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right p.smaller (zero_le_one.trans p.beta)) hlog.le))
  intro n hn
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  exact ⟨(g.members n hn).2.2.1, he ▸ (hq n hn).2.2.2, hf n hn⟩

private lemma many_bound (g : DivisorGroup D x P u Y β L s h a b F)
    (hD : 0 < D) (hx : Real.exp 8 ≤ x) (hDx : D ≤ x)
    (hf : ∀ n ∈ F, s < (n.primeFactorsList.length : ℝ)) :
    h * F.card ≤ 4 * u * ((10^6 * β) / u)^⌊s/3⌋₊ := by
  have p := divisor_params g hx
  have hh := g.hpos
  have hu : 0 < (u : ℝ) := by exact_mod_cast g.upos
  have hp : 0 < (P : ℝ) := by exact_mod_cast g.ppos
  have hb : 0 < β := by linarith [p.beta]
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp only [card_empty, Nat.cast_zero, mul_zero]
    positivity
  let k := ⌊s/3⌋₊
  have hk : (k : ℝ) ≤ s/3 := Nat.floor_le
    (div_nonneg ((Nat.cast_nonneg _).trans p.smaller) (by norm_num))
  have split (n : ℕ) (hn : n ∈ F) :=
    split_factors (k := k) (g.members n hn).2.2.1
      (by exact_mod_cast (show 3*(k : ℝ) < n.primeFactorsList.length by linarith [hf n hn]))
  choose! r d hd using split
  choose! q hq using fun n hn => (g.members n hn).2.2.2
  have range_d (n : ℕ) (hn : n ∈ F) :
      1 ≤ (d n : ℝ) ∧ (d n : ℝ) ≤ 2 * P / (u : ℝ)^k := by
    obtain ⟨he,_,_,hr,_⟩ := hd n hn
    have hpos := (g.members n hn).2.2.1.1
    have hdpos : 0 < d n := Nat.pos_of_dvd_of_pos ⟨r n, by rw [mul_comm, he]⟩ hpos
    refine ⟨by exact_mod_cast hdpos, (le_div_iff₀ (by positivity)).mpr ?_⟩
    have h : d n * u^k ≤ 2*P := by
      rw [mul_comm]
      exact ((Nat.mul_le_mul_right _ hr).trans_eq he).trans (g.members n hn).2.1.le
    exact_mod_cast h
  have hcard : ((F.image d).card : ℝ) ≤ 2*P/(u : ℝ)^k := by
    have hab : 1 ≤ 2*P/(u : ℝ)^k := by
      obtain ⟨n, hn⟩ := hF
      exact (range_d n hn).1.trans (range_d n hn).2
    have hc := divisor_interval_card (F.image d) hab (by
      intro t ht
      obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
      exact range_d n hn)
    linarith
  have hdq (n : ℕ) (hn : n ∈ F) : a ≤ q n ∧ (q n : ℝ) ≤ b ∧ d n ∣ q n := by
    obtain ⟨_,hl,hr,hdiv⟩ := hq n hn
    exact ⟨hl,hr,dvd_trans ⟨r n, by rw [mul_comm, (hd n hn).1]⟩ hdiv⟩
  have hc : (F.card : ℝ) ≤ (F.image d).card * (10^6 * β)^k := by
    apply divisor_fibers
    intro t ht
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ht
    have hw : b-a < d l := by
      apply g.short hD hx hDx
      apply (Nat.pow_le_pow_left (g.members l hl).1 2).trans
      apply (congrArg (fun v : ℕ => v^2) (hd l hl).1.symm).le.trans
      rw [mul_pow, pow_succ' _ 2]
      exact Nat.mul_le_mul_right _ (hd l hl).2.2.2.2
    let A := F.filter (fun n => d n = d l)
    have hinj : Set.InjOn r A := by
      intro n hn m hm he
      obtain ⟨hn,hn'⟩ := mem_filter.mp hn
      obtain ⟨hm,hm'⟩ := mem_filter.mp hm
      rw [← (hd n hn).1, ← (hd m hm).1, he, hn', hm']
    change (A.card : ℝ) ≤ _
    rw [← card_image_of_injOn hinj]
    have he : Real.exp ((k : ℝ) * (Real.log (10^5 * β) + 1)) ≤ (10^6 * β)^k := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le p.many k
    apply le_trans _ he
    apply count_short_divisors p.one (hq l hl).1 ((hq l hl).2.2.1.trans g.right) p.beta p.cutoff
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    obtain ⟨hn, hn'⟩ := mem_filter.mp hn
    have heq := divisor_unique hw (show a ≤ q n ∧ (q n : ℝ) ≤ b ∧ d l ∣ q n by
      rw [← hn']; exact hdq n hn) (hdq l hl)
    obtain ⟨he,hr,hk',_⟩ := hd n hn
    refine ⟨hr, ?_, by rw [hk']⟩
    rw [← heq]
    exact dvd_trans ⟨d n, he.symm⟩ (hq n hn).2.2.2
  apply (mul_le_mul_of_nonneg_left (hc.trans
    (mul_le_mul_of_nonneg_right hcard (by positivity))) hh.le).trans_eq
  rw [g.h_eq, div_pow]
  unfold k
  field_simp
  ring

theorem divisorEstimate : DivisorEstimate := by
  intro D hD
  refine ⟨2*D+4, max D (Real.exp 8), by positivity, ?_⟩
  intro x hx P u Y β L s h a b F g
  obtain ⟨hDx,hx⟩ := max_le_iff.mp hx
  exact ⟨few_bound g hD hx, many_bound g hD hx hDx⟩

end P312
