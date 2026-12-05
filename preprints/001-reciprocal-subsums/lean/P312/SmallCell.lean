module

public import P312.GroupDef
public import P312.RoughCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pointwise costs for the small-Y rows of compressed composite denominators. -/

@[expose] public section

namespace P312.Composite
open Finset

theorem short_unique {a b : ℝ} {d q r : ℕ} (hw : b-a < d)
    (hq : a ≤ q) (hq' : (q:ℝ) ≤ b) (hr : a ≤ r) (hr' : (r:ℝ) ≤ b)
    (hdq : d ∣ q) (hdr : d ∣ r) : q = r := by
  have h (u v : ℕ) (hu : a ≤ u) (hv : (v : ℝ) ≤ b) (hdu : d ∣ u)
      (hdv : d ∣ v) : v ≤ u := by
    by_contra! hl
    have hn := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hdv hdu)
    have he : d + u ≤ v := by omega
    have he' : (d : ℝ) + u ≤ v := by exact_mod_cast he
    linarith
  exact le_antisymm (h r q hr hq' hdr hdq) (h q r hq hr' hdq hdr)

/-- A rough count uniform for log Z at most a fixed multiple of log x. -/
def SmallRough (U : ℝ) : Prop :=
  ∀ (L Z : ℝ) (u : ℕ), 1 ≤ L → 0 ≤ Z → Real.log Z ≤ 10^6 * L →
    U ≤ u → 1 < u → L/2 ≤ Real.log u →
    ∀ S : Finset ℕ, (∀ n ∈ S, Rough u n ∧ n ≠ 1 ∧ (n : ℝ) ≤ Z) →
      (S.card : ℝ) ≤ 20000000 * Z / L

theorem small_rough_exists : ∃ U : ℝ, 2 ≤ U ∧ SmallRough U := by
  obtain ⟨U, hU⟩ := rough_count
  refine ⟨max 2 U, le_max_left _ _, ?_⟩
  intro L Z u hL hZ hl hu hu1 hlu S hs
  have hL0 : 0 < L := by linarith
  have hv : 0 < Real.log u := by linarith
  by_cases he : S.Nonempty
  · obtain ⟨n, hn⟩ := he
    have hz : 0 < ⌊Z⌋₊ := (hs n hn).1.1.trans_le (Nat.le_floor (hs n hn).2.2)
    have hz' : (0 : ℝ) < ⌊Z⌋₊ := by exact_mod_cast hz
    have hb := hU u ⌊Z⌋₊ ((le_max_right _ _).trans hu) hu1 hz S
      (fun a ha => ⟨(hs a ha).1, (hs a ha).2.1, Nat.le_floor (hs a ha).2.2⟩)
    have h₁ : 3 * (⌊Z⌋₊ : ℝ) / Real.log u ≤ 6 * Z / L := by
      rw [div_le_div_iff₀ hv hL0]
      nlinarith [Nat.floor_le hZ, mul_le_mul_of_nonneg_left hlu hZ]
    have h₂ : (1 + Real.log (⌊Z⌋₊ : ℝ) + Real.log u) / Real.log u ≤ 3000000 := by
      apply (div_le_iff₀ hv).mpr
      linarith [Real.log_le_log hz' (Nat.floor_le hZ)]
    calc
      _ ≤ _ := hb
      _ ≤ 3 * (⌊Z⌋₊ : ℝ) / Real.log u * 3000000 :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ 6 * Z / L * 3000000 := mul_le_mul_of_nonneg_right h₁ (by norm_num)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hL0.le
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    positivity

variable {D x : ℝ} {P u : ℕ} {F : Finset ℕ}

/-- The elementary cardinality estimate needs no roughness or interval. -/
theorem group_trivial (g : Group D x P u F) :
    ratio P u * F.card ≤ 4 * (u : ℝ) := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast g.pp
  have hs : F ⊆ range (2*P) := fun n hn => mem_range.mpr (g.members n hn).2.1
  have hc : (F.card : ℝ) ≤ 2 * P := by
    exact_mod_cast (card_le_card hs).trans_eq (card_range _)
  unfold ratio
  calc
    _ ≤ (2 * (u : ℝ) / P) * (2 * P) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by field_simp; ring

/-- The intermediate u range gains a factor of log x by rough counting. -/
theorem group_rough (g : Group D x P u F) {U : ℝ} (hU : SmallRough U)
    (hL : 1 ≤ Real.log x) (hY : Real.log (2 * (P : ℝ)) ≤ 10^6 * Real.log x)
    (hu : U ≤ u) (hu1 : 1 < u) (hv : Real.log x / 2 ≤ Real.log u) :
    ratio P u * F.card ≤ 80000000 * (u : ℝ) / Real.log x := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast g.pp
  have hc := hU (Real.log x) (2*P) u hL (by positivity) hY hu hu1 hv F (by
    intro n hn
    obtain ⟨_, hb, hr, _, hn2⟩ := g.members n hn
    exact ⟨hr, by omega, by exact_mod_cast hb.le⟩)
  unfold ratio
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*(u:ℝ)/P)).trans_eq ?_
  field_simp
  ring

private def tail (n : ℕ) := n / n.minFac

private theorem tail_mul (n : ℕ) : n.minFac * tail n = n :=
  Nat.mul_div_cancel' (Nat.minFac_dvd n)

private theorem tail_data (g : Group D x P u F) (n : ℕ) (hn : n ∈ F) :
    Rough u (tail n) ∧ tail n ≠ 1 ∧ (tail n : ℝ) ≤ 2*P/(u : ℝ) ∧
    P ≤ (tail n)^2 ∧ n.minFac.Prime ∧ u < n.minFac := by
  obtain ⟨hP, hb, hr, hnp, hn2⟩ := g.members n hn
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hpu := hr.2 _ hp (Nat.minFac_dvd n)
  have hd : tail n ∣ n := ⟨n.minFac, by rw [mul_comm, tail_mul]⟩
  have hle : n.minFac ≤ tail n := Nat.minFac_le_div hr.1 hnp
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast g.up
  refine ⟨hr.dvd hd, by have := hp.two_le; omega, ?_, ?_, hp, hpu⟩
  · apply (le_div_iff₀ hu0).mpr
    have h := Nat.mul_le_mul_right (tail n) hpu.le
    rw [tail_mul] at h
    rw [mul_comm]
    exact_mod_cast h.trans hb.le
  · rw [sq]
    exact hP.trans ((tail_mul n).symm.le.trans (Nat.mul_le_mul_right _ hle))

private theorem short_interval (g : Group D x P u F) (hx : 0 < x)
    (hu : (4+D^2)*x < (u : ℝ)) :
    ratio P u * x ≤ 1 ∧ (D * Real.sqrt (x/ratio P u))^2 < (P : ℝ) := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast g.pp
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast g.up
  have ht : 4*x < (u : ℝ) := by nlinarith [mul_nonneg (sq_nonneg D) hx.le]
  have hr : 0 < ratio P u := by unfold ratio; positivity
  constructor
  · rw [ratio, div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith [g.square, mul_lt_mul_of_pos_left ht hu0]
  · rw [mul_pow, Real.sq_sqrt (div_nonneg hx.le hr.le), ← mul_div_assoc, div_lt_iff₀ hr,
      ratio, mul_div_cancel₀ _ hp.ne']
    linarith

private theorem tail_fiber (g : Group D x P u F) {a b : ℝ}
    (hb : b ≤ Real.exp (3*x)) (hw : (b-a)^2 < (P : ℝ))
    (hh : ∀ n ∈ F, Hits a b n) (hv : 0 < Real.log (u : ℝ))
    (d : ℕ) (hd : d ∈ F.image tail) :
    ((F.filter fun n => tail n = d).card : ℝ) ≤ 3*x/Real.log u := by
  let S := F.filter fun n => tail n = d
  obtain ⟨n, hn, he⟩ := mem_image.mp hd
  obtain ⟨q, hq, hlo, hhi, hdiv⟩ := hh n hn
  have hdq : d ∣ q := dvd_trans ⟨n.minFac, by rw [← he, mul_comm, tail_mul]⟩ hdiv
  have hw' : b-a < (d : ℝ) := by
    have h : (P : ℝ) ≤ (d : ℝ)^2 := by
      rw [← he]
      exact_mod_cast (tail_data g n hn).2.2.2.1
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have eq (m) (hm : m ∈ S) : m.minFac*d = m := by
    rw [← (mem_filter.mp hm).2, tail_mul]
  have hinj : Set.InjOn Nat.minFac S := by
    intro m hm l hl heq
    rw [← eq m hm, ← eq l hl, heq]
  change (S.card : ℝ) ≤ _
  rw [← card_image_of_injOn hinj]
  apply large_prime_divisors hq (hhi.trans hb) hv
  intro p hp
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
  have hmf := (mem_filter.mp hm).1
  obtain ⟨r, _, hr, hr', hmr⟩ := hh m hmf
  have hdr : d ∣ r := dvd_trans ⟨m.minFac, by rw [mul_comm, eq m hm]⟩ hmr
  have heq := short_unique hw' hlo hhi hr hr' hdq hdr
  obtain ⟨_, _, _, _, hpr, hup⟩ := tail_data g m hmf
  refine ⟨hpr, heq.symm ▸ (Nat.minFac_dvd m).trans hmr, ?_⟩
  rw [Real.exp_log (by exact_mod_cast g.up : 0 < (u : ℝ))]
  exact_mod_cast hup.le

/-- For large u, fix the cofactor first. Its unique possible multiple in
the interval has few large prime divisors, even when the prime also divides
the cofactor. -/
theorem group_covered (g : Group D x P u F) {U : ℝ} (hU : SmallRough U)
    (hx : 0 < x) (hL : 1 ≤ Real.log x)
    (hY : Real.log (2 * (P : ℝ)) ≤ 10^6 * Real.log x)
    (hu : U ≤ u) (hu1 : 1 < u) (hv : Real.log x / 2 ≤ Real.log u)
    (hbig : (4+D^2)*x < (u : ℝ)) :
    ratio P u * F.card ≤ 480000000 * x / (Real.log x)^2 := by
  by_cases he : F.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, mul_zero]
    positivity
  have hp : 0 < (P : ℝ) := by exact_mod_cast g.pp
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast g.up
  have hu' : 1 ≤ (u : ℝ) := by exact_mod_cast hu1.le
  have hL0 : 0 < Real.log x := by linarith
  have hv0 : 0 < Real.log (u : ℝ) := by linarith
  obtain ⟨hr, hs⟩ := short_interval g hx hbig
  obtain ⟨a,b,hb,hw,hh⟩ := g.covered hr
  obtain ⟨n,hn⟩ := he
  obtain ⟨q,_,hl,hq,_⟩ := hh n hn
  have hw' := (pow_le_pow_left₀ (sub_nonneg.mpr (hl.trans hq)) hw 2).trans_lt hs
  have hz : Real.log (2*P/(u : ℝ)) ≤ 10^6 * Real.log x :=
    (Real.log_le_log (by positivity) (div_le_self (by positivity) hu')).trans hY
  have ht := hU (Real.log x) (2*P/(u : ℝ)) u hL (by positivity) hz hu hu1 hv
    (F.image tail) (by
      intro d hd
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
      obtain ⟨hd',hd1,hd2,_⟩ := tail_data g m hm
      exact ⟨hd', hd1, hd2⟩)
  have hc : (F.card : ℝ) ≤ ((F.image tail).card : ℝ) * (3*x/Real.log u) := by
    rw [card_eq_sum_card_image tail F, Nat.cast_sum]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (tail_fiber g hb hw' hh hv0)
  have hv' : 3*x/Real.log u ≤ 6*x/Real.log x := by
    rw [div_le_div_iff₀ hv0 hL0]
    nlinarith [mul_le_mul_of_nonneg_left hv hx.le]
  unfold ratio
  refine (mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul ht hv' (by positivity) (by positivity)))
    (by positivity : 0 ≤ 2*(u:ℝ)/P)).trans_eq ?_
  field_simp
  ring

end P312.Composite
