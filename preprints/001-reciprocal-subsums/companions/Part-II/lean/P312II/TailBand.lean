module
public import P312II.TailSplit
public import P312.Results
public import P312.Counting
public import P312.Light

/-! Bound one dyadic weight band by the common-interval estimate. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

def hitInterval (a b : ℝ) (n : ℕ) : Prop :=
  ∃ q : ℕ, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ n ∣ q

lemma intervalPart_eq_filter (s : Multiset ℕ) (a b : ℝ) :
    P312.intervalPart s a b = s.filter (hitInterval a b) := by
  unfold P312.intervalPart hitInterval
  rfl

lemma intervalPart_card_le {x y a b : ℝ} {s : Multiset ℕ}
    (hx : 1 ≤ x) (hy : 0 < y) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.exp (3 * x))
    (hprime : ∀ p ∈ s, p.Prime) (hpexp : ∀ p ∈ s, Real.exp y ≤ (p : ℝ)) :
    (((P312.intervalPart s a b).toFinset.card : ℕ) : ℝ) ≤ (b - a + 1) * (3 * (x / y)) := by
  classical
  let hit := hitInterval a b
  let t := (s.filter hit).toFinset
  have ht_eq : (P312.intervalPart s a b).toFinset = t := by
    rw [intervalPart_eq_filter]
  rw [ht_eq]
  let Q := Finset.Icc ⌈a⌉₊ ⌊b⌋₊
  have hsub : t ⊆ Q.biUnion (fun q => t.filter (fun p => p ∣ q)) := by
    intro p hp
    have hmem := Multiset.mem_toFinset.mp hp
    obtain ⟨hps, q, haq, hbq, hpq⟩ := Multiset.mem_filter.mp hmem
    refine Finset.mem_biUnion.mpr ⟨q, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr haq, Nat.le_floor hbq⟩
    · exact Finset.mem_filter.mpr ⟨hp, hpq⟩
  have hcard : (t.card : ℝ) ≤ (Q.card : ℝ) * (3 * (x / y)) := by
    calc
      (t.card : ℝ) ≤ ((∑ q ∈ Q, (t.filter (fun p => p ∣ q)).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ q ∈ Q, ((t.filter (fun p => p ∣ q)).card : ℝ) := by
        push_cast
        rfl
      _ ≤ ∑ _q ∈ Q, (3 * (x / y)) := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqa, hqb⟩ := Finset.mem_Icc.mp hq
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := ha.trans (Nat.ceil_le.mp hqa)
        have hq0 : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith)
        have hqb' : (q : ℝ) ≤ b := (Nat.cast_le.mpr hqb).trans (Nat.floor_le (by linarith))
        have hqu : (q : ℝ) ≤ Real.exp (3 * x) := hqb'.trans hb
        have hdiv := P312.large_prime_divisors hq0 hqu hy (t.filter (fun p => p ∣ q))
          (by
            intro p hp
            obtain ⟨hpt, hpq⟩ := Finset.mem_filter.mp hp
            have hmem := Multiset.mem_toFinset.mp hpt
            obtain ⟨hps, hhit⟩ := Multiset.mem_filter.mp hmem
            exact ⟨hprime p hps, hpq, hpexp p hps⟩)
        have hcoef : (3 * x) / y = 3 * (x / y) := by field_simp
        simpa [hcoef] using hdiv
      _ = (Q.card : ℝ) * (3 * (x / y)) := by simp
  refine hcard.trans ?_
  exact mul_le_mul_of_nonneg_right (P312.interval_card_le ha hab) (by positivity)

lemma intervalPart_mass_le {α : ℝ} {s : Multiset ℕ} {a b : ℝ}
    (_hα : 0 ≤ α) (hhi : ∀ p ∈ s, weight s p ≤ α) :
    P312.mass (P312.intervalPart s a b) ≤
      ((P312.intervalPart s a b).toFinset.card : ℝ) * α := by
  classical
  let hit := hitInterval a b
  have hfil : P312.intervalPart s a b = s.filter hit := intervalPart_eq_filter s a b
  rw [hfil]
  rw [P312.mass_eq_count_sum]
  calc
    ∑ p ∈ (s.filter hit).toFinset, ((s.filter hit).count p : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ (s.filter hit).toFinset, α := by
      apply Finset.sum_le_sum
      intro p hp
      have hmem := Multiset.mem_toFinset.mp hp
      have hps : p ∈ s := (Multiset.mem_filter.mp hmem).1
      have hw := weight_filter_eq (s := s) (f := hit) hmem
      exact (le_of_eq hw).trans (hhi p hps)
    _ = _ := by simp

lemma sqrt_band_bound {x α : ℝ} (hx : 1 ≤ x) (hα0 : 0 < α) (_hα1 : α ≤ 1) :
    Real.sqrt (x * max x (1 / α)) ≤ x + Real.sqrt (x / α) := by
  have hx0 : 0 ≤ x := by linarith
  have hmax : max x (1 / α) ≤ x + 1 / α :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hx0)
  have hle1 : x * max x (1 / α) ≤ x * (x + 1 / α) :=
    mul_le_mul_of_nonneg_left hmax hx0
  have hu : 0 ≤ Real.sqrt (x / α) := Real.sqrt_nonneg _
  have hsqx : Real.sqrt (x / α) ^ 2 = x / α := Real.sq_sqrt (by positivity)
  have hleft : x * (x + 1 / α) = x ^ 2 + Real.sqrt (x / α) ^ 2 := by
    rw [hsqx]
    ring
  have hle2 : x * (x + 1 / α) ≤ (x + Real.sqrt (x / α)) ^ 2 := by
    rw [hleft]
    nlinarith [hu]
  have h := Real.sqrt_le_sqrt (hle1.trans hle2)
  rwa [Real.sqrt_sq (by positivity)] at h

lemma alpha_mul_sqrt_div {x α : ℝ} (hα0 : 0 < α) :
    α * Real.sqrt (x / α) = Real.sqrt (α * x) := by
  calc
    α * Real.sqrt (x / α) = Real.sqrt (α ^ 2) * Real.sqrt (x / α) := by
      rw [Real.sqrt_sq hα0.le]
    _ = Real.sqrt (α ^ 2 * (x / α)) := (Real.sqrt_mul (sq_nonneg α) (x / α)).symm
    _ = Real.sqrt (α * x) := by
      congr 1
      field_simp [hα0.ne']

def bandC (D g : ℝ) : ℝ := 100 * (D + 1) ^ 2 * (1 + g)

lemma band_mass_le {D x y α : ℝ} (hD : 0 < D) (hx : 1 ≤ x) (hy : 0 < y)
    (hi : P312.IntervalEstimate D x) {s : Multiset ℕ} (hB : P312.Bad x s)
    (hSt : P312.Stable x s) (hprime : ∀ p ∈ s, p.Prime)
    (hpexp : ∀ p ∈ s, Real.exp y ≤ (p : ℝ))
    (hlo : ∀ p ∈ s, α / 4 < weight s p) (hhi : ∀ p ∈ s, weight s p ≤ α)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    P312.mass s ≤ D * (1 + α * x) +
      (D * (D * (3 * ((x / y) * α * x))) + D * (3 * D * ((x / y) * Real.sqrt (α * x))) +
        D * (3 * (x / y) * α)) := by
  obtain ⟨a, b, ha, hab, hb, hlen, hm⟩ :=
    hi α hα0 hα1 s hB hSt (fun p hp => ⟨hlo p hp, hhi p hp⟩)
  have hcard := intervalPart_card_le hx hy ha hab hb hprime hpexp
  have hpart := intervalPart_mass_le (s := s) (a := a) (b := b) hα0.le hhi
  have hpart2 : P312.mass (P312.intervalPart s a b) ≤
      (b - a + 1) * (3 * (x / y)) * α :=
    hpart.trans (mul_le_mul_of_nonneg_right hcard hα0.le)
  have hlen1 : b - a + 1 ≤ D * (x + Real.sqrt (x / α)) + 1 := by
    have hs := sqrt_band_bound hx hα0 hα1
    nlinarith [hlen, hs]
  have hpart3 : P312.mass (P312.intervalPart s a b) ≤
      (D * (x + Real.sqrt (x / α)) + 1) * (3 * (x / y)) * α :=
    hpart2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen1 (by positivity)) hα0.le)
  have hsqrt : (x / y) * α * Real.sqrt (x / α) = (x / y) * Real.sqrt (α * x) := by
    rw [mul_assoc, alpha_mul_sqrt_div hα0]
  have hpart4 : P312.mass (P312.intervalPart s a b) ≤
      D * (3 * ((x / y) * α * x)) + 3 * D * ((x / y) * Real.sqrt (α * x)) + 3 * (x / y) * α := by
    refine hpart3.trans ?_
    have he : (D * (x + Real.sqrt (x / α)) + 1) * (3 * (x / y)) * α =
        D * (3 * ((x / y) * α * x)) + 3 * D * ((x / y) * α * Real.sqrt (x / α)) +
          3 * (x / y) * α := by ring
    rw [he, hsqrt]
  have hmul := mul_le_mul_of_nonneg_left hpart4 hD.le
  have hmain : P312.mass s ≤ D * (1 + α * x) +
      (D * (D * (3 * ((x / y) * α * x))) + D * (3 * D * ((x / y) * Real.sqrt (α * x))) +
        D * (3 * (x / y) * α)) := by
    nlinarith [hm, hmul]
  exact hmain
end
end P312II