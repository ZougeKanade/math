module

public import P312.Counting
public import P312.IntervalDef
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Summing the light prime contributions

Both applications use the common interval estimate, stated separately in
`IntervalDef`. We split ratios into bands with successive endpoints differing
by a factor of four. The induction variable is the number of bands left.
-/

namespace P312

/-- The number of positive integer points in a closed interval. -/
theorem interval_card_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
  have h : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1 :=
    (Nat.ceil_le_ceil hab).trans (Nat.ceil_le_floor_add_one b)
  rw [Nat.card_Icc, Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
  linarith [Nat.le_ceil a, Nat.floor_le (show 0 ≤ b by linarith)]

private def FewDivisors (P : ℕ → Prop) (x h : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp (3 * x) → ∀ t : Finset ℕ,
    (∀ p ∈ t, P p ∧ p ∣ q) → (t.card : ℝ) ≤ 8 * h

private theorem hits_le {P : ℕ → Prop} {x h a b : ℝ} (h0 : 0 ≤ h)
    (hf : FewDivisors P x h) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.exp (3*x))
    (t : Finset ℕ)
    (ht : ∀ p ∈ t, P p ∧ ∃ q : ℕ, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ p ∣ q) :
    (t.card : ℝ) ≤ (b - a + 1) * (8 * h) := by
  let Q := Finset.Icc ⌈a⌉₊ ⌊b⌋₊
  let F := fun q : ℕ => t.filter (fun p => p ∣ q)
  have hsub : t ⊆ Q.biUnion F := by
    intro p hp
    obtain ⟨q, hqa, hqb, hd⟩ := (ht p hp).2
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hqa,
      Nat.le_floor hqb⟩, Finset.mem_filter.mpr ⟨hp, hd⟩⟩
  calc
    _ ≤ ((∑ q ∈ Q, (F q).card : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, (8 * h) := by
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hqa, hqb⟩ := Finset.mem_Icc.mp hq
      have hq1 : (1 : ℝ) ≤ q := ha.trans (Nat.ceil_le.mp hqa)
      have hq0 : 0 < q := by
        exact_mod_cast (show (0 : ℝ) < q by linarith)
      have hqb' : (q : ℝ) ≤ b :=
        (Nat.cast_le.mpr hqb).trans (Nat.floor_le (by linarith))
      refine hf q hq0 (hqb'.trans hb) _ ?_
      intro p hp
      obtain ⟨hpt, hd⟩ := Finset.mem_filter.mp hp
      exact ⟨(ht p hpt).1, hd⟩
    _ = (Q.card : ℝ) * (8 * h) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (interval_card_le ha hab) (by positivity)

private theorem part_mass_le {P : ℕ → Prop} {x h a b α : ℝ} (h0 : 0 ≤ h)
    (hf : FewDivisors P x h) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.exp (3*x))
    (hα : 0 ≤ α) (s : Multiset ℕ)
    (hs : ∀ p ∈ s, P p ∧ (s.count p : ℝ) / p ≤ α) :
    mass (intervalPart s a b) ≤ (b - a + 1) * (8*h) * α := by
  classical
  unfold intervalPart
  rw [mass, Finset.sum_multiset_map_count]
  let hit := fun n : ℕ => ∃ q : ℕ, a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b ∧ n ∣ q
  let t := (s.filter hit).toFinset
  have ht : ∀ p ∈ t, p ∈ s ∧ hit p := by
    intro p hp
    exact Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)
  calc
    _ ≤ ∑ _p ∈ t, α := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [nsmul_eq_mul, ← div_eq_mul_inv, Multiset.count_filter_of_pos (ht p hp).2]
      exact (hs p (ht p hp).1).2
    _ = (t.card : ℝ) * α := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hits_le h0 hf ha hab hb t (fun p hp => ⟨(hs p (ht p hp).1).1, (ht p hp).2⟩)) hα

private theorem band_width {x h r : ℝ} (hx : 1 ≤ x) (hh : 1 ≤ h) (hhx : h ≤ x)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    Real.sqrt (x * max x (1 / (r^2 / h))) ≤ x/r := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hr2 : r^2 ≤ 1 := by nlinarith
  have hm : max x (1 / (r^2 / h)) ≤ x / r^2 := by
    apply max_le
    · exact (le_div_iff₀ (by positivity : 0 < r^2)).2 (by nlinarith)
    · rw [one_div, inv_div]
      exact div_le_div_of_nonneg_right hhx (sq_nonneg r)
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left hm hx0.le).trans_eq (by ring)⟩

private noncomputable def bandCost (D : ℝ) := D * (1 + 8 * (D + 1))

private theorem band_bound {P : ℕ → Prop} {D x h r : ℝ}
    (hD : 0 < D) (hx : 1 ≤ x) (hh : 1 ≤ h) (hhx : h ≤ x)
    (hr : 0 < r) (hr1 : r ≤ 1) (hi : IntervalEstimate D x) (hf : FewDivisors P x h)
    (s : Multiset ℕ) (hb : Bad x s) (hs : Stable x s)
    (hp : ∀ p ∈ s, P p ∧ r^2/h/4 < (s.count p : ℝ)/p ∧ (s.count p : ℝ)/p ≤ r^2/h) :
    mass s ≤ D + bandCost D * r * x := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hr2 : r^2 ≤ r := by nlinarith
  have hα : r^2 / h ≤ r := (div_le_iff₀ hh0).mpr (by nlinarith)
  obtain ⟨a,b,ha,hab,hb',hw,hm⟩ := hi _ (by positivity) (hα.trans hr1) s hb hs
    (fun p hp' => (hp p hp').2)
  have hlen : b-a+1 ≤ (D+1)*(x/r) := by
    have hx' : 1 ≤ x/r := (le_div_iff₀ hr).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left (band_width hx hh hhx hr hr1) hD.le]
  have hpart : mass (intervalPart s a b) ≤ 8*(D+1)*r*x := by
    refine (part_mass_le hh0.le hf ha hab hb' (show 0 ≤ r^2/h by positivity) s
      (fun p hp' => ⟨(hp p hp').1, (hp p hp').2.2⟩)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlen (show 0 ≤ 8*h by positivity))
      (show 0 ≤ r^2/h by positivity)).trans_eq ?_
    field_simp
  unfold bandCost
  have hax := mul_le_mul_of_nonneg_right hα hx0.le
  refine hm.trans ?_
  calc
    _ ≤ D * (1 + r*x + 8*(D+1)*r*x) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hax) hpart) hD.le
    _ = _ := by ring

private theorem keep_stable {x : ℝ} {s : Multiset ℕ} (hs : Stable x s)
    (f : ℕ → Prop) [DecidablePred f] : Stable x (s.filter f) := by
  intro n hn
  obtain ⟨hm,hf⟩ := Multiset.mem_filter.mp hn
  rw [Multiset.count_filter_of_pos hf]
  exact hs n hm

private theorem keep_bad {x : ℝ} {s : Multiset ℕ} (hb : Bad x s)
    (f : ℕ → Prop) [DecidablePred f] : Bad x (s.filter f) := by
  rintro ⟨t, ht, h⟩
  exact hb ⟨t, ht.trans (Multiset.filter_le _ _), h⟩

private theorem sum_bands {P : ℕ → Prop} {D x h : ℝ}
    (hD : 0 < D) (hx : 1 ≤ x) (hh : 1 ≤ h) (hhx : h ≤ x)
    (hi : IntervalEstimate D x) (hf : FewDivisors P x h)
    (j : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hj : Real.exp x * r^2 ≤ h * 4^j)
    (s : Multiset ℕ) (hb : Bad x s) (hs : Stable x s)
    (hp : ∀ p ∈ s, P p ∧ (s.count p : ℝ)/p ≤ r^2/h) :
    mass s ≤ D * j + 2 * bandCost D * r * x := by
  classical
  have hh0 : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  induction j generalizing r s with
  | zero =>
    rw [pow_zero, mul_one] at hj
    have he : s = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun p hm => ?_
      obtain ⟨hp2, hpx, _⟩ := hs p hm
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      have hc : (1 : ℝ) ≤ s.count p := by
        exact_mod_cast (show 1 ≤ s.count p from Multiset.count_pos.mpr hm)
      have hle := (div_le_div_iff₀ hp0 hh0).mp (hp p hm).2
      nlinarith [mul_lt_mul_of_pos_right hpx (sq_pos_of_pos hr),
        mul_le_mul_of_nonneg_right hc hh0.le]
    rw [he, mass, Multiset.map_zero, Multiset.sum_zero, Nat.cast_zero, mul_zero, zero_add]
    unfold bandCost
    positivity
  | succ j ih =>
    let f := fun p : ℕ => r^2/h/4 < (s.count p : ℝ)/p
    let g := fun p => ¬ f p
    have hu := band_bound hD hx hh hhx hr hr1 hi hf (s.filter f) (keep_bad hb f)
      (keep_stable hs f) (by
        intro p hm
        obtain ⟨hm,hf'⟩ := Multiset.mem_filter.mp hm
        rw [Multiset.count_filter_of_pos hf']
        exact ⟨(hp p hm).1, hf', (hp p hm).2⟩)
    have hv := ih (r/2) (by positivity) (by linarith) (by rw [pow_succ (4 : ℝ) j] at hj; linarith)
      (s.filter g) (keep_bad hb g) (keep_stable hs g) (by
        intro p hm
        obtain ⟨hm,hg⟩ := Multiset.mem_filter.mp hm
        rw [Multiset.count_filter_of_pos hg]
        refine ⟨(hp p hm).1, ?_⟩
        exact (le_of_not_gt hg).trans_eq (by ring))
    have he : mass (s.filter f) + mass (s.filter g) = mass s := by
      rw [mass, mass, ← Multiset.sum_add, ← Multiset.map_add]
      exact congrArg mass (Multiset.filter_add_not f s)
    rw [Nat.cast_succ, ← he]
    linarith

private theorem light_at {P : ℕ → Prop} {D x h : ℝ}
    (hD : 0 < D) (hx : 1 ≤ x) (hh : 1 ≤ h) (hhx : h ≤ x)
    (hi : IntervalEstimate D x) (hf : FewDivisors P x h)
    (s : Multiset ℕ) (hb : Bad x s) (hs : Stable x s)
    (hp : ∀ p ∈ s, P p ∧ (s.count p : ℝ)/p ≤ 1/h) :
    mass s ≤ (2*D + 2*bandCost D) * x := by
  have he : Real.exp x ≤ (4 : ℝ)^⌈x⌉₊ := by
    calc
      _ ≤ Real.exp (⌈x⌉₊ * (1 : ℝ)) := Real.exp_le_exp.mpr (by simpa using Nat.le_ceil x)
      _ = (Real.exp 1)^⌈x⌉₊ := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_three]) _
  have hj : Real.exp x * (1 : ℝ)^2 ≤ h * 4^⌈x⌉₊ := by
    simpa using mul_le_mul hh he (Real.exp_pos _).le (by linarith)
  have hsum := sum_bands hD hx hh hhx hi hf ⌈x⌉₊ 1 one_pos le_rfl hj s hb hs
    (by simpa using hp)
  have hc : (⌈x⌉₊ : ℝ) ≤ 2*x := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  linarith [mul_le_mul_of_nonneg_left hc hD.le]

/-- The light terms, over all primes, assuming the common interval estimate. -/
theorem light_prime (hI : CommonInterval) :
    LinearBound (fun x s => Stable x s ∧
      ∀ p ∈ s, p.Prime ∧ (s.count p : ℝ) / p ≤ Real.log x / x) := by
  obtain ⟨D, hD, X, hX⟩ := hI
  obtain ⟨Y, hY⟩ := prime_divisors
  refine ⟨2*D + 2*bandCost D, by unfold bandCost; positivity,
    max (max X Y) (Real.exp 1), ?_⟩
  rintro x hx s hb ⟨hs, hp⟩
  obtain ⟨hxy,hxe⟩ := max_le_iff.mp hx
  obtain ⟨hxX,hxY⟩ := max_le_iff.mp hxy
  have hx0 := (Real.exp_pos 1).trans_le hxe
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hl : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hxe
  have hl0 : 0 < Real.log x := by linarith
  have hh : 1 ≤ x / Real.log x :=
    (le_div_iff₀ hl0).mpr (by linarith [Real.log_le_sub_one_of_pos hx0])
  have hhx : x / Real.log x ≤ x := (div_le_iff₀ hl0).mpr (by nlinarith)
  refine light_at (P := Nat.Prime) hD hx1 hh hhx (hX x hxX) ?_ s hb hs ?_
  · intro q hq hqu t ht
    have hsub : t ⊆ q.primeFactors := fun p hm =>
      Nat.mem_primeFactors.mpr ⟨(ht p hm).1, (ht p hm).2, hq.ne'⟩
    have hq5 := hqu.trans (Real.exp_le_exp.mpr (show 3*x ≤ 5*x by linarith))
    rw [← mul_div_assoc]
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hY x hxY q hq hq5)
  · rw [one_div, inv_div]
    exact hp

/-- The light terms above the exponential cutoff, assuming the same estimate. -/
theorem light_large_prime (hI : CommonInterval) :
    LinearBound (fun x s => Stable x s ∧
      ∀ p ∈ s, p.Prime ∧ Real.exp (Real.sqrt x) ≤ (p : ℝ) ∧
        (s.count p : ℝ) / p ≤ 1 / Real.sqrt x) := by
  obtain ⟨D, hD, X, hX⟩ := hI
  refine ⟨2*D + 2*bandCost D, by unfold bandCost; positivity, max X 1, ?_⟩
  rintro x hx s hb ⟨hs, hp⟩
  obtain ⟨hxX,hx1⟩ := max_le_iff.mp hx
  have hx0 : 0 < x := by linarith
  have hh : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx1
  have hhx : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
  refine light_at (P := fun p => p.Prime ∧ Real.exp (Real.sqrt x) ≤ (p : ℝ))
    hD hx1 hh hhx (hX x hxX) ?_ s hb hs ?_
  · intro q hq hqu t ht
    have h0 := Real.sqrt_pos_of_pos hx0
    refine (large_prime_divisors hq hqu h0 t
      (fun p hm => ⟨(ht p hm).1.1, (ht p hm).2, (ht p hm).1.2⟩)).trans ?_
    apply (div_le_iff₀ h0).mpr
    nlinarith [Real.sq_sqrt hx0.le]
  · exact fun p hm => ⟨⟨(hp p hm).1, (hp p hm).2.1⟩, (hp p hm).2.2⟩

end P312
