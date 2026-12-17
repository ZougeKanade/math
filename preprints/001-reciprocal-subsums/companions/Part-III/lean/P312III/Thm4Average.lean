import P312III.Thm4Lattice

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- The lattice shortest sup norm for the direction `(a,a')` modulo `p`,
extended by `0` for non-prime `p`. -/
noncomputable def shortNormAt (a a' : ℤ) (p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : NeZero p := ⟨hp.ne_zero⟩
    shortNorm p (a : ZMod p) (a' : ZMod p)
  else 0

lemma shortNormAt_prime {a a' : ℤ} {p : ℕ} (hp : p.Prime) :
    shortNormAt a a' p =
      @shortNorm p ⟨hp.ne_zero⟩ (a : ZMod p) (a' : ZMod p) := by
  unfold shortNormAt
  rw [dite_eq_left hp]

lemma shortNormAt_pos {a a' : ℤ} {p : ℕ} (hp : p.Prime) :
    0 < shortNormAt a a' p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [shortNormAt_prime hp]
  exact shortNorm_pos p _ _

/-- The direction `(a mod p, a' mod p)` is nonzero when `(a,a')` is primitive. -/
lemma zmod_pair_ne_zero_of_coprime {a a' : ℤ} {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime a.natAbs a'.natAbs) :
    ((a : ZMod p), (a' : ZMod p)) ≠ (0, 0) := by
  intro h
  have ha : (a : ZMod p) = 0 := congrArg Prod.fst h
  have ha' : (a' : ZMod p) = 0 := congrArg Prod.snd h
  have hpa : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
  have hpa' : (p : ℤ) ∣ a' := (ZMod.intCast_zmod_eq_zero_iff_dvd a' p).mp ha'
  have hpan : p ∣ a.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hpa
    simpa using this
  have hpa'n : p ∣ a'.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hpa'
    simpa using this
  have hp1 : p ∣ Nat.gcd a.natAbs a'.natAbs := Nat.dvd_gcd hpan hpa'n
  rw [hcop.gcd_eq_one] at hp1
  have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hp1
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- A nonzero integer multiple of a primitive pair has sup norm at least `q`. -/
lemma natAbs_max_mul_ge {a a' : ℤ} (ha : 0 < a)
    (hcop : Nat.Coprime a.natAbs a'.natAbs) {u v : ℤ}
    (hm : a' * u - a * v = 0) (hne : (u, v) ≠ (0, 0)) :
    max a.natAbs a'.natAbs ≤ max u.natAbs v.natAbs := by
  classical
  have ha_ne : a ≠ 0 := by omega
  have heq : a' * u = a * v := sub_eq_zero.mp hm
  have hdiv : a ∣ u := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := a') (c := u)
    · exact ⟨v, heq⟩
    · rw [Int.gcd_def]
      exact hcop.gcd_eq_one
  rcases hdiv with ⟨k, hk⟩
  have hv : v = a' * k := by
    have h : a * v = a * (a' * k) := by
      rw [← heq, hk]
      ring
    exact mul_left_cancel₀ ha_ne h
  have hk_ne : k ≠ 0 := by
    rintro rfl
    apply hne
    ext
    · simp [hk]
    · simp [hv]
  have hu_abs : u.natAbs = k.natAbs * a.natAbs := by
    rw [hk]
    rw [Int.natAbs_mul, mul_comm]
  have hv_abs : v.natAbs = k.natAbs * a'.natAbs := by
    rw [hv]
    rw [Int.natAbs_mul, mul_comm]
  have hk1 : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk_ne)
  rw [hu_abs, hv_abs]
  calc max a.natAbs a'.natAbs = 1 * max a.natAbs a'.natAbs := by simp
    _ ≤ k.natAbs * max a.natAbs a'.natAbs := by
        exact Nat.mul_le_mul_right _ hk1
    _ = max (k.natAbs * a.natAbs) (k.natAbs * a'.natAbs) := by
        rw [Nat.mul_max_mul_left]

/-- A product of distinct primes each dividing `n` divides `n`. -/
lemma prod_primes_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ}
    (hd : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a r ha ih =>
      rw [Finset.prod_insert ha]
      have har : ∀ p ∈ r, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hdr : ∀ p ∈ r, p ∣ n := fun p hp => hd p (Finset.mem_insert_of_mem hp)
      have hih : (∏ p ∈ r, p) ∣ n := ih har hdr
      have ha_prime : a.Prime := hS a (Finset.mem_insert_self a r)
      have hcop : Nat.Coprime a (∏ p ∈ r, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        exact (Nat.coprime_primes ha_prime (har p hp)).mpr (by
          intro h
          exact ha (h ▸ hp))
      have had : a ∣ n := hd a (Finset.mem_insert_self a r)
      exact hcop.mul_dvd_of_dvd_of_dvd had hih

/-- Number of primes in `F` dividing a fixed nonzero natural number. -/
lemma card_filter_dvd_le_log {F : Finset ℕ} {p0 : ℕ} {n : ℕ}
    (hp0 : 2 ≤ p0) (hFp : ∀ p ∈ F, p.Prime) (hFge : ∀ p ∈ F, p0 ≤ p)
    (hn : 0 < n) :
    (((F.filter fun p => p ∣ n).card : ℝ)) ≤
      Real.log (n : ℝ) / Real.log (p0 : ℝ) := by
  classical
  let S := F.filter fun p => p ∣ n
  have hSsub : S ⊆ F := Finset.filter_subset _ _
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => hFp p (hSsub hp)
  have hSge : ∀ p ∈ S, p0 ≤ p := fun p hp => hFge p (hSsub hp)
  have hSdvd : ∀ p ∈ S, p ∣ n := fun p hp => (Finset.mem_filter.mp hp).2
  have hp0pos : 0 < p0 := by omega
  have hP_dvd : (∏ p ∈ S, p) ∣ n := prod_primes_dvd hSprime hSdvd
  have hP_pos : 0 < ∏ p ∈ S, p := by
    apply Finset.prod_pos
    intro p hp
    exact (hSprime p hp).pos
  have hP_le : (∏ p ∈ S, p) ≤ n := Nat.le_of_dvd hn hP_dvd
  have hlog_le : (S.card : ℝ) * Real.log (p0 : ℝ) ≤ Real.log (n : ℝ) := by
    calc (S.card : ℝ) * Real.log (p0 : ℝ)
        = ∑ _p ∈ S, Real.log (p0 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            apply Real.log_le_log
            · exact_mod_cast hp0pos
            · exact_mod_cast hSge p hp
      _ = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod]
            intro p hp
            exact_mod_cast (hSprime p hp).ne_zero
      _ ≤ Real.log (n : ℝ) := by
            apply Real.log_le_log
            · exact_mod_cast hP_pos
            · exact_mod_cast hP_le
  have hlogp0_pos : 0 < Real.log (p0 : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < p0 by omega)
  rw [le_div_iff₀ hlogp0_pos]
  exact hlog_le

/-- Bound on the number of primes `p ∈ F` for which the lattice of direction
`(a,a')` modulo `p` has a nonzero vector of sup norm at most `D`, when `D` is
smaller than the primitive norm `q`. -/
lemma card_shortNorm_le {F : Finset ℕ} {p0 : ℕ} {a a' : ℤ}
    (hp0_two : 2 ≤ p0) (hFp : ∀ p ∈ F, p.Prime)
    (hFge : ∀ p ∈ F, p0 ≤ p)
    (ha0 : 0 < a) (hcop : Nat.Coprime a.natAbs a'.natAbs)
    (D : ℕ) (hD1 : 1 ≤ D) (hDq : D < max a.natAbs a'.natAbs) :
    (((F.filter fun p => shortNormAt a a' p ≤ D).card : ℝ)) ≤
      9 * (D : ℝ) ^ 2 *
        (Real.log (2 * (max a.natAbs a'.natAbs : ℝ) * (D : ℝ) + 1) /
          Real.log (p0 : ℝ)) := by
  classical
  let q : ℕ := max a.natAbs a'.natAbs
  let V : Finset (ℤ × ℤ) :=
    (dirBox D).filter fun uv => a' * uv.1 - a * uv.2 ≠ 0
  let Bad : Finset ℕ := F.filter fun p => shortNormAt a a' p ≤ D
  have hp0pos : 0 < p0 := by omega
  have hlogp0_pos : 0 < Real.log (p0 : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < p0 by omega)
  have ha_nat_pos : 0 < a.natAbs := Int.natAbs_pos.mpr (by omega)
  have hqpos : 0 < q := by
    dsimp [q]; omega
  have hq_ge : 1 ≤ q := hqpos
  have hVsub : V ⊆ dirBox D := Finset.filter_subset _ _
  have hVcard : V.card ≤ (2 * D + 1) ^ 2 := by
    calc V.card ≤ (dirBox D).card := Finset.card_le_card hVsub
      _ = (2 * D + 1) ^ 2 := card_dirBox D
  have hpow : (2 * D + 1) ^ 2 ≤ 9 * D ^ 2 := by
    have h1 : 4 * D ^ 2 + 4 * D + 1 ≤ 9 * D ^ 2 := by
      have hDpos : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD1
      have hv : 0 ≤ ((D : ℤ) - 1) := by linarith
      have hfac : (9 : ℤ) * (D : ℤ) ^ 2 - (4 * (D : ℤ) ^ 2 + 4 * (D : ℤ) + 1)
          = (5 * (D : ℤ) + 1) * ((D : ℤ) - 1) := by ring
      have hnonneg : 0 ≤ (5 * (D : ℤ) + 1) * ((D : ℤ) - 1) := by
        apply mul_nonneg
        · linarith
        · exact hv
      linarith
    calc (2 * D + 1) ^ 2 = 4 * D ^ 2 + 4 * D + 1 := by ring
      _ ≤ 9 * D ^ 2 := h1
  have hVbound : (V.card : ℝ) ≤ 9 * (D : ℝ) ^ 2 := by
    have hnat : (V.card : ℝ) ≤ (((2 * D + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hVcard
    have hR : (((2 * D + 1) ^ 2 : ℕ) : ℝ) ≤ ((9 * D ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hpow
    have hR' : ((9 * D ^ 2 : ℕ) : ℝ) = 9 * (D : ℝ) ^ 2 := by push_cast; ring
    exact hnat.trans (hR.trans_eq hR')
  let P : ℤ × ℤ → Finset ℕ := fun v =>
    F.filter fun p => p ∣ (a' * v.1 - a * v.2).natAbs
  have hbad_sub : Bad ⊆ V.biUnion P := by
    intro p hp
    have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
    have hpD : shortNormAt a a' p ≤ D := (Finset.mem_filter.mp hp).2
    have hpp : p.Prime := hFp p hpF
    haveI : NeZero p := ⟨hpp.ne_zero⟩
    rw [shortNormAt_prime hpp] at hpD
    obtain ⟨u, v, huv_ne, huv_cong, huv_norm⟩ :=
      shortNorm_spec p (a : ZMod p) (a' : ZMod p)
    have hnorm_le : max u.natAbs v.natAbs ≤ D := by
      rw [huv_norm]; exact hpD
    have hm_ne : a' * u - a * v ≠ 0 := by
      intro hm
      have hge := natAbs_max_mul_ge ha0 hcop hm huv_ne
      have hle : q ≤ D := le_trans hge hnorm_le
      omega
    have huv_box : (u, v) ∈ dirBox D := by
      rw [dirBox, Finset.mem_product]
      constructor
      · rw [Finset.mem_Icc]
        have hle : u.natAbs ≤ D := le_trans (le_max_left _ _) hnorm_le
        have habs : |u| ≤ (D : ℤ) := by
          rw [int_abs_eq_natAbs]
          exact_mod_cast hle
        exact abs_le.mp habs
      · rw [Finset.mem_Icc]
        have hle : v.natAbs ≤ D := le_trans (le_max_right _ _) hnorm_le
        have habs : |v| ≤ (D : ℤ) := by
          rw [int_abs_eq_natAbs]
          exact_mod_cast hle
        exact abs_le.mp habs
    have huvV : (u, v) ∈ V := by
      dsimp only [V]
      rw [Finset.mem_filter]
      exact ⟨huv_box, hm_ne⟩
    have hp_dvd : p ∣ (a' * u - a * v).natAbs := by
      have hm_zmod : ((a' * u - a * v : ℤ) : ZMod p) = 0 := by
        push_cast
        exact huv_cong
      have hpdvd : (p : ℤ) ∣ a' * u - a * v :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a' * u - a * v) p).mp hm_zmod
      have := Int.natAbs_dvd_natAbs.mpr hpdvd
      simpa using this
    rw [Finset.mem_biUnion]
    refine ⟨(u, v), huvV, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hpF, hp_dvd⟩
  have hbound_each : ∀ v ∈ V,
      ((P v).card : ℝ) ≤
        Real.log (2 * (q : ℝ) * (D : ℝ) + 1) / Real.log (p0 : ℝ) := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    have hm_ne : a' * v.1 - a * v.2 ≠ 0 := hv'.2
    have hm_pos : 0 < (a' * v.1 - a * v.2).natAbs :=
      Int.natAbs_pos.mpr hm_ne
    have hv_box : v ∈ dirBox D := hVsub hv
    have hbox := Finset.mem_product.mp hv_box
    have hv1 : v.1.natAbs ≤ D := int_natAbs_le_of_mem_Icc hbox.1
    have hv2 : v.2.natAbs ≤ D := int_natAbs_le_of_mem_Icc hbox.2
    have ha_le : a.natAbs ≤ q := le_max_left _ _
    have ha'_le : a'.natAbs ≤ q := le_max_right _ _
    have h1abs : |a' * v.1| ≤ (q : ℤ) * (D : ℤ) := by
      rw [abs_mul]
      have ha'Z : |a'| ≤ (q : ℤ) := by
        rw [int_abs_eq_natAbs]
        exact_mod_cast ha'_le
      have hv1Z : |v.1| ≤ (D : ℤ) := by
        rw [int_abs_eq_natAbs]
        exact_mod_cast hv1
      exact mul_le_mul ha'Z hv1Z (abs_nonneg _) (by exact_mod_cast Nat.zero_le q)
    have h2abs : |a * v.2| ≤ (q : ℤ) * (D : ℤ) := by
      rw [abs_mul]
      have haZ : |a| ≤ (q : ℤ) := by
        rw [int_abs_eq_natAbs]
        exact_mod_cast ha_le
      have hv2Z : |v.2| ≤ (D : ℤ) := by
        rw [int_abs_eq_natAbs]
        exact_mod_cast hv2
      exact mul_le_mul haZ hv2Z (abs_nonneg _) (by exact_mod_cast Nat.zero_le q)
    have hm_absZ : |a' * v.1 - a * v.2| ≤ 2 * (q : ℤ) * (D : ℤ) := by
      calc |a' * v.1 - a * v.2| ≤ |a' * v.1| + |a * v.2| := abs_sub _ _
        _ ≤ (q : ℤ) * (D : ℤ) + (q : ℤ) * (D : ℤ) := add_le_add h1abs h2abs
        _ = 2 * (q : ℤ) * (D : ℤ) := by ring
    have hm_nat_le : (a' * v.1 - a * v.2).natAbs ≤ 2 * q * D := by
      have hZ : (((a' * v.1 - a * v.2).natAbs : ℕ) : ℤ) ≤ ((2 * q * D : ℕ) : ℤ) := by
        rw [← int_abs_eq_natAbs (a' * v.1 - a * v.2)]
        calc |a' * v.1 - a * v.2| ≤ 2 * (q : ℤ) * (D : ℤ) := hm_absZ
          _ = ((2 * q * D : ℕ) : ℤ) := by push_cast; ring
      exact_mod_cast hZ
    have hlog_arg : Real.log ((a' * v.1 - a * v.2).natAbs : ℝ) ≤
        Real.log (2 * (q : ℝ) * (D : ℝ) + 1) := by
      apply Real.log_le_log
      · exact_mod_cast hm_pos
      · have : (((a' * v.1 - a * v.2).natAbs : ℕ) : ℝ) ≤ 2 * (q : ℝ) * (D : ℝ) := by
          have := hm_nat_le
          have hcast : (((a' * v.1 - a * v.2).natAbs : ℕ) : ℝ) ≤ ((2 * q * D : ℕ) : ℝ) := by
            exact_mod_cast this
          simpa using hcast
        linarith
    have hbase := card_filter_dvd_le_log hp0_two hFp hFge hm_pos
    refine hbase.trans ?_
    exact div_le_div_of_nonneg_right hlog_arg (le_of_lt hlogp0_pos)
  have h1 : Bad.card ≤ (V.biUnion P).card := Finset.card_le_card hbad_sub
  have h2 : (V.biUnion P).card ≤ ∑ v ∈ V, (P v).card := Finset.card_biUnion_le
  let c : ℝ := Real.log (2 * (q : ℝ) * (D : ℝ) + 1) / Real.log (p0 : ℝ)
  have hc_nonneg : 0 ≤ c := by
    apply div_nonneg
    · apply Real.log_nonneg
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
      have hDR : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.zero_le D
      nlinarith
    · exact le_of_lt hlogp0_pos
  have hBadR : (Bad.card : ℝ) ≤ 9 * (D : ℝ) ^ 2 * c := by
    calc (Bad.card : ℝ) ≤ ((V.biUnion P).card : ℝ) := by exact_mod_cast h1
      _ ≤ ((∑ v ∈ V, (P v).card : ℕ) : ℝ) := by exact_mod_cast h2
      _ = ∑ v ∈ V, ((P v).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ v ∈ V, c := Finset.sum_le_sum hbound_each
      _ = (V.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (D : ℝ) ^ 2 * c := by
            exact mul_le_mul_of_nonneg_right hVbound hc_nonneg
  simpa [Bad, q, c] using hBadR

/-- Telescoping sum of `1/(n(n+1))` over `n = D, ..., T-1`. -/
lemma sum_Icc_inv_mul_succ {D T : ℕ} (hD : 1 ≤ D) (hDT : D ≤ T) :
    (∑ n ∈ Finset.Icc D (T - 1), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) =
      1 / (D : ℝ) - 1 / (T : ℝ) := by
  induction T, hDT using Nat.le_induction with
  | base =>
      have hempty : Finset.Icc D (D - 1) = (∅ : Finset ℕ) := by
        apply Finset.Icc_eq_empty
        omega
      rw [hempty, Finset.sum_empty]
      ring
  | succ T hDT ih =>
      have hTpos : 0 < T := by omega
      have hsub : (T + 1) - 1 = T := by omega
      rw [hsub]
      have hstep := Finset.sum_Icc_succ_top (a := D) (b := T - 1)
        (by omega : D ≤ (T - 1) + 1)
        (fun n : ℕ => (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)))
      rw [show (T - 1) + 1 = T by omega] at hstep
      rw [hstep, ih]
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
      have hTposR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
      have hT1posR : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
      push_cast
      field_simp [ne_of_gt hDpos, ne_of_gt hTposR, ne_of_gt hT1posR]
      ring

/-- Bound on the reciprocal sum of the lattice shortest norms for a fixed
primitive direction with norm exceeding `T`. -/
lemma sum_inv_shortNorm_le {F : Finset ℕ} {p0 : ℕ} {a a' : ℤ}
    (hp0_two : 2 ≤ p0) (hFp : ∀ p ∈ F, p.Prime)
    (hFge : ∀ p ∈ F, p0 ≤ p)
    (ha0 : 0 < a) (hcop : Nat.Coprime a.natAbs a'.natAbs)
    (T : ℕ) (hT1 : 1 ≤ T) (hTq : T < max a.natAbs a'.natAbs) :
    (∑ p ∈ F, (1 : ℝ) / (shortNormAt a a' p : ℝ)) ≤
      (F.card : ℝ) / (T : ℝ) +
        9 * (T : ℝ) *
          (Real.log (2 * (max a.natAbs a'.natAbs : ℝ) * (T : ℝ) + 1) /
            Real.log (p0 : ℝ)) := by
  classical
  let q : ℕ := max a.natAbs a'.natAbs
  let C : ℝ := Real.log (2 * (q : ℝ) * (T : ℝ) + 1) / Real.log (p0 : ℝ)
  have hp0pos : 0 < p0 := by omega
  have hlogp0_pos : 0 < Real.log (p0 : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < p0 by omega)
  have hTpos : 0 < T := hT1
  have hTposR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
  have hq_ge1 : 1 ≤ q := by
    have : 0 < a.natAbs := Int.natAbs_pos.mpr (by omega)
    dsimp [q]; omega
  have hC_nonneg : 0 ≤ C := by
    apply div_nonneg
    · apply Real.log_nonneg
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
      have hTR : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
      nlinarith
    · exact le_of_lt hlogp0_pos
  have hpt : ∀ p ∈ F,
      (1 : ℝ) / (shortNormAt a a' p : ℝ) ≤
        (1 : ℝ) / (T : ℝ) +
          ∑ n ∈ Finset.Icc 1 (T - 1),
            if shortNormAt a a' p ≤ n then
              (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0 := by
    intro p hp
    have hpp : p.Prime := hFp p hp
    have hDpos : 0 < shortNormAt a a' p := shortNormAt_pos hpp
    have hD1 : 1 ≤ shortNormAt a a' p := hDpos
    by_cases hDT : shortNormAt a a' p ≤ T
    · have hsum_filter :
          (∑ n ∈ Finset.Icc 1 (T - 1),
              if shortNormAt a a' p ≤ n then
                (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0) =
            ∑ n ∈ Finset.Icc (shortNormAt a a' p) (T - 1),
              (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) := by
        rw [← Finset.sum_filter]
        congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, hnT⟩, hDn⟩
          exact ⟨by omega, hnT⟩
        · rintro ⟨hDn, hnT⟩
          exact ⟨⟨by omega, hnT⟩, hDn⟩
      rw [hsum_filter]
      have htel := sum_Icc_inv_mul_succ hD1 hDT
      rw [htel]
      have hid : (1 : ℝ) / (T : ℝ) +
          (1 / (shortNormAt a a' p : ℝ) - 1 / (T : ℝ)) =
          1 / (shortNormAt a a' p : ℝ) := by ring
      rw [hid]
    · have hTD : T ≤ shortNormAt a a' p := le_of_lt (lt_of_not_ge hDT)
      have hDposR : (0 : ℝ) < (shortNormAt a a' p : ℝ) := by exact_mod_cast hDpos
      have hle : (1 : ℝ) / (shortNormAt a a' p : ℝ) ≤ (1 : ℝ) / (T : ℝ) := by
        rw [div_le_div_iff₀ hDposR hTposR]
        have : (T : ℝ) ≤ (shortNormAt a a' p : ℝ) := by exact_mod_cast hTD
        linarith
      have hnonneg : 0 ≤
          ∑ n ∈ Finset.Icc 1 (T - 1),
            if shortNormAt a a' p ≤ n then
              (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0 := by
        apply Finset.sum_nonneg
        intro n hn
        split_ifs
        · positivity
        · positivity
      linarith
  have hsum_pt := Finset.sum_le_sum hpt
  have hinner : ∀ n ∈ Finset.Icc 1 (T - 1),
      (∑ p ∈ F,
          if shortNormAt a a' p ≤ n then
            (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0) ≤ 9 * C := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1
    have hnT : n < T := by omega
    have hnq : n < q := lt_trans hnT hTq
    have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsum_ite :
        (∑ p ∈ F,
            if shortNormAt a a' p ≤ n then
              (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0) =
          (((F.filter fun p => shortNormAt a a' p ≤ n).card : ℝ) *
            ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)))) := by
      rw [← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ite]
    have hcard := card_shortNorm_le hp0_two hFp hFge ha0 hcop n hn1 hnq
    have hlog_le :
        Real.log (2 * (q : ℝ) * (n : ℝ) + 1) ≤
          Real.log (2 * (q : ℝ) * (T : ℝ) + 1) := by
      apply Real.log_le_log
      · positivity
      · have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.zero_le q
        have hnTR : (n : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_of_lt hnT
        nlinarith
    have hlog_le' :
        Real.log (2 * (max a.natAbs a'.natAbs : ℝ) * (n : ℝ) + 1) ≤
          Real.log (2 * (q : ℝ) * (T : ℝ) + 1) := by
      simpa [q] using hlog_le
    have hcardC :
        ((F.filter fun p => shortNormAt a a' p ≤ n).card : ℝ) ≤
          9 * (n : ℝ) ^ 2 * C := by
      calc ((F.filter fun p => shortNormAt a a' p ≤ n).card : ℝ)
          ≤ 9 * (n : ℝ) ^ 2 *
              (Real.log (2 * (max a.natAbs a'.natAbs : ℝ) * (n : ℝ) + 1) /
                Real.log (p0 : ℝ)) := hcard
        _ ≤ 9 * (n : ℝ) ^ 2 * C := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hdiv : Real.log (2 * (max a.natAbs a'.natAbs : ℝ) * (n : ℝ) + 1) /
                Real.log (p0 : ℝ) ≤ C := by
              exact div_le_div_of_nonneg_right hlog_le' (le_of_lt hlogp0_pos)
            exact hdiv
    have hc_nonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by positivity
    calc
      (((F.filter fun p => shortNormAt a a' p ≤ n).card : ℝ) *
          ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))))
          ≤ (9 * (n : ℝ) ^ 2 * C) * ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) := by
            apply mul_le_mul_of_nonneg_right hcardC hc_nonneg
      _ = 9 * C * ((n : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1))) := by
            field_simp [ne_of_gt hnposR]
      _ ≤ 9 * C := by
            have hfrac : (n : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1)) ≤ 1 := by
              rw [div_le_one₀ (by positivity)]
              nlinarith
            have h9C : 0 ≤ 9 * C := by positivity
            nlinarith
  have hsum_n :
      (∑ n ∈ Finset.Icc 1 (T - 1),
          ∑ p ∈ F,
            if shortNormAt a a' p ≤ n then
              (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0) ≤
        9 * (T : ℝ) * C := by
    calc
      (∑ n ∈ Finset.Icc 1 (T - 1),
          ∑ p ∈ F,
            if shortNormAt a a' p ≤ n then
              (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0)
          ≤ ∑ n ∈ Finset.Icc 1 (T - 1), (9 * C) := Finset.sum_le_sum hinner
      _ = ((Finset.Icc 1 (T - 1)).card : ℝ) * (9 * C) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (9 * C) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ 9 * C)
            have hcardI : (Finset.Icc 1 (T - 1)).card = T - 1 := by
              rw [Nat.card_Icc]
              omega
            rw [hcardI]
            have hleT : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by
              exact_mod_cast Nat.sub_le T 1
            exact hleT
      _ = 9 * (T : ℝ) * C := by ring
  have htotal :
      (∑ p ∈ F, (1 : ℝ) / (shortNormAt a a' p : ℝ)) ≤
        (F.card : ℝ) * (1 / (T : ℝ)) +
          ∑ n ∈ Finset.Icc 1 (T - 1),
            ∑ p ∈ F,
              if shortNormAt a a' p ≤ n then
                (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0 := by
    calc
      (∑ p ∈ F, (1 : ℝ) / (shortNormAt a a' p : ℝ))
          ≤ ∑ p ∈ F, ((1 : ℝ) / (T : ℝ) +
              ∑ n ∈ Finset.Icc 1 (T - 1),
                if shortNormAt a a' p ≤ n then
                  (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0) := hsum_pt
      _ = (∑ p ∈ F, (1 : ℝ) / (T : ℝ)) +
            ∑ p ∈ F, ∑ n ∈ Finset.Icc 1 (T - 1),
              if shortNormAt a a' p ≤ n then
                (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0 :=
            Finset.sum_add_distrib
      _ = (F.card : ℝ) * (1 / (T : ℝ)) +
            ∑ p ∈ F, ∑ n ∈ Finset.Icc 1 (T - 1),
              if shortNormAt a a' p ≤ n then
                (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (F.card : ℝ) * (1 / (T : ℝ)) +
            ∑ n ∈ Finset.Icc 1 (T - 1), ∑ p ∈ F,
              if shortNormAt a a' p ≤ n then
                (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0 := by
            rw [Finset.sum_comm]
  have hfinal :
      (∑ p ∈ F, (1 : ℝ) / (shortNormAt a a' p : ℝ)) ≤
        (F.card : ℝ) / (T : ℝ) + 9 * (T : ℝ) * C := by
    calc
      (∑ p ∈ F, (1 : ℝ) / (shortNormAt a a' p : ℝ))
          ≤ (F.card : ℝ) * (1 / (T : ℝ)) +
              ∑ n ∈ Finset.Icc 1 (T - 1),
                ∑ p ∈ F,
                  if shortNormAt a a' p ≤ n then
                    (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) else 0 := htotal
      _ ≤ (F.card : ℝ) * (1 / (T : ℝ)) + 9 * (T : ℝ) * C := by
            exact add_le_add le_rfl hsum_n
      _ = (F.card : ℝ) / (T : ℝ) + 9 * (T : ℝ) * C := by ring
  simpa [q, C] using hfinal

/-- Number of nonzero pairs in `[-B,B]^2` satisfying the congruence for
direction `(a,a')` modulo `p`, extended by `0` for non-prime `p`. -/
noncomputable def dirCountAt (B : ℕ) (a a' : ℤ) (p : ℕ) : ℕ :=
  if hp : p.Prime then
    dirCount p B (a : ZMod p) (a' : ZMod p)
  else 0

lemma dirCountAt_prime {B : ℕ} {a a' : ℤ} {p : ℕ} (hp : p.Prime) :
    dirCountAt B a a' p = dirCount p B (a : ZMod p) (a' : ZMod p) := by
  unfold dirCountAt
  rw [dite_eq_left hp]

lemma dirCountAt_le {p B : ℕ} {a a' : ℤ} (hp : p.Prime)
    (hcop : Nat.Coprime a.natAbs a'.natAbs) :
    (dirCountAt B a a' p : ℝ) ≤
      24 * (B : ℝ) ^ 2 / (p : ℝ) +
        6 * (B : ℝ) / (shortNormAt a a' p : ℝ) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hns : ((a : ZMod p), (a' : ZMod p)) ≠ (0, 0) :=
    zmod_pair_ne_zero_of_coprime hp hcop
  have h := dirCount_le_shortNorm (p := p) (H := B)
    (r := (a : ZMod p)) (s := (a' : ZMod p)) hns
  rw [dirCountAt_prime hp]
  have hs : shortNormAt a a' p =
      @shortNorm p ⟨hp.ne_zero⟩ (a : ZMod p) (a' : ZMod p) := shortNormAt_prime hp
  simpa [hs] using h

/-- Average of the lattice counts over `F` for a fixed primitive direction
with norm exceeding `T`. -/
lemma avg_dirCount_le {F : Finset ℕ} {p0 B T : ℕ} {a a' : ℤ}
    (hp0_two : 2 ≤ p0) (hFp : ∀ p ∈ F, p.Prime)
    (hFne : F.Nonempty) (hFge : ∀ p ∈ F, p0 ≤ p)
    (ha0 : 0 < a) (hcop : Nat.Coprime a.natAbs a'.natAbs)
    (hT1 : 1 ≤ T) (hTq : T < max a.natAbs a'.natAbs) :
    (∑ p ∈ F, (dirCountAt B a a' p : ℝ)) / (F.card : ℝ) ≤
      24 * (B : ℝ) ^ 2 / (p0 : ℝ) +
        6 * (B : ℝ) *
          (1 / (T : ℝ) +
            9 * (T : ℝ) *
              (Real.log (2 * (max a.natAbs a'.natAbs : ℝ) * (T : ℝ) + 1) /
                Real.log (p0 : ℝ)) / (F.card : ℝ)) := by
  classical
  have hp0pos : 0 < p0 := by omega
  have hFcard_pos : 0 < F.card := Finset.card_pos.mpr hFne
  have hFcardR : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFcard_pos
  have hp0R : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast hp0pos
  have hTposR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hz : (∑ p ∈ F, (dirCountAt B a a' p : ℝ)) ≤
      ∑ p ∈ F, (24 * (B : ℝ) ^ 2 / (p : ℝ) +
        6 * (B : ℝ) / (shortNormAt a a' p : ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    exact dirCountAt_le (hFp p hp) hcop
  have hz2 : (∑ p ∈ F, (24 * (B : ℝ) ^ 2 / (p : ℝ))) ≤
      (F.card : ℝ) * (24 * (B : ℝ) ^ 2 / (p0 : ℝ)) := by
    calc
      (∑ p ∈ F, (24 * (B : ℝ) ^ 2 / (p : ℝ)))
          ≤ ∑ _p ∈ F, (24 * (B : ℝ) ^ 2 / (p0 : ℝ)) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hFp p hp).pos
            have hpge : (p0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hFge p hp
            have hnum : (0 : ℝ) ≤ 24 * (B : ℝ) ^ 2 := by positivity
            rw [div_le_div_iff₀ hpR hp0R]
            have := mul_le_mul_of_nonneg_left hpge hnum
            linarith
      _ = (F.card : ℝ) * (24 * (B : ℝ) ^ 2 / (p0 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_eq : (∑ p ∈ F, (24 * (B : ℝ) ^ 2 / (p : ℝ) +
        6 * (B : ℝ) / (shortNormAt a a' p : ℝ))) =
      (∑ p ∈ F, 24 * (B : ℝ) ^ 2 / (p : ℝ)) +
        6 * (B : ℝ) * (∑ p ∈ F, 1 / (shortNormAt a a' p : ℝ)) := by
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hsumInv := sum_inv_shortNorm_le (F := F) (p0 := p0) (a := a) (a' := a')
    hp0_two hFp hFge ha0 hcop T hT1 hTq
  have hBnn : (0 : ℝ) ≤ 6 * (B : ℝ) := by positivity
  have htotal : (∑ p ∈ F, (dirCountAt B a a' p : ℝ)) ≤
      (F.card : ℝ) * (24 * (B : ℝ) ^ 2 / (p0 : ℝ)) +
        6 * (B : ℝ) * ((F.card : ℝ) / (T : ℝ) +
          9 * (T : ℝ) *
            (Real.log (2 * (max a.natAbs a'.natAbs : ℝ) * (T : ℝ) + 1) /
              Real.log (p0 : ℝ))) := by
    calc
      (∑ p ∈ F, (dirCountAt B a a' p : ℝ))
          ≤ ∑ p ∈ F, (24 * (B : ℝ) ^ 2 / (p : ℝ) +
              6 * (B : ℝ) / (shortNormAt a a' p : ℝ)) := hz
      _ = (∑ p ∈ F, 24 * (B : ℝ) ^ 2 / (p : ℝ)) +
            6 * (B : ℝ) * (∑ p ∈ F, 1 / (shortNormAt a a' p : ℝ)) := hsum_eq
      _ ≤ (F.card : ℝ) * (24 * (B : ℝ) ^ 2 / (p0 : ℝ)) +
            6 * (B : ℝ) * ((F.card : ℝ) / (T : ℝ) +
              9 * (T : ℝ) *
                (Real.log (2 * (max a.natAbs a'.natAbs : ℝ) * (T : ℝ) + 1) /
                  Real.log (p0 : ℝ))) := by
            apply add_le_add hz2
            apply mul_le_mul_of_nonneg_left hsumInv hBnn
  rw [div_le_iff₀ hFcardR]
  calc
    (∑ p ∈ F, (dirCountAt B a a' p : ℝ))
        ≤ (F.card : ℝ) * (24 * (B : ℝ) ^ 2 / (p0 : ℝ)) +
            6 * (B : ℝ) * ((F.card : ℝ) / (T : ℝ) +
              9 * (T : ℝ) *
                (Real.log (2 * (max a.natAbs a'.natAbs : ℝ) * (T : ℝ) + 1) /
                  Real.log (p0 : ℝ))) := htotal
    _ = (24 * (B : ℝ) ^ 2 / (p0 : ℝ) +
          6 * (B : ℝ) * (1 / (T : ℝ) +
            9 * (T : ℝ) *
              (Real.log (2 * (max a.natAbs a'.natAbs : ℝ) * (T : ℝ) + 1) /
                Real.log (p0 : ℝ)) / (F.card : ℝ))) * (F.card : ℝ) := by
          field_simp [ne_of_gt hFcardR]

end

end P312III
