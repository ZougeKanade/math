import P312III.Section7Prop71

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open Filter Finset Multiset

noncomputable section

lemma bad_filter {x : ℝ} {s : Multiset ℕ} (hb : P312.Bad x s)
    (f : ℕ → Prop) [DecidablePred f] : P312.Bad x (s.filter f) := by
  rintro ⟨u, hu, hlo, hhi⟩
  exact hb ⟨u, hu.trans (Multiset.filter_le f s), hlo, hhi⟩

lemma stable_filter {x : ℝ} {s : Multiset ℕ} (hs : P312.Stable x s)
    (f : ℕ → Prop) [DecidablePred f] : P312.Stable x (s.filter f) := by
  intro n hn
  obtain ⟨hm, hf⟩ := Multiset.mem_filter.mp hn
  rw [Multiset.count_filter_of_pos hf]
  exact hs n hm

lemma mass_filter_add_not (s : Multiset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    P312.mass (s.filter f) + P312.mass (s.filter fun n => ¬ f n) = P312.mass s := by
  have hadd : P312.mass (s.filter f + s.filter fun n => ¬ f n) =
      P312.mass (s.filter f) + P312.mass (s.filter fun n => ¬ f n) := by
    simp [P312.mass]
  rw [← hadd, Multiset.filter_add_not]

lemma count_filter_eq_of_mem {s : Multiset ℕ} {f : ℕ → Prop} [DecidablePred f] {p : ℕ}
    (hp : p ∈ s.filter f) : (s.filter f).count p = s.count p := by
  have hf : f p := (Multiset.mem_filter.mp hp).2
  exact Multiset.count_filter_of_pos hf

lemma mass_le_card_mul {s : Multiset ℕ} {B : ℝ}
    (h : ∀ p ∈ s.toFinset, (s.count p : ℝ) / (p : ℝ) ≤ B) :
    P312.mass s ≤ (s.toFinset.card : ℝ) * B := by
  rw [P312.mass_eq_count_sum]
  calc
    ∑ n ∈ s.toFinset, (s.count n : ℝ) / (n : ℝ) ≤ ∑ _n ∈ s.toFinset, B :=
      Finset.sum_le_sum fun p hp => h p hp
    _ = (s.toFinset.card : ℝ) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]

lemma N_ge_xpd_div_L {x : ℝ} (hLpos : 0 < L x) :
    x ^ (2 - delta) / L x ≤ (N x : ℝ) := by
  unfold N
  have h1 : x ^ (2 - delta) ≤ (Nat.ceil (x ^ (2 - delta)) : ℝ) := Nat.le_ceil _
  have h2 : x ^ (2 - delta) / L x ≤
      (Nat.ceil (x ^ (2 - delta)) : ℝ) / L x :=
    div_le_div_of_nonneg_right h1 hLpos.le
  exact h2.trans (Nat.le_ceil _)

lemma N_le_three_mul {x : ℝ} (hx1 : 1 ≤ x) (hLpos : 0 < L x) (hL1 : 1 ≤ L x) :
    (N x : ℝ) ≤ 3 * x ^ (2 - delta) / L x := by
  have hx0 : 0 < x := by linarith
  let A : ℕ := Nat.ceil (x ^ (2 - delta))
  have hxpd_ge1 : (1 : ℝ) ≤ x ^ (2 - delta) :=
    Real.one_le_rpow hx1 (by unfold delta; norm_num)
  have hA_le : (A : ℝ) ≤ 2 * x ^ (2 - delta) := by
    have hceil_lt : (A : ℝ) < x ^ (2 - delta) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le _)
    linarith
  have harg_nonneg : 0 ≤ (A : ℝ) / L x :=
    div_nonneg (Nat.cast_nonneg _) hLpos.le
  have hN_lt : (N x : ℝ) < (A : ℝ) / L x + 1 := by
    unfold N
    exact Nat.ceil_lt_add_one harg_nonneg
  have hAdiv_le : (A : ℝ) / L x ≤ 2 * x ^ (2 - delta) / L x :=
    div_le_div_of_nonneg_right hA_le hLpos.le
  have hx_le_xpd : x ≤ x ^ (2 - delta) := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1
      (by unfold delta; norm_num : (1 : ℝ) ≤ 2 - delta)
    simpa [Real.rpow_one] using h
  have hL_le_x : L x ≤ x := by
    have h := Real.log_le_sub_one_of_pos hx0
    change Real.log x ≤ x
    linarith
  have hL_le_xpd : L x ≤ x ^ (2 - delta) := hL_le_x.trans hx_le_xpd
  have hquot_ge1 : (1 : ℝ) ≤ x ^ (2 - delta) / L x := by
    rw [le_div_iff₀ hLpos]
    simpa [mul_comm] using hL_le_xpd
  have hrewrite : 2 * x ^ (2 - delta) / L x = 2 * (x ^ (2 - delta) / L x) := by
    ring
  have hN_lt2 : (N x : ℝ) < 2 * (x ^ (2 - delta) / L x) + 1 := by
    linarith
  have hN_lt3 : (N x : ℝ) < 3 * (x ^ (2 - delta) / L x) := by linarith
  have hrewrite2 : 3 * (x ^ (2 - delta) / L x) = 3 * x ^ (2 - delta) / L x := by
    ring
  rw [← hrewrite2]
  exact le_of_lt hN_lt3

/-- Number of primes in a stable bad multiset with `w_p > log x / x` is at most
`(A_h+2) h^2`, obtained by reusing the strengthened Part I heavy-prime
estimate `heavy_card_both_uncond` and counting the primes below `h^2`
trivially. -/
lemma exists_support_primes_w_gt_bound :
    ∃ (Ah Xh : ℝ), 0 < Ah ∧ ∀ x : ℝ, Xh ≤ x → ∀ t : Multiset ℕ,
      P312.Bad x t → P312.Stable x t →
      ((t.filter (fun p => p.Prime ∧ L x / x < (t.count p : ℝ) / (p : ℝ))).toFinset.card : ℝ) ≤
        (Ah + 2) * (x / L x) ^ 2 := by
  obtain ⟨Ah, hAh, Xheavy, hHeavy⟩ := heavy_card_both_uncond
  refine ⟨Ah, max Xheavy (max (Real.exp 1) 2), hAh, ?_⟩
  intro x hx t hb hs
  obtain ⟨hxH, hxe⟩ := max_le_iff.mp hx
  obtain ⟨hxexp, hx2⟩ := max_le_iff.mp hxe
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxexp
    rwa [Real.log_exp] at h
  have hL1 : 1 ≤ L x := by simpa [L] using hlogx_ge1
  have hLpos : 0 < L x := lt_of_lt_of_le zero_lt_one hL1
  have hLleX : L x ≤ x := by
    have h := Real.log_le_sub_one_of_pos hx0
    change Real.log x ≤ x
    linarith
  have hge1 : 1 ≤ x / L x := by
    rw [le_div_iff₀ hLpos]
    simpa [mul_comm] using hLleX
  have hscale_ge1 : 1 ≤ P312.scale x := by
    unfold P312.scale
    change 1 ≤ (x / L x) ^ 2
    nlinarith [sq_nonneg (x / L x - 1), hge1]
  let w : ℕ → ℝ := fun p => (t.count p : ℝ) / (p : ℝ)
  let sW : Multiset ℕ := t.filter fun p => p.Prime ∧ L x / x < w p
  let sBig : Multiset ℕ :=
    t.filter fun p => p.Prime ∧ P312.scale x ≤ (p : ℝ) ∧ L x / x < w p
  have hBig_card : (sBig.toFinset.card : ℝ) ≤ Ah * (x / L x) ^ 2 := by
    apply hHeavy x hxH (x / L x) (P312.scale x) (Or.inl ⟨rfl, rfl⟩)
      sBig (bad_filter hb _) (stable_filter hs _)
    intro p hp
    obtain ⟨hpT, hpPrime, hscale, hw⟩ := Multiset.mem_filter.mp hp
    refine ⟨hpPrime, hscale, ?_⟩
    have hcount : sBig.count p = t.count p := count_filter_eq_of_mem hp
    have h1 : 1 / (x / L x) = L x / x := by field_simp [hLpos.ne']
    rw [h1, hcount]
    exact hw
  have hsub : sW.toFinset ⊆ sBig.toFinset ∪ Finset.range (Nat.ceil (P312.scale x)) := by
    intro p hpSup
    have hpW : p ∈ sW := Multiset.mem_toFinset.mp hpSup
    obtain ⟨hpT, hpPrime, hw⟩ := Multiset.mem_filter.mp hpW
    rw [Finset.mem_union]
    by_cases hsc : P312.scale x ≤ (p : ℝ)
    · exact Or.inl (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
        ⟨hpT, hpPrime, hsc, hw⟩))
    · exact Or.inr (by
        have hp_lt : (p : ℝ) < P312.scale x := lt_of_not_ge hsc
        have hscale_le_ceil : P312.scale x ≤ (Nat.ceil (P312.scale x) : ℝ) := Nat.le_ceil _
        have hp_lt_ceil_real : (p : ℝ) < (Nat.ceil (P312.scale x) : ℝ) :=
          lt_of_lt_of_le hp_lt hscale_le_ceil
        have hp_lt_ceil_nat : p < Nat.ceil (P312.scale x) := by exact_mod_cast hp_lt_ceil_real
        exact Finset.mem_range.mpr hp_lt_ceil_nat)
  have hceil_le : ((Finset.range (Nat.ceil (P312.scale x))).card : ℝ) ≤ 2 * P312.scale x := by
    rw [Finset.card_range]
    have hscale_nonneg : 0 ≤ P312.scale x := le_trans zero_le_one hscale_ge1
    have hceil_lt : ((Nat.ceil (P312.scale x) : ℕ) : ℝ) < P312.scale x + 1 :=
      Nat.ceil_lt_add_one hscale_nonneg
    push_cast at hceil_lt ⊢
    nlinarith [hscale_ge1]
  have hcard_le_nat : sW.toFinset.card ≤ sBig.toFinset.card +
      (Finset.range (Nat.ceil (P312.scale x))).card := by
    calc
      sW.toFinset.card ≤ (sBig.toFinset ∪ Finset.range (Nat.ceil (P312.scale x))).card :=
        Finset.card_le_card hsub
      _ ≤ sBig.toFinset.card + (Finset.range (Nat.ceil (P312.scale x))).card :=
        Finset.card_union_le _ _
  have hcard_le : (sW.toFinset.card : ℝ) ≤
      Ah * (x / L x) ^ 2 + 2 * P312.scale x := by
    have hnat : (sW.toFinset.card : ℝ) ≤
        (sBig.toFinset.card : ℝ) +
          ((Finset.range (Nat.ceil (P312.scale x))).card : ℝ) := by
      exact_mod_cast hcard_le_nat
    linarith [hBig_card, hceil_le]
  have hscale_eq : P312.scale x = (x / L x) ^ 2 := rfl
  rw [hscale_eq] at hcard_le
  nlinarith

/-- If no admissible configuration exists eventually under `Prop71 + Hyp76`,
then a compressed `Bad` multiset has mass at most `C x^{2-δ}`. -/
lemma compressed_mass_bound
    (hNo : ∀ᶠ x : ℝ in atTop, ∀ E : Finset ℕ, Config x E →
      ∀ b : ℕ → ℕ, (∀ p ∈ E, alpha x ≤ (b p : ℝ) / (p : ℝ)) →
        Avoids x E b → False) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ t : Multiset ℕ,
      P312.Bad x t → P312.Stable x t →
      P312.mass t ≤ C * x ^ (2 - delta) := by
  classical
  obtain ⟨Ccomp, hCcomp, Xcomp, hComp⟩ := P312.composite_bound
  obtain ⟨Clight, hClight, Xlight, hLight⟩ := P312.light_prime P312.common_interval
  obtain ⟨Ah, XhSupp, hAh, hSuppBound⟩ := exists_support_primes_w_gt_bound
  obtain ⟨Xprime, hPrime⟩ := P312.prime_set_bound
  let C : ℝ := Ccomp + Clight + Ah + 20
  have hCpos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hCpos, ?_⟩
  let X0 : ℝ := max Xcomp (max Xlight (max XhSupp (max Xprime (max 1 (Real.exp 1)))))
  filter_upwards [hNo, eventually_ge_atTop X0, eventually_one_le_x,
      eventually_L_ge_one, eventually_L_pos]
    with x hNox hxT hx1 hL1 hLpos
  intro t hb hs
  obtain ⟨hxcomp, hxrest⟩ := max_le_iff.mp hxT
  obtain ⟨hxlight, hxrest2⟩ := max_le_iff.mp hxrest
  obtain ⟨hxsupp, hxrest3⟩ := max_le_iff.mp hxrest2
  obtain ⟨hxprime, hxrest4⟩ := max_le_iff.mp hxrest3
  obtain ⟨hx1b, hxexp⟩ := max_le_iff.mp hxrest4
  have hx0 : 0 < x := by linarith
  have hdelta_pos : 0 < delta := delta_pos
  have hdelta_le : delta ≤ 1 := by unfold delta; norm_num
  have hx_le_xpd : x ≤ x ^ (2 - delta) := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1
      (by unfold delta; norm_num : (1 : ℝ) ≤ 2 - delta)
    simpa [Real.rpow_one] using h
  have hxpd_nonneg : 0 ≤ x ^ (2 - delta) := Real.rpow_nonneg hx0.le _
  have halpha_pos : 0 < alpha x := by
    unfold alpha
    exact Real.rpow_pos_of_pos hx0 _
  let w : ℕ → ℝ := fun p => (t.count p : ℝ) / (p : ℝ)
  let sPrime : Multiset ℕ := t.filter fun n => n.Prime
  let sComp : Multiset ℕ := t.filter fun n => ¬ n.Prime
  let sLight : Multiset ℕ := sPrime.filter fun p => w p ≤ L x / x
  let sRest : Multiset ℕ := sPrime.filter fun p => ¬ (w p ≤ L x / x)
  let sLow : Multiset ℕ := sRest.filter fun p => w p < alpha x
  let sHigh : Multiset ℕ := sRest.filter fun p => ¬ (w p < alpha x)
  let cut : ℝ := (N x : ℝ) * (L x) ^ 2
  let sMed : Multiset ℕ := sHigh.filter fun p => (p : ℝ) < cut
  let sTop : Multiset ℕ := sHigh.filter fun p => ¬ ((p : ℝ) < cut)
  have hsPrime : P312.Stable x sPrime := by
    simpa [sPrime] using stable_filter hs (fun n : ℕ => n.Prime)
  have hbPrime : P312.Bad x sPrime := by
    simpa [sPrime] using bad_filter hb (fun n : ℕ => n.Prime)
  have hsLight : P312.Stable x sLight := by
    simpa [sLight] using stable_filter hsPrime (fun p => w p ≤ L x / x)
  have hbLight : P312.Bad x sLight := by
    simpa [sLight] using bad_filter hbPrime (fun p => w p ≤ L x / x)
  have hsRest : P312.Stable x sRest := by
    simpa [sRest] using stable_filter hsPrime (fun p => ¬ (w p ≤ L x / x))
  have hsLow : P312.Stable x sLow := by
    simpa [sLow] using stable_filter hsRest (fun p => w p < alpha x)
  have hsHigh : P312.Stable x sHigh := by
    simpa [sHigh] using stable_filter hsRest (fun p => ¬ (w p < alpha x))
  have hsMed : P312.Stable x sMed := by
    simpa [sMed] using stable_filter hsHigh (fun p => (p : ℝ) < cut)
  have hsTop : P312.Stable x sTop := by
    simpa [sTop] using stable_filter hsHigh (fun p => ¬ ((p : ℝ) < cut))
  have hComp_le : P312.mass sComp ≤ Ccomp * x := by
    have h := hComp x hxcomp sComp (bad_filter hb (fun n => ¬ n.Prime))
      (stable_filter hs (fun n => ¬ n.Prime))
      (by intro n hn; exact (Multiset.mem_filter.mp hn).2)
    simpa using h
  have hLight_le : P312.mass sLight ≤ Clight * x := by
    apply hLight x hxlight sLight hbLight
    refine ⟨hsLight, ?_⟩
    intro p hp
    obtain ⟨hpPrimeMem, hlightPred⟩ := Multiset.mem_filter.mp hp
    have hpPrime : p.Prime := (Multiset.mem_filter.mp hpPrimeMem).2
    refine ⟨hpPrime, ?_⟩
    have hc1 : sLight.count p = sPrime.count p := count_filter_eq_of_mem hp
    have hc2 : sPrime.count p = t.count p := count_filter_eq_of_mem hpPrimeMem
    have hcount : sLight.count p = t.count p := hc1.trans hc2
    change (sLight.count p : ℝ) / (p : ℝ) ≤ L x / x
    rw [hcount]
    exact hlightPred
  have hRest_supp : (sRest.toFinset.card : ℝ) ≤ (Ah + 2) * (x / L x) ^ 2 := by
    let sW : Multiset ℕ := t.filter fun p => p.Prime ∧ L x / x < w p
    have hsub : sRest.toFinset ⊆ sW.toFinset := by
      intro p hp
      have hpR : p ∈ sRest := Multiset.mem_toFinset.mp hp
      obtain ⟨hpPrimeMem, hnotLight⟩ := Multiset.mem_filter.mp hpR
      obtain ⟨hpT, hpPrime⟩ := Multiset.mem_filter.mp hpPrimeMem
      exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
        ⟨hpT, hpPrime, lt_of_not_ge hnotLight⟩)
    have hle := Finset.card_le_card hsub
    have hleR : (sRest.toFinset.card : ℝ) ≤ (sW.toFinset.card : ℝ) := by
      exact_mod_cast hle
    have hW : (sW.toFinset.card : ℝ) ≤ (Ah + 2) * (x / L x) ^ 2 := by
      dsimp [sW, w]
      exact hSuppBound x hxsupp t hb hs
    exact hleR.trans hW
  have hLow_mass : P312.mass sLow ≤ (sRest.toFinset.card : ℝ) * alpha x := by
    calc
      P312.mass sLow ≤ (sLow.toFinset.card : ℝ) * alpha x := by
        apply mass_le_card_mul
        intro p hpSup
        have hmemLow : p ∈ sLow := Multiset.mem_toFinset.mp hpSup
        obtain ⟨hpRest, hltAlpha⟩ := Multiset.mem_filter.mp hmemLow
        obtain ⟨hpPrimeMem, _⟩ := Multiset.mem_filter.mp hpRest
        have hc1 : sLow.count p = sRest.count p := count_filter_eq_of_mem hmemLow
        have hc2 : sRest.count p = sPrime.count p := count_filter_eq_of_mem hpRest
        have hc3 : sPrime.count p = t.count p := count_filter_eq_of_mem hpPrimeMem
        have hcount : sLow.count p = t.count p := hc1.trans (hc2.trans hc3)
        change (sLow.count p : ℝ) / (p : ℝ) ≤ alpha x
        rw [hcount]
        exact le_of_lt hltAlpha
      _ ≤ (sRest.toFinset.card : ℝ) * alpha x := by
        apply mul_le_mul_of_nonneg_right _ halpha_pos.le
        have hsub : sLow.toFinset ⊆ sRest.toFinset := by
          intro p hp
          have hpLow : p ∈ sLow := Multiset.mem_toFinset.mp hp
          exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp hpLow).1
        have hc := Finset.card_le_card hsub
        exact_mod_cast hc
  have hh_alpha_le : (x / L x) ^ 2 * alpha x ≤ x ^ (2 - delta) := by
    have hsq_eq : (x / L x) ^ 2 * alpha x =
        (x ^ 2 * alpha x) * ((L x) ^ 2)⁻¹ := by
      field_simp [hLpos.ne']
    have hL2_ge1 : (1 : ℝ) ≤ (L x) ^ 2 := by nlinarith [hL1]
    have hinv : ((L x) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL2_ge1
    have hx2alpha_nn : 0 ≤ x ^ 2 * alpha x := by
      have hx2nn : 0 ≤ x ^ 2 := sq_nonneg x
      positivity
    have hstep1 : (x / L x) ^ 2 * alpha x ≤ x ^ 2 * alpha x := by
      rw [hsq_eq]
      simpa using mul_le_mul_of_nonneg_left hinv hx2alpha_nn
    have hstep2 : x ^ 2 * alpha x = x ^ (2 - 2 * delta) := by
      unfold alpha
      have hx2r : x ^ 2 = x ^ (2 : ℝ) := (Real.rpow_natCast x 2).symm
      rw [hx2r]
      have hexp : (2 : ℝ) + (-(2 * delta)) = 2 - 2 * delta := by ring
      rw [← Real.rpow_add hx0, hexp]
    have hstep3 : x ^ (2 - 2 * delta) ≤ x ^ (2 - delta) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact hstep1.trans (by rw [hstep2]; exact hstep3)
  have hLow_final : P312.mass sLow ≤ (Ah + 2) * x ^ (2 - delta) := by
    have h1 : P312.mass sLow ≤ (Ah + 2) * ((x / L x) ^ 2 * alpha x) := by
      have h := hLow_mass.trans (mul_le_mul_of_nonneg_right hRest_supp halpha_pos.le)
      linarith [mul_assoc (Ah + 2) ((x / L x) ^ 2) (alpha x)]
    have h2 : (Ah + 2) * ((x / L x) ^ 2 * alpha x) ≤
        (Ah + 2) * x ^ (2 - delta) := by
      apply mul_le_mul_of_nonneg_left hh_alpha_le
      linarith
    exact h1.trans h2
  have hN_ge := N_ge_xpd_div_L (x := x) hLpos
  have hcut_ge1 : x ^ (2 - delta) * L x ≤ cut := by
    have hmul := mul_le_mul_of_nonneg_right hN_ge (sq_nonneg (L x))
    dsimp [cut]
    have heq : x ^ (2 - delta) / L x * (L x) ^ 2 = x ^ (2 - delta) * L x := by
      field_simp [hLpos.ne']
    rwa [heq] at hmul
  have hcut_ge_xpd : x ^ (2 - delta) ≤ cut := by
    have hxpd_pos : 0 < x ^ (2 - delta) := Real.rpow_pos_of_pos hx0 _
    nlinarith [hcut_ge1, hL1, hxpd_pos]
  have hcut_ge_X : Xprime ≤ cut := hxprime.trans (hx_le_xpd.trans hcut_ge_xpd)
  have hlogcut_ge : L x ≤ Real.log cut := by
    have hprod_pos : 0 < x ^ (2 - delta) * L x :=
      mul_pos (Real.rpow_pos_of_pos hx0 _) hLpos
    have hlog_le := Real.log_le_log hprod_pos hcut_ge1
    have hlog_prod : Real.log (x ^ (2 - delta) * L x) =
        (2 - delta) * L x + Real.log (L x) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne' hLpos.ne']
      rw [Real.log_rpow hx0]
      rfl
    have hlogLnn : 0 ≤ Real.log (L x) := Real.log_nonneg hL1
    have hcoef : (1 : ℝ) ≤ 2 - delta := by linarith
    have hprod_ge : L x ≤ (2 - delta) * L x + Real.log (L x) := by
      have := mul_le_mul_of_nonneg_right hcoef hLpos.le
      linarith
    linarith
  have hMed_mass : P312.mass sMed ≤ 3 * (N x : ℝ) * L x := by
    have hmass_le_supp : P312.mass sMed ≤ (sMed.toFinset.card : ℝ) :=
      P312.mass_le_card_support hsMed
    have hcard_bound : (sMed.toFinset.card : ℝ) ≤ 3 * cut / Real.log cut := by
      apply hPrime cut hcut_ge_X sMed.toFinset
      intro p hpSup
      have hpMed : p ∈ sMed := Multiset.mem_toFinset.mp hpSup
      obtain ⟨hpHigher, hp_lt_cut⟩ := Multiset.mem_filter.mp hpMed
      obtain ⟨hpRest, _⟩ := Multiset.mem_filter.mp hpHigher
      obtain ⟨hpPrimeMem, _⟩ := Multiset.mem_filter.mp hpRest
      have hpPrime : p.Prime := (Multiset.mem_filter.mp hpPrimeMem).2
      exact ⟨hpPrime, le_of_lt hp_lt_cut⟩
    have hcut_nonneg : 0 ≤ cut := by
      dsimp [cut]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hdiv_le : 3 * cut / Real.log cut ≤ 3 * cut / L x := by
      apply div_le_div_of_nonneg_left ?_ hLpos hlogcut_ge
      positivity
    have hcut_eq : cut = (N x : ℝ) * (L x) ^ 2 := rfl
    calc
      P312.mass sMed ≤ (sMed.toFinset.card : ℝ) := hmass_le_supp
      _ ≤ 3 * cut / Real.log cut := hcard_bound
      _ ≤ 3 * cut / L x := hdiv_le
      _ = 3 * (N x : ℝ) * L x := by
        rw [hcut_eq]
        field_simp [hLpos.ne']
  have hTop_mass : P312.mass sTop ≤ (N x : ℝ) := by
    have hmass_le_supp : P312.mass sTop ≤ (sTop.toFinset.card : ℝ) :=
      P312.mass_le_card_support hsTop
    have hcard_lt : sTop.toFinset.card < N x := by
      by_contra hnot
      have hle : N x ≤ sTop.toFinset.card := le_of_not_gt hnot
      obtain ⟨E, hEsub, hEcard⟩ :=
        Finset.exists_subset_card_eq (s := sTop.toFinset) hle
      have hEprimes : ∀ p ∈ E, p.Prime := by
        intro p hp
        have hpSup := hEsub hp
        have hpTop : p ∈ sTop := Multiset.mem_toFinset.mp hpSup
        obtain ⟨hpHigher, _⟩ := Multiset.mem_filter.mp hpTop
        obtain ⟨hpRest, _⟩ := Multiset.mem_filter.mp hpHigher
        obtain ⟨hpPrimeMem, _⟩ := Multiset.mem_filter.mp hpRest
        exact (Multiset.mem_filter.mp hpPrimeMem).2
      have hEcfg : Config x E := by
        refine ⟨hx0, hEprimes, ?_, ?_⟩
        · rw [hEcard]
        · intro p hp
          have hpSup := hEsub hp
          have hpTop : p ∈ sTop := Multiset.mem_toFinset.mp hpSup
          obtain ⟨hpHigher, hp_not_lt⟩ := Multiset.mem_filter.mp hpTop
          have hp_ge_cut : cut ≤ (p : ℝ) := le_of_not_gt hp_not_lt
          simpa [cut] using hp_ge_cut
      have hb_alpha : ∀ p ∈ E, alpha x ≤ (t.count p : ℝ) / (p : ℝ) := by
        intro p hp
        have hpSup := hEsub hp
        have hpTop : p ∈ sTop := Multiset.mem_toFinset.mp hpSup
        obtain ⟨hpHigher, _⟩ := Multiset.mem_filter.mp hpTop
        obtain ⟨_, hnot_lt_alpha⟩ := Multiset.mem_filter.mp hpHigher
        exact le_of_not_gt hnot_lt_alpha
      have havoid := avoids_of_bad (x := x) (t := t) (E := E) hb
      exact hNox E hEcfg (fun p => t.count p) hb_alpha havoid
    have hcard_le : (sTop.toFinset.card : ℝ) ≤ (N x : ℝ) := by
      exact_mod_cast (le_of_lt hcard_lt)
    exact hmass_le_supp.trans hcard_le
  have hN_upper := N_le_three_mul hx1 hLpos hL1
  have hNL_le : (N x : ℝ) * L x ≤ 3 * x ^ (2 - delta) := by
    calc
      (N x : ℝ) * L x ≤ (3 * x ^ (2 - delta) / L x) * L x :=
        mul_le_mul_of_nonneg_right hN_upper hLpos.le
      _ = 3 * x ^ (2 - delta) := by field_simp [hLpos.ne']
  have hN_le_xpd : (N x : ℝ) ≤ 3 * x ^ (2 - delta) := by
    have hL_inv_le1 : (L x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
    have hnn : 0 ≤ 3 * x ^ (2 - delta) := by positivity
    have hposL : 0 < L x := hLpos
    have hdiv_eq : 3 * x ^ (2 - delta) / L x = (3 * x ^ (2 - delta)) * (L x)⁻¹ := by
      rw [div_eq_mul_inv]
    have h1 : 3 * x ^ (2 - delta) / L x ≤ 3 * x ^ (2 - delta) := by
      rw [hdiv_eq]
      simpa using mul_le_mul_of_nonneg_left hL_inv_le1 hnn
    exact hN_upper.trans h1
  have hComp_final : P312.mass sComp ≤ Ccomp * x ^ (2 - delta) :=
    hComp_le.trans (mul_le_mul_of_nonneg_left hx_le_xpd hCcomp.le)
  have hLight_final : P312.mass sLight ≤ Clight * x ^ (2 - delta) :=
    hLight_le.trans (mul_le_mul_of_nonneg_left hx_le_xpd hClight.le)
  have hMed_final : P312.mass sMed ≤ 9 * x ^ (2 - delta) := by
    have hmed := hMed_mass
    have hNL := hNL_le
    have h3 : 3 * (N x : ℝ) * L x = 3 * ((N x : ℝ) * L x) := by ring
    rw [h3] at hmed
    nlinarith
  have hTop_final : P312.mass sTop ≤ 3 * x ^ (2 - delta) :=
    hTop_mass.trans hN_le_xpd
  have hsplit1 : P312.mass sPrime + P312.mass sComp = P312.mass t := by
    have h := mass_filter_add_not t (fun n : ℕ => n.Prime)
    simpa [sPrime, sComp] using h
  have hsplit2 : P312.mass sLight + P312.mass sRest = P312.mass sPrime := by
    have h := mass_filter_add_not sPrime (fun p => w p ≤ L x / x)
    simpa [sLight, sRest] using h
  have hsplit3 : P312.mass sLow + P312.mass sHigh = P312.mass sRest := by
    have h := mass_filter_add_not sRest (fun p => w p < alpha x)
    simpa [sLow, sHigh] using h
  have hsplit4 : P312.mass sMed + P312.mass sTop = P312.mass sHigh := by
    have h := mass_filter_add_not sHigh (fun p => (p : ℝ) < cut)
    simpa [sMed, sTop] using h
  have hmass_eq : P312.mass t =
      (P312.mass sComp + P312.mass sLight) +
        (P312.mass sLow + (P312.mass sMed + P312.mass sTop)) := by
    linarith [hsplit1, hsplit2, hsplit3, hsplit4]
  rw [hmass_eq]
  have hsum_bound :
      (P312.mass sComp + P312.mass sLight) +
        (P312.mass sLow + (P312.mass sMed + P312.mass sTop)) ≤
      C * x ^ (2 - delta) := by
    dsimp [C]
    nlinarith [hComp_final, hLight_final, hLow_final, hMed_final, hTop_final,
      hCcomp, hClight, hAh, hxpd_nonneg]
  exact hsum_bound

end

end P312III
