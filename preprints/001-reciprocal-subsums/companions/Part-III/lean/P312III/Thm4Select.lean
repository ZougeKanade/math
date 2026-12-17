import P312III.Thm4Pi
import P312III.Thm4High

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

open Finset Filter

noncomputable section

lemma card_ge_four_x_div_L {x : ℝ} {F : Finset ℕ} (hs : AnalyticSmall x)
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ)) :
    4 * x / L x + 2 ≤ (F.card : ℝ) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hF_ge_exp : x ^ (2 - delta) / (L x) ^ 4 ≤ (F.card : ℝ) := by
    have hRpos : 0 < (1 + (1 - delta)) * L x - 4 * Real.log (L x) := by
      have hlogL := hs.logL_le
      have hd1 : (0 : ℝ) ≤ 1 - delta := by have := delta_pos; unfold delta; norm_num
      have h1 : L x ≤ (1 + (1 - delta)) * L x := by
        have hnn : 0 ≤ (1 - delta) * L x := mul_nonneg hd1 (le_of_lt hLpos)
        have hrew : (1 + (1 - delta)) * L x = L x + (1 - delta) * L x := by ring
        rw [hrew]; linarith
      have h2 : 4 * Real.log (L x) ≤ 4 * (L x / 1000000000) := by linarith
      have h3 : 4 * (L x / 1000000000) ≤ L x / 2 := by linarith
      linarith
    have hlogpos : 0 < Real.log (F.card : ℝ) := lt_of_lt_of_le hRpos hMlo
    have hFpos : (0 : ℝ) < (F.card : ℝ) := by
      by_contra hnot
      have hle0 : (F.card : ℝ) ≤ 0 := le_of_not_gt hnot
      have hnn : 0 ≤ (F.card : ℝ) := Nat.cast_nonneg _
      have h0 : (F.card : ℝ) = 0 := le_antisymm hle0 hnn
      rw [h0] at hlogpos; simp at hlogpos
    have hFge := Real.exp_le_exp.mpr hMlo
    rw [Real.exp_log hFpos] at hFge
    have hexp_eq : Real.exp ((1 + (1 - delta)) * L x - 4 * Real.log (L x)) =
        x ^ (2 - delta) / (L x) ^ 4 := by
      have hE : (1 + (1 - delta)) * L x = (2 - delta) * L x := by ring
      have h4 : (4 : ℝ) * Real.log (L x) = (4 : ℕ) * Real.log (L x) := by push_cast; ring
      rw [hE, Real.exp_sub, h4, Real.exp_nat_mul, Real.exp_log hLpos,
        ← log_rpow_x_eq hx0, Real.exp_log (Real.rpow_pos_of_pos hx0 _)]
    rwa [hexp_eq] at hFge
  have hlogterms := x_rpow_ge_log_terms hs
  have hL4pos : (0 : ℝ) < (L x) ^ 4 := by positivity
  have hXge : 4 * x / L x + 2 ≤ x ^ (2 - delta) / (L x) ^ 4 := by
    rw [le_div_iff₀ hL4pos]
    have heq : (4 * x / L x + 2) * (L x) ^ 4 = 4 * x * (L x) ^ 3 + 2 * (L x) ^ 4 := by
      field_simp [ne_of_gt hLpos]
    rw [heq]
    have h1 := hlogterms.1; have h2 := hlogterms.2; linarith
  exact le_trans hXge hF_ge_exp

noncomputable def badExactSubsets (x : ℝ) (F : Finset ℕ) (p0 : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (F.powersetCard (nSample x p0)).filter fun S =>
    ∃ l, 1 ≤ l ∧ l ≤ Nat.floor (beta * (nSample x p0 : ℝ)) ∧
      ∃ U ∈ exactShortSets x F (Bbox x p0) l, U ⊆ S

lemma card_badExactSubsets_lt {x : ℝ} {F : Finset ℕ} {p0 : ℕ}
    (hs : AnalyticSmall x)
    (hFp : ∀ p ∈ F, p.Prime) (hFne : F.Nonempty)
    (hp0F : p0 ∈ F) (hmin : ∀ p ∈ F, p0 ≤ p)
    (hFlt : ∀ p ∈ F, p < 2 * p0)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ))
    (hMhi : Real.log (F.card : ℝ) ≤ (1 + (1 - delta)) * L x)
    (hγhi : gammaOf x p0 ≤ 2.34) :
    (badExactSubsets x F p0).card < Nat.choose F.card (nSample x p0) := by
  classical
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set n : ℕ := nSample x p0
  have hns_le : (n : ℝ) ≤ 2 * x / L x := by
    dsimp [n]; exact nSample_le_two hs hp0dom hγhi
  have hns_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hFbig : 4 * x / L x + 2 ≤ (F.card : ℝ) := card_ge_four_x_div_L hs hMlo
  have hxLnn : 0 ≤ 2 * x / L x := by positivity
  have hn_le_F : n ≤ F.card := by
    have h1 : (n : ℝ) ≤ (F.card : ℝ) := by
      have h4 : 2 * x / L x ≤ 4 * x / L x + 2 := by
        have heq : 4 * x / L x = 2 * (2 * x / L x) := by
          field_simp [ne_of_gt hLpos]; ring
        linarith
      linarith [hns_le, h4, hFbig]
    exact_mod_cast h1
  have hchoose_n_pos : (0 : ℝ) < (Nat.choose F.card n : ℝ) := by
    apply Nat.cast_pos.mpr; exact Nat.choose_pos hn_le_F
  set Lmax : ℕ := Nat.floor (beta * (n : ℝ))
  let Dfun : ℕ → Finset (Finset ℕ) := fun l => exactShortSets x F (Bbox x p0) l
  let BadL : ℕ → Finset (Finset ℕ) := fun l =>
    (F.powersetCard n).filter (fun S => ∃ U ∈ Dfun l, U ⊆ S)
  let Bad : Finset (Finset ℕ) := badExactSubsets x F p0
  have hBad_sub : Bad ⊆ (Finset.Icc 1 Lmax).biUnion BadL := by
    intro S hS
    dsimp [Bad] at hS
    rw [badExactSubsets, Finset.mem_filter] at hS
    rcases hS.2 with ⟨l, hl1, hlL, U, hU, hUS⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨l, Finset.mem_Icc.mpr ⟨hl1, hlL⟩, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hS.1, U, hU, hUS⟩
  have hcard_bad_le_sum : Bad.card ≤ ∑ l ∈ Finset.Icc 1 Lmax, (BadL l).card := by
    calc Bad.card ≤ ((Finset.Icc 1 Lmax).biUnion BadL).card := Finset.card_le_card hBad_sub
      _ ≤ ∑ l ∈ Finset.Icc 1 Lmax, (BadL l).card := Finset.card_biUnion_le
  have hLmax_le : (Lmax : ℝ) ≤ beta * (n : ℝ) := by
    dsimp [Lmax]
    exact Nat.floor_le (by have := delta_pos; unfold beta; positivity)
  have hBadL_card : ∀ l ∈ Finset.Icc 1 Lmax,
      (BadL l).card ≤ (Dfun l).card * Nat.choose (F.card - l) (n - l) := by
    intro l hlI
    have hl := Finset.mem_Icc.mp hlI
    have hl_le_n : l ≤ n := by
      have hl_beta1 : (l : ℝ) ≤ beta * (n : ℝ) := by
        have h1 : (l : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast hl.2
        linarith
      have hb1 : beta ≤ 1 := by unfold beta; norm_num
      have hmul := mul_le_mul_of_nonneg_right hb1 hns_nn
      have h2 : (l : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast h2
    have hBadL_eq : BadL l = (Dfun l).biUnion
        (fun U => (F.powersetCard n).filter (fun S => U ⊆ S)) := by
      ext S
      constructor
      · intro hS
        dsimp [BadL] at hS
        rw [Finset.mem_filter] at hS
        rcases hS.2 with ⟨U, hU, hUS⟩
        exact Finset.mem_biUnion.mpr ⟨U, hU, by rw [Finset.mem_filter]; exact ⟨hS.1, hUS⟩⟩
      · intro hS
        rcases Finset.mem_biUnion.mp hS with ⟨U, hU, hSU⟩
        rw [Finset.mem_filter] at hSU
        dsimp [BadL]
        rw [Finset.mem_filter]
        exact ⟨hSU.1, U, hU, hSU.2⟩
    rw [hBadL_eq]
    have hbi := Finset.card_biUnion_le (s := Dfun l)
      (t := fun U => (F.powersetCard n).filter (fun S => U ⊆ S))
    have hterm : ∀ U ∈ Dfun l,
        ((F.powersetCard n).filter (fun S => U ⊆ S)).card =
          Nat.choose (F.card - l) (n - l) := by
      intro U hU
      have hU' : U ∈ exactShortSets x F (Bbox x p0) l := hU
      have hUf := Finset.mem_filter.mp hU'
      have hUpow := Finset.mem_powersetCard.mp hUf.1
      have h := Finset.card_filter_powersetCard_subset (s := U) (t := F) (n := n)
        hUpow.1 (by omega : U.card ≤ n)
      rw [hUpow.2] at h
      exact h
    have hconst : (∑ U ∈ Dfun l, ((F.powersetCard n).filter (fun S => U ⊆ S)).card) =
        (Dfun l).card * Nat.choose (F.card - l) (n - l) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    linarith [hbi, hconst]
  have hterm_bound : ∀ l ∈ Finset.Icc 1 Lmax,
      ((BadL l).card : ℝ) ≤
        (Nat.choose F.card n : ℝ) * (Nat.choose n l : ℝ) *
          Real.exp (-(1 / 100000000 : ℝ) * x) := by
    intro l hlI
    have hl := Finset.mem_Icc.mp hlI
    have hl1 : 1 ≤ l := hl.1
    have hl_le_n : l ≤ n := by
      have hl_beta1 : (l : ℝ) ≤ beta * (n : ℝ) := by
        have h1 : (l : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast hl.2
        linarith
      have hb1 : beta ≤ 1 := by unfold beta; norm_num
      have hmul := mul_le_mul_of_nonneg_right hb1 hns_nn
      have h2 : (l : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast h2
    have hl_le_F : l ≤ F.card := le_trans hl_le_n hn_le_F
    have hl_beta : (l : ℝ) ≤ beta * (nSample x p0 : ℝ) := by
      have h1 : (l : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast hl.2
      dsimp [n] at h1 hLmax_le
      linarith
    have hprob := exactShortSets_prob_bound (C1 := 1) (x := x) (F := F) (p0 := p0) (l := l)
      hs hFp hFne hp0F hmin hFlt hp0dom hMlo hMhi hγhi hl1 hl_beta
    have hchoose_l_pos : (0 : ℝ) < (Nat.choose F.card l : ℝ) := by
      apply Nat.cast_pos.mpr; exact Nat.choose_pos hl_le_F
    have hDle : ((Dfun l).card : ℝ) ≤
        (Nat.choose F.card l : ℝ) * Real.exp (-(1 / 100000000 : ℝ) * x) := by
      calc ((Dfun l).card : ℝ)
          = (((Dfun l).card : ℝ) / (Nat.choose F.card l : ℝ)) *
              (Nat.choose F.card l : ℝ) := by field_simp [ne_of_gt hchoose_l_pos]
        _ ≤ Real.exp (-(1 / 100000000 : ℝ) * x) * (Nat.choose F.card l : ℝ) :=
              mul_le_mul_of_nonneg_right hprob (le_of_lt hchoose_l_pos)
        _ = (Nat.choose F.card l : ℝ) * Real.exp (-(1 / 100000000 : ℝ) * x) := by ring
    have hBL := hBadL_card l hlI
    have hBLR : ((BadL l).card : ℝ) ≤
        ((Dfun l).card : ℝ) * (Nat.choose (F.card - l) (n - l) : ℝ) := by
      exact_mod_cast hBL
    have hmul : ((Dfun l).card : ℝ) * (Nat.choose (F.card - l) (n - l) : ℝ) ≤
        ((Nat.choose F.card l : ℝ) * Real.exp (-(1 / 100000000 : ℝ) * x)) *
          (Nat.choose (F.card - l) (n - l) : ℝ) :=
      mul_le_mul_of_nonneg_right hDle (Nat.cast_nonneg _)
    have hid : (Nat.choose F.card l : ℝ) * (Nat.choose (F.card - l) (n - l) : ℝ) =
        (Nat.choose F.card n : ℝ) * (Nat.choose n l : ℝ) := by
      have h := Nat.choose_mul (n := F.card) (k := n) (s := l) hl_le_n
      have hcast := congrArg (fun m : ℕ => (m : ℝ)) h
      push_cast at hcast
      exact hcast.symm
    calc ((BadL l).card : ℝ)
        ≤ ((Dfun l).card : ℝ) * (Nat.choose (F.card - l) (n - l) : ℝ) := hBLR
      _ ≤ ((Nat.choose F.card l : ℝ) * Real.exp (-(1 / 100000000 : ℝ) * x)) *
            (Nat.choose (F.card - l) (n - l) : ℝ) := hmul
      _ = (Nat.choose F.card n : ℝ) * (Nat.choose n l : ℝ) *
            Real.exp (-(1 / 100000000 : ℝ) * x) := by rw [← hid]; ring
  have hstep1 : (Bad.card : ℝ) ≤
      ∑ l ∈ Finset.Icc 1 Lmax, ((BadL l).card : ℝ) := by
    exact_mod_cast hcard_bad_le_sum
  have hstep2 : (∑ l ∈ Finset.Icc 1 Lmax, ((BadL l).card : ℝ)) ≤
      ∑ l ∈ Finset.Icc 1 Lmax,
        ((Nat.choose F.card n : ℝ) * (Nat.choose n l : ℝ) *
          Real.exp (-(1 / 100000000 : ℝ) * x)) :=
    Finset.sum_le_sum hterm_bound
  have hsum_choose : (∑ l ∈ Finset.Icc 1 Lmax, (Nat.choose n l : ℝ)) ≤ (2 : ℝ) ^ n := by
    have hsub : (∑ l ∈ Finset.Icc 1 Lmax, (Nat.choose n l : ℝ)) ≤
        ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        rw [Finset.mem_Icc] at hl
        have hlLmax : l ≤ Lmax := hl.2
        have hLmaxn : Lmax ≤ n := by
          have h1 : (Lmax : ℝ) ≤ beta * (n : ℝ) := hLmax_le
          have hb1 : beta ≤ 1 := by unfold beta; norm_num
          have h2 : beta * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hb1 hns_nn
          have h3 : (Lmax : ℝ) ≤ (n : ℝ) := by linarith
          exact_mod_cast h3
        rw [Finset.mem_range]; omega
      · intro l hl hnot
        exact Nat.cast_nonneg _
    have htotal : (∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℝ)) = (2 : ℝ) ^ n := by
      have hnat := Nat.sum_range_choose n
      have hcast := congrArg (fun m : ℕ => (m : ℝ)) hnat
      simpa [Nat.cast_sum, Nat.cast_pow] using hcast
    linarith
  have hstep3 : (∑ l ∈ Finset.Icc 1 Lmax,
        ((Nat.choose F.card n : ℝ) * (Nat.choose n l : ℝ) *
          Real.exp (-(1 / 100000000 : ℝ) * x))) ≤
      (Nat.choose F.card n : ℝ) * Real.exp (-(1 / 100000000 : ℝ) * x) * (2 : ℝ) ^ n := by
    have hfac : (∑ l ∈ Finset.Icc 1 Lmax,
          ((Nat.choose F.card n : ℝ) * (Nat.choose n l : ℝ) *
            Real.exp (-(1 / 100000000 : ℝ) * x))) =
        ((Nat.choose F.card n : ℝ) * Real.exp (-(1 / 100000000 : ℝ) * x)) *
          (∑ l ∈ Finset.Icc 1 Lmax, (Nat.choose n l : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl; ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hsum_choose (by positivity)
  have hnlog_lt : (n : ℝ) * Real.log 2 < (1 / 100000000 : ℝ) * x := by
    have h1 : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2le hns_nn
    have h2 : (n : ℝ) ≤ 2 * x / L x := hns_le
    have h3 : 2 * x / L x ≤ (1 / 200000000 : ℝ) * x := by
      have hcoef : (2 : ℝ) / L x ≤ 1 / 200000000 := by
        rw [div_le_iff₀ hLpos]; nlinarith [hLbig]
      have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hx0)
      have heq : (2 / L x) * x = 2 * x / L x := by field_simp [ne_of_gt hLpos]
      linarith
    nlinarith
  have hpow_eq : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hprod_lt : (2 : ℝ) ^ n * Real.exp (-(1 / 100000000 : ℝ) * x) < 1 := by
    calc (2 : ℝ) ^ n * Real.exp (-(1 / 100000000 : ℝ) * x)
        = Real.exp ((n : ℝ) * Real.log 2) *
            Real.exp (-(1 / 100000000 : ℝ) * x) := by rw [hpow_eq]
      _ = Real.exp ((n : ℝ) * Real.log 2 + (-(1 / 100000000 : ℝ) * x)) := by
            rw [Real.exp_add]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith [hnlog_lt])
      _ = 1 := Real.exp_zero
  have hbad_final : (Bad.card : ℝ) < (Nat.choose F.card n : ℝ) := by
    have h01 : (Bad.card : ℝ) ≤
        (Nat.choose F.card n : ℝ) * ((2 : ℝ) ^ n *
          Real.exp (-(1 / 100000000 : ℝ) * x)) := by
      have h := le_trans hstep1 (le_trans hstep2 hstep3)
      calc (Bad.card : ℝ)
          ≤ (Nat.choose F.card n : ℝ) * Real.exp (-(1 / 100000000 : ℝ) * x) * (2 : ℝ) ^ n := h
        _ = (Nat.choose F.card n : ℝ) * ((2 : ℝ) ^ n *
              Real.exp (-(1 / 100000000 : ℝ) * x)) := by ring
    have hmul := mul_lt_mul_of_pos_left hprod_lt hchoose_n_pos
    have hright : (Nat.choose F.card n : ℝ) * 1 = (Nat.choose F.card n : ℝ) := by ring
    linarith
  have hnat : Bad.card < Nat.choose F.card n := by exact_mod_cast hbad_final
  simpa [Bad, n] using hnat

lemma exists_noShortDiff_sample {x C1 : ℝ} {F : Finset ℕ} {p0 : ℕ}
    (hs : AnalyticSmall x)
    (hFp : ∀ p ∈ F, p.Prime) (hFne : F.Nonempty)
    (hp0F : p0 ∈ F) (hmin : ∀ p ∈ F, p0 ≤ p)
    (hFlt : ∀ p ∈ F, p < 2 * p0)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ))
    (hMhi : Real.log (F.card : ℝ) ≤ (1 + (1 - delta)) * L x)
    (hlogp : ∀ p ∈ F, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2)
    (hC1 : 0 < C1)
    (hCsmall : 1000000 * (C1 + 1) * (L x) ^ 2 ≤ x) :
    ∃ S0 : Finset ℕ, S0 ⊆ F ∧ S0.card = nSample x p0 ∧ NoShortDiff x S0 := by
  classical
  have hFbig : 4 * x / L x + 2 ≤ (F.card : ℝ) := card_ge_four_x_div_L hs hMlo
  have hLpos := hs.L_pos
  have hx0 := hs.x_pos
  by_cases hγhi : gammaOf x p0 ≤ 2.34
  · -- low-gamma branch: probabilistic union bound
    have hbad := card_badExactSubsets_lt (x := x) (F := F) (p0 := p0)
      hs hFp hFne hp0F hmin hFlt hp0dom hMlo hMhi hγhi
    have hcard_lt : (badExactSubsets x F p0).card <
        (F.powersetCard (nSample x p0)).card := by
      rw [Finset.card_powersetCard]
      exact hbad
    have hex : ∃ S ∈ F.powersetCard (nSample x p0),
        S ∉ badExactSubsets x F p0 := by
      by_contra hno
      have hsub : F.powersetCard (nSample x p0) ⊆ badExactSubsets x F p0 := by
        intro S hS
        by_contra hnot
        exact hno ⟨S, hS, hnot⟩
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨S, hSpow, hSnot⟩ := hex
    rcases Finset.mem_powersetCard.mp hSpow with ⟨hSF, hScard⟩
    refine ⟨S, hSF, hScard, ?_⟩
    intro d hsupp hbound hsum
    by_contra hnot
    have hexp : ∃ p ∈ S, d p ≠ 0 := by
      by_contra hno
      apply hnot
      intro p hp
      by_contra hne
      exact hno ⟨p, hp, hne⟩
    rcases hexp with ⟨pstar, hpstarS, hdstar⟩
    let U : Finset ℕ := suppIn S d
    have hUne : U.Nonempty := by
      refine ⟨pstar, ?_⟩
      dsimp [U, suppIn]
      rw [Finset.mem_filter]
      exact ⟨hpstarS, hdstar⟩
    let e : ℕ → ℤ := fun p => if p ∈ U then d p else 0
    have he_zero : ∀ p, p ∉ U → e p = 0 := by
      intro p hp; dsimp [e]; rw [if_neg hp]
    have he_ne : ∀ p ∈ U, e p ≠ 0 := by
      intro p hp; dsimp [e]; rw [if_pos hp]
      exact (Finset.mem_filter.mp hp).2
    have hUsubS : U ⊆ S := by
      intro p hp; exact (Finset.mem_filter.mp hp).1
    have hUsubF : U ⊆ F := hUsubS.trans hSF
    have hsum_eq : recipSumInt S d = recipSumInt U e := by
      unfold recipSumInt
      have h1 : (∑ p ∈ S, (d p : ℝ) / (p : ℝ)) = ∑ p ∈ U, (d p : ℝ) / (p : ℝ) := by
        symm
        apply Finset.sum_subset hUsubS
        intro p hpS hpnotU
        have hdp : d p = 0 := by
          by_contra hne
          apply hpnotU
          dsimp [U, suppIn]; rw [Finset.mem_filter]
          exact ⟨hpS, hne⟩
        simp [hdp]
      have h2 : (∑ p ∈ U, (d p : ℝ) / (p : ℝ)) = ∑ p ∈ U, (e p : ℝ) / (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hpU
        have hep : e p = d p := by dsimp [e]; rw [if_pos hpU]
        rw [hep]
      linarith
    have heB : ∀ p ∈ U, |e p| ≤ (Bbox x p0 : ℤ) := by
      intro p hp
      have hpS : p ∈ S := hUsubS hp
      have hpF : p ∈ F := hUsubF hp
      have hdR : |(d p : ℝ)| ≤ Dstar x * (H x p : ℝ) := hbound p hpS
      have hep : e p = d p := by dsimp [e]; rw [if_pos hp]
      have hDnn : 0 ≤ Dstar x := Real.rpow_nonneg (le_of_lt hx0) _
      have hp_le2p0 : p ≤ 2 * p0 := le_of_lt (hFlt p hpF)
      have hHmono : H x p ≤ H x (2 * p0) := H_mono hx0 hLpos hp_le2p0
      have hHRle : (H x p : ℝ) ≤ (H x (2 * p0) : ℝ) := by exact_mod_cast hHmono
      have hprod_le : Dstar x * (H x p : ℝ) ≤ Dstar x * (H x (2 * p0) : ℝ) :=
        mul_le_mul_of_nonneg_left hHRle hDnn
      have hceil : Dstar x * (H x (2 * p0) : ℝ) ≤ (Bbox x p0 : ℝ) := by
        unfold Bbox
        exact Nat.le_ceil _
      have hreal : |(e p : ℝ)| ≤ (Bbox x p0 : ℝ) := by
        rw [hep]; linarith
      have hcast : ((|e p| : ℤ) : ℝ) = |(e p : ℝ)| := Int.cast_abs
      have hR2 : ((|e p| : ℤ) : ℝ) ≤ ((Bbox x p0 : ℕ) : ℝ) := by linarith [hcast, hreal]
      exact_mod_cast hR2
    have hUmem : U ∈ exactShortSets x F (Bbox x p0) U.card := by
      rw [mem_exactShortSets]
      refine ⟨hUsubF, rfl, e, he_zero, he_ne, heB, ?_⟩
      rw [← hsum_eq]
      exact hsum
    have hl1 : 1 ≤ U.card := Finset.card_pos.mpr hUne
    have hsuppReal : (U.card : ℝ) ≤ beta * (nSample x p0 : ℝ) := by
      have h := hsupp
      rw [hScard] at h
      exact h
    have hlL : U.card ≤ Nat.floor (beta * (nSample x p0 : ℝ)) := Nat.le_floor hsuppReal
    have hSmem : S ∈ badExactSubsets x F p0 := by
      rw [badExactSubsets, Finset.mem_filter]
      exact ⟨hSpow, U.card, hl1, hlL, U, hUmem, hUsubS⟩
    exact hSnot hSmem
  · -- high-gamma branch: any n-subset works
    have hγhigh : 2.34 ≤ gammaOf x p0 := le_of_lt (not_le.mp hγhi)
    have hn_le_F : nSample x p0 ≤ F.card := by
      have hnb := nSample_le_b0 hs hp0dom
      have hb0_le : (b0 x : ℝ) ≤ 4 * x / L x := by
        unfold b0
        have hceil := Nat.ceil_lt_add_one (show 0 ≤ 3 * x / L x by positivity)
        have hxL_ge1 : (1 : ℝ) ≤ x / L x := by
          rw [le_div_iff₀ hLpos]; linarith [hs.x_ge_L]
        have heq : 3 * x / L x = 3 * (x / L x) := by field_simp [ne_of_gt hLpos]
        have heq4 : 4 * x / L x = 4 * (x / L x) := by field_simp [ne_of_gt hLpos]
        linarith
      have h1 : (nSample x p0 : ℝ) ≤ (F.card : ℝ) := by
        have hn0 : (nSample x p0 : ℝ) ≤ (b0 x : ℝ) := by exact_mod_cast hnb
        linarith
      exact_mod_cast h1
    obtain ⟨S0, hS0F, hS0card⟩ := Finset.exists_subset_card_eq (s := F) hn_le_F
    refine ⟨S0, hS0F, hS0card, ?_⟩
    exact no_short_of_gamma_high (x := x) (C1 := C1) (F := F) (S := S0) (p0 := p0)
      hs hFp hp0F hmin hFlt hp0dom hlogp hC1 hCsmall hγhigh hS0F
      (by rw [hS0card])

end

end P312III
