import P312III.Thm4Select
import P312III.Thm4AssemblyB
import P312III.Thm4Class
import P312III.Thm4Class2
import P312III.Thm4High
import P312III.Thm4WholeBox
import P312III.Theorem4Consequence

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

/-- Extracting a stopping prefix with all deterministic properties from the
existence of a short-difference-free sample. -/
lemma thm4_data {x C1 : ℝ} {E : Finset ℕ}
    (hs : AnalyticSmall x) (hC1 : 0 < C1)
    (hCL : 4 * (C1 + 1) ≤ L x)
    (hCsmall : 1000000 * (C1 + 1) * (L x) ^ 2 ≤ x)
    (hE : Config x E) (hlogp : ∀ p ∈ E, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2) :
    ∃ (l : List ℕ) (k : ℕ) (F : Finset ℕ) (p0 : ℕ),
      l.Nodup ∧ l.toFinset = E ∧ FirstStop x l k ∧
        (∀ p ∈ (l.take k).toFinset,
          Real.log ((H x p + 1 : ℕ) : ℝ) ≤ C1 * (L x) ^ 2) ∧
        (∀ p ∈ (l.take k).toFinset,
          |Real.log ((H x p + 1 : ℕ) : ℝ) -
            Real.log ((H x p0 + 1 : ℕ) : ℝ)| ≤ 5) ∧
        0 ≤ Real.log ((H x p0 + 1 : ℕ) : ℝ) ∧
        Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤ C1 * (L x) ^ 2 ∧
        (l.take k).toFinset.card ≤ b0 x ∧
        x ≤ Real.log (V x (l.take k).toFinset : ℝ) ∧
        Real.log (V x (l.take k).toFinset : ℝ) ≤ x + C1 * (L x) ^ 2 ∧
        NoShortDiff x (l.take k).toFinset := by
  classical
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  obtain ⟨F, p0, hFE, hFne, hp0F, hmin, hFp, hFlt, hp0dom, hMlo, hMhi⟩ :=
    exists_dyadic_class hs hC1 hE hlogp hCL
  have hlogpF : ∀ p ∈ F, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2 := by
    intro p hp; exact hlogp p (hFE hp)
  obtain ⟨S0, hS0F, hS0card, hS0no⟩ :=
    exists_noShortDiff_sample hs hFp hFne hp0F hmin hFlt hp0dom hMlo hMhi
      hlogpF hC1 hCsmall
  have hS0E : S0 ⊆ E := hS0F.trans hFE
  obtain ⟨l, hlNodup, hltof, htake⟩ := list_prefix_exists hS0E
  -- V x S0 ≥ exp x
  have hlogHpos : 0 < Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
    have hHge := H_ge_one_of_large hs hp0dom
    have hHnat : 1 ≤ H x p0 := hHge
    have hH1 : (2 : ℝ) ≤ ((H x p0 + 1 : ℕ) : ℝ) := by
      have h2 : 2 ≤ H x p0 + 1 := by omega
      exact_mod_cast h2
    exact Real.log_pos (by linarith)
  have hV_S0_ge : Real.exp x ≤ (V x S0 : ℝ) := by
    have hsum_log : (S0.card : ℝ) * Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤
        Real.log (V x S0 : ℝ) := by
      rw [log_V_eq_sum]
      calc (S0.card : ℝ) * Real.log ((H x p0 + 1 : ℕ) : ℝ)
          = ∑ p ∈ S0, Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S0, Real.log ((H x p + 1 : ℕ) : ℝ) := by
              apply Finset.sum_le_sum
              intro p hp
              have hpmin : p0 ≤ p := hmin p (hS0F hp)
              have hHmono : H x p0 ≤ H x p := H_mono hx0 hLpos hpmin
              have hle : ((H x p0 + 1 : ℕ) : ℝ) ≤ ((H x p + 1 : ℕ) : ℝ) := by
                have : H x p0 + 1 ≤ H x p + 1 := Nat.succ_le_succ hHmono
                exact_mod_cast this
              exact Real.log_le_log (by positivity) hle
    have hcardR : (S0.card : ℝ) = (nSample x p0 : ℝ) := by exact_mod_cast hS0card
    have hceil_ge : (nSample x p0 : ℝ) * Real.log ((H x p0 + 1 : ℕ) : ℝ) ≥ x := by
      have h1 : (nSample x p0 : ℝ) ≥
          (Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) : ℝ) := by
        have : nSample x p0 = Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) + 4 := rfl
        rw [this]; push_cast; linarith
      have hceil_le : x / Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤
          (Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) : ℝ) := Nat.le_ceil _
      have hxle : x ≤ (Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) : ℝ) *
          Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hceil_le (le_of_lt hlogHpos)
        have heq : (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) *
            Real.log ((H x p0 + 1 : ℕ) : ℝ) = x := by
          field_simp [ne_of_gt hlogHpos]
        linarith [this, heq]
      nlinarith [h1, hxle, hlogHpos]
    have hxle : x ≤ Real.log (V x S0 : ℝ) := by
      have h1 : (S0.card : ℝ) * Real.log ((H x p0 + 1 : ℕ) : ℝ) ≥ x := by
        rwa [hcardR]
      linarith
    have hVposR : (0 : ℝ) < (V x S0 : ℝ) := by exact_mod_cast V_pos x S0
    have := Real.exp_le_exp.mpr hxle
    rwa [Real.exp_log hVposR] at this
  have hV_E_ge : Real.exp x ≤ (V x l.toFinset : ℝ) := by
    have hEeq : l.toFinset = E := hltof
    have hmono : V x S0 ≤ V x l.toFinset := by
      apply V_mono; rw [hEeq]; exact hS0E
    have hmonoR : (V x S0 : ℝ) ≤ (V x l.toFinset : ℝ) := by exact_mod_cast hmono
    linarith
  obtain ⟨k, hk⟩ := exists_firstStop hV_E_ge
  have hk_le : k ≤ S0.card := by
    apply firstStop_le_of_prefix hk
    rw [htake]
    exact hV_S0_ge
  have hSsubE : (l.take k).toFinset ⊆ E := by
    have := firstStop_prefix_subset hk
    rwa [hltof] at this
  have hSsubS0 : (l.take k).toFinset ⊆ S0 := by
    intro p hp
    rw [← htake]
    rw [List.mem_toFinset] at hp ⊢
    rw [List.mem_iff_getElem] at hp ⊢
    rcases hp with ⟨i, hi, hget⟩
    rw [List.length_take] at hi
    refine ⟨i, ?_, ?_⟩
    · rw [List.length_take]; omega
    · simpa using hget
  have hSno : NoShortDiff x (l.take k).toFinset := by
    apply noShortDiff_subset hSsubS0 _ hS0no hx0
    exact Finset.card_le_card hSsubS0
  have hScard : (l.take k).toFinset.card ≤ b0 x := by
    have h1 : (l.take k).toFinset.card ≤ S0.card := Finset.card_le_card hSsubS0
    have h2 : S0.card ≤ b0 x := by
      rw [hS0card]; exact nSample_le_b0 hs hp0dom
    exact le_trans h1 h2
  have hV_low : x ≤ Real.log (V x (l.take k).toFinset : ℝ) := by
    have h := hk.2.2
    have hpos : (0 : ℝ) < (V x (l.take k).toFinset : ℝ) := by
      exact_mod_cast V_pos x _
    have hle := Real.log_le_log (Real.exp_pos x) h
    rw [Real.log_exp] at hle
    exact hle
  -- log(H_p+1) bounds on E
  have hlogH_le_C1 : ∀ p ∈ E, Real.log ((H x p + 1 : ℕ) : ℝ) ≤ C1 * (L x) ^ 2 := by
    intro p hpE
    have hpp : p.Prime := hE.2.1 p hpE
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hH := H_le_aux hx0 hLpos p
    have hHleR : ((H x p + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      have hcast : ((H x p + 1 : ℕ) : ℝ) = (H x p : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have h1 : (p : ℝ) / (3 * x * L x) ≤ (p : ℝ) / 3 := by
        apply div_le_div_of_nonneg_left
          (le_of_lt (by exact_mod_cast hpp.pos : (0 : ℝ) < (p : ℝ)))
          (by norm_num)
        nlinarith [hx0, hLpos]
      linarith
    have hlog := Real.log_le_log (by positivity) hHleR
    have hlogp' := hlogp p hpE
    linarith
  have hV_high : Real.log (V x (l.take k).toFinset : ℝ) ≤ x + C1 * (L x) ^ 2 := by
    have hmax : ∀ p ∈ (l.take k).toFinset,
        Real.log ((H x p + 1 : ℕ) : ℝ) ≤ C1 * (L x) ^ 2 :=
      fun p hp => hlogH_le_C1 p (hSsubE hp)
    have hb := firstStop_logV_bounds (x := x) (l := l) (k := k)
      (C := C1 * (L x) ^ 2) hk hlNodup hx0 hmax
    exact hb.2
  have hA0nn : 0 ≤ Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
    have hHge := H_ge_one_of_large hs hp0dom
    have h2 : (2 : ℝ) ≤ ((H x p0 + 1 : ℕ) : ℝ) := by
      have : 2 ≤ H x p0 + 1 := by omega
      exact_mod_cast this
    exact Real.log_nonneg (by linarith)
  have hA0up : Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤ C1 * (L x) ^ 2 :=
    hlogH_le_C1 p0 (hFE hp0F)
  have hspread : ∀ p ∈ (l.take k).toFinset,
      |Real.log ((H x p + 1 : ℕ) : ℝ) -
        Real.log ((H x p0 + 1 : ℕ) : ℝ)| ≤ 5 := by
    intro p hp
    have hpF : p ∈ F := hS0F (hSsubS0 hp)
    exact logH_spread_F hs hFp hp0F hmin hFlt hp0dom p hpF
  refine ⟨l, k, F, p0, hlNodup, hltof, hk, ?_, hspread, hA0nn, hA0up,
    hScard, hV_low, hV_high, hSno⟩
  intro p hp
  exact hlogH_le_C1 p (hSsubE hp)
lemma eventually_thm4_conditions (C1 ε : ℝ) (hC1 : 0 < C1) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      AnalyticSmall x ∧ 4 * (C1 + 1) ≤ L x ∧
        1000000 * (C1 + 1) * (L x) ^ 2 ≤ x ∧
        ((beta + 1) * C1 * (L x) ^ 2 + 10 * beta * b0 x + 5 ≤ ε * x) := by
  have hAnal := eventually_analytic_small
  have hLbig : ∀ᶠ x : ℝ in atTop,
      4 * (C1 + 1) ≤ L x ∧ (120 * beta / ε + 1000000 : ℝ) ≤ L x := by
    have h1 : ∀ᶠ x : ℝ in atTop, 4 * (C1 + 1) ≤ L x :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 * (C1 + 1)))
    have h2 : ∀ᶠ x : ℝ in atTop, (120 * beta / ε + 1000000 : ℝ) ≤ L x :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (120 * beta / ε + 1000000))
    filter_upwards [h1, h2] with x h1x h2x
    exact ⟨h1x, h2x⟩
  have hCsmall_ev : ∀ᶠ x : ℝ in atTop,
      (L x) ^ 2 ≤ (1 / (2000000 * (C1 + 1)) : ℝ) * x := by
    have hc : (0 : ℝ) < 1 / (2000000 * (C1 + 1)) := by positivity
    have h := eventually_log_pow_le_rpow (K := 2) (a := 1)
      (c := 1 / (2000000 * (C1 + 1))) (by norm_num) hc
    filter_upwards [h] with x hx
    simpa [L, Real.rpow_one] using hx
  have hErrL : ∀ᶠ x : ℝ in atTop,
      (L x) ^ 2 ≤ (ε / (3 * (beta + 1) * (C1 + 1)) : ℝ) * x := by
    have hβ : (0 : ℝ) < beta + 1 := by unfold beta; norm_num
    have hc : (0 : ℝ) < ε / (3 * (beta + 1) * (C1 + 1)) := by positivity
    have h := eventually_log_pow_le_rpow (K := 2) (a := 1)
      (c := ε / (3 * (beta + 1) * (C1 + 1))) (by norm_num) hc
    filter_upwards [h] with x hx
    simpa [L, Real.rpow_one] using hx
  have hErr5 : ∀ᶠ x : ℝ in atTop, (5 : ℝ) ≤ ε * x / 3 := by
    have : ∀ᶠ x : ℝ in atTop, (15 / ε : ℝ) ≤ x := eventually_ge_atTop _
    filter_upwards [this] with x hx
    have h := mul_le_mul_of_nonneg_left hx (le_of_lt hε)
    have heq : ε * (15 / ε) = 15 := by field_simp [ne_of_gt hε]
    rw [heq] at h
    linarith
  filter_upwards [hAnal, hLbig, hCsmall_ev, hErrL, hErr5] with x hAnal hL hCs hEL hE5
  refine ⟨hAnal, hL.1, ?_, ?_⟩
  · have hpos : (0 : ℝ) < C1 + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hCs
      (le_of_lt (by positivity : (0 : ℝ) < 1000000 * (C1 + 1)))
    have heq : 1000000 * (C1 + 1) * (1 / (2000000 * (C1 + 1)) : ℝ) * x = x / 2 := by
      field_simp [ne_of_gt hpos]; ring
    have hcast : (1000000 : ℝ) * (C1 + 1) * (L x) ^ 2 ≤
        1000000 * (C1 + 1) * ((1 / (2000000 * (C1 + 1)) : ℝ) * x) := by
      have := mul_le_mul_of_nonneg_left hCs (by positivity : (0:ℝ) ≤ 1000000 * (C1 + 1))
      linarith
    have hxpos := hAnal.x_pos
    have : (1000000 : ℝ) * (C1 + 1) * ((1 / (2000000 * (C1 + 1)) : ℝ) * x) = x / 2 := by
      field_simp [ne_of_gt hpos]; ring
    linarith
  · have hxbig : (1 : ℝ) ≤ x := hAnal.x_ge_one
    have hb0 : (b0 x : ℝ) ≤ 4 * x / L x := by
      unfold b0
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ 3 * x / L x by
        exact div_nonneg (mul_nonneg (by norm_num) (le_of_lt hAnal.x_pos))
          (le_of_lt hAnal.L_pos))
      have hxL_ge1 : (1 : ℝ) ≤ x / L x := by
        rw [le_div_iff₀ hAnal.L_pos]; linarith [hAnal.x_ge_L]
      have heq : 3 * x / L x = 3 * (x / L x) := by
        field_simp [ne_of_gt hAnal.L_pos]
      have heq4 : 4 * x / L x = 4 * (x / L x) := by
        field_simp [ne_of_gt hAnal.L_pos]
      linarith
    have hb0err : 10 * beta * (b0 x : ℝ) ≤ ε * x / 3 := by
      have hβnn : 0 ≤ beta := by unfold beta; norm_num
      have h1 : 10 * beta * (b0 x : ℝ) ≤ 10 * beta * (4 * x / L x) :=
        mul_le_mul_of_nonneg_left hb0 (by positivity)
      have hLx : (120 * beta / ε) ≤ L x := by linarith [hL.2]
      have hLrec : (1 : ℝ) / L x ≤ ε / (120 * beta) := by
        have hβpos : (0 : ℝ) < beta := by unfold beta; norm_num
        have hposb : (0 : ℝ) < 120 * beta := by positivity
        rw [div_le_div_iff₀ hAnal.L_pos hposb]
        have h := mul_le_mul_of_nonneg_left hLx (le_of_lt hε)
        have hEq : ε * (120 * beta / ε) = 120 * beta := by field_simp [ne_of_gt hε]
        rw [hEq] at h
        simpa [mul_comm] using h
      have hxL : x / L x ≤ (ε / (120 * beta)) * x := by
        have := mul_le_mul_of_nonneg_right hLrec (le_of_lt hAnal.x_pos)
        have heq2 : (1 / L x) * x = x / L x := by
          field_simp [ne_of_gt hAnal.L_pos]
        linarith [this, heq2]
      have h2 : 10 * beta * (4 * x / L x) = (40 * beta) * (x / L x) := by ring
      have hxL' : (40 * beta) * (x / L x) ≤ (40 * beta) * ((ε / (120 * beta)) * x) :=
        mul_le_mul_of_nonneg_left hxL (by positivity)
      have hβe : 0 < beta := by unfold beta; norm_num
      have heq3 : (40 * beta) * ((ε / (120 * beta)) * x) = ε * x / 3 := by
        field_simp [ne_of_gt hβe]
        ring
      linarith [h1, h2, hxL', heq3]
    have hEL' : (beta + 1) * C1 * (L x) ^ 2 ≤ ε * x / 3 := by
      have hβ1 : 0 ≤ (beta + 1) * C1 := by
        have hb : (0 : ℝ) < beta := by unfold beta; norm_num
        positivity
      have hm := mul_le_mul_of_nonneg_left hEL hβ1
      have hc : (beta + 1) * C1 * (ε / (3 * (beta + 1) * (C1 + 1)) : ℝ) ≤ ε / 3 := by
        have hpos : (0 : ℝ) < beta + 1 := by unfold beta; norm_num
        have hCpos : (0 : ℝ) < C1 + 1 := by linarith
        have heq : (beta + 1) * C1 * (ε / (3 * (beta + 1) * (C1 + 1)) : ℝ) =
            (C1 / (C1 + 1)) * (ε / 3) := by
          field_simp [ne_of_gt hpos, ne_of_gt hCpos]
        rw [heq]
        have hfrac : C1 / (C1 + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        nlinarith [hε, hfrac]
      have hmulx := mul_le_mul_of_nonneg_right hc (le_of_lt hAnal.x_pos)
      linarith [hm, hmulx]
    linarith [hEL', hb0err, hE5]

theorem thm4 : Thm4 := by
  intro C1 hC1
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp
    (eventually_thm4_conditions C1 1 hC1 one_pos)
  refine ⟨C1, hC1, x0, ?_⟩
  intro x hx E hE hlogp
  obtain ⟨hAnal, hCL, hCs, _⟩ := hx0 x hx
  obtain ⟨l, k, F, p0, hlNodup, hltof, hk, hupper, hspread, hA0nn, hA0up,
    hScard, hVlow, hVhigh, hSno⟩ := thm4_data hAnal hC1 hCL hCs hE hlogp
  refine ⟨l, hlNodup, hltof, k, hk, ?_⟩
  dsimp only
  refine ⟨hScard, hVlow, hVhigh, hSno, ?_⟩
  intro I hIS hIcard
  exact boxSeparated_of_noShortDiff hAnal.x_ge_one hSno hIS hIcard

theorem thm4LogCount : Thm4LogCount := by
  intro C1 hC1 ε hε
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp
    (eventually_thm4_conditions C1 ε hC1 hε)
  refine ⟨x0, ?_⟩
  intro x hx E hE hlogp
  obtain ⟨hAnal, hCL, hCs, hErr⟩ := hx0 x hx
  obtain ⟨l, k, F, p0, hlNodup, hltof, hk, hupper, hspread, hA0nn, hA0up,
    hScard, hVlow, hVhigh, hSno⟩ := thm4_data hAnal hC1 hCL hCs hE hlogp
  refine ⟨l, hlNodup, hltof, k, hk, ?_⟩
  dsimp only
  intro I hIS hIcard
  have hprod_eq : (V x I : ℝ) = ∏ p ∈ I, ((H x p + 1 : ℕ) : ℝ) := by
    unfold V
    rw [Nat.cast_prod]
  have hbound := subset_logV_error (x := x) (S := (l.take k).toFinset) (I := I)
    (A0 := Real.log ((H x p0 + 1 : ℕ) : ℝ)) (Csp := 5) (U := C1 * (L x) ^ 2)
    (B := (b0 x : ℝ))
    hIS hspread hVlow hVhigh
    (by rw [hIcard])
    (by exact_mod_cast hScard) (by norm_num)
  have ha0abs : |Real.log ((H x p0 + 1 : ℕ) : ℝ)| =
      Real.log ((H x p0 + 1 : ℕ) : ℝ) := abs_of_nonneg hA0nn
  rw [ha0abs] at hbound
  have herr_le : beta * (C1 * (L x) ^ 2) +
      (2 * beta * (b0 x : ℝ) + 1) * 5 + Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤ ε * x := by
    have hβn : 0 ≤ beta := by unfold beta; norm_num
    have hC := le_of_lt hC1
    have hL2 : 0 ≤ (L x) ^ 2 := by positivity
    have h1 : beta * (C1 * (L x) ^ 2) ≤ C1 * (L x) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (show beta ≤ 1 by unfold beta; norm_num)
        (show 0 ≤ C1 * (L x) ^ 2 by positivity)]
    have h2 : (2 * beta * (b0 x : ℝ) + 1) * 5 = 10 * beta * (b0 x : ℝ) + 5 := by ring
    have h3 : beta * (C1 * (L x) ^ 2) ≤ (beta + 1) * C1 * (L x) ^ 2 := by
      nlinarith [mul_nonneg hβn (mul_nonneg hC hL2)]
    have h4 : Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤ C1 * (L x) ^ 2 := hA0up
    linarith [hErr, h1, h2, h3, h4]
  rw [← hprod_eq]
  linarith [hbound, herr_le]

theorem thm4WholeBox : Thm4WholeBox := by
  intro C1 hC1 ε hε
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp
    (eventually_thm4_conditions C1 ε hC1 hε)
  refine ⟨x0, ?_⟩
  intro x hx E hE hlogp
  obtain ⟨hAnal, hCL, hCs, hErr⟩ := hx0 x hx
  obtain ⟨l, k, F, p0, hlNodup, hltof, hk, hupper, hspread, hA0nn, hA0up,
    hScard, hVlow, hVhigh, hSno⟩ := thm4_data hAnal hC1 hCL hCs hE hlogp
  let S : Finset ℕ := (l.take k).toFinset
  have hβ1 : beta ≤ 1 := by unfold beta; norm_num
  have hβhalf : (1 / 2 : ℝ) ≤ beta := by unfold beta; norm_num
  have hceil_le : Nat.ceil ((1 - beta) * (S.card : ℝ)) ≤ S.card := by
    have hnn : (0 : ℝ) ≤ (1 - beta) := by linarith
    have hsc : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hle : (1 - beta) * (S.card : ℝ) ≤ (S.card : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1 - beta ≤ 1 by linarith) hsc]
    have hceil_le_real : (Nat.ceil ((1 - beta) * (S.card : ℝ)) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (Nat.ceil_le.mpr hle)
    exact_mod_cast hceil_le_real
  obtain ⟨J, hJS, hJcard⟩ := Finset.exists_subset_card_eq (s := S) hceil_le
  refine ⟨l, hlNodup, hltof, k, hk, ?_⟩
  dsimp only
  refine ⟨J, hJS, hJcard, ?_⟩
  have hDge2 : 2 ≤ Dstar x := by
    have hDpos : (0 : ℝ) < Dstar x := by unfold Dstar; exact Real.rpow_pos_of_pos hAnal.x_pos _
    have hlog2le' : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlogD : Real.log (Dstar x) ≥ 1000 := by
      unfold Dstar
      rw [Real.log_rpow hAnal.x_pos]
      have hLbig := hAnal.hL_big
      have hxlog : Real.log x = L x := rfl
      rw [hxlog]
      nlinarith [hLbig]
    exact le_of_lt ((Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 2) hDpos).mp
      (by linarith))
  have hJcardR : (J.card : ℝ) = (Nat.ceil ((1 - beta) * (S.card : ℝ)) : ℝ) := by
    exact_mod_cast hJcard
  have hJlo : (1 - beta) * (S.card : ℝ) ≤ (J.card : ℝ) := by
    rw [hJcardR]
    exact Nat.le_ceil _
  have hJhi : (J.card : ℝ) ≤ (1 - beta) * (S.card : ℝ) + 1 := by
    rw [hJcardR]
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1 - beta) * (S.card : ℝ) by
      have : (0:ℝ) ≤ 1 - beta := by linarith
      positivity)
    linarith
  have hcardJ : ((S \ J).card : ℝ) ≤ beta * (S.card : ℝ) := by
    have hcard_sdiff : (S \ J).card = S.card - J.card := Finset.card_sdiff_of_subset hJS
    have hsubcard : J.card ≤ S.card := Finset.card_le_card hJS
    have hcast : ((S \ J).card : ℝ) = (S.card : ℝ) - (J.card : ℝ) := by
      rw [hcard_sdiff, Nat.cast_sub hsubcard]
    rw [hcast]
    linarith [hJlo]
  have hrate := wholeBoxRate_le_prod_of_noShortDiff (x := x) (S := S) (J := J)
    hJS (show NoShortDiff x S from hSno) hcardJ hDge2
  have hspreadS : ∀ p ∈ S,
      |Real.log ((H x p + 1 : ℕ) : ℝ) - Real.log ((H x p0 + 1 : ℕ) : ℝ)| ≤ 5 :=
    fun p hp => hspread p hp
  have hVhiS : Real.log (V x S : ℝ) ≤ x + C1 * (L x) ^ 2 := hVhigh
  have hscR : (S.card : ℝ) ≤ (b0 x : ℝ) := by exact_mod_cast hScard
  have hAabs : |Real.log ((H x p0 + 1 : ℕ) : ℝ)| ≤ C1 * (L x) ^ 2 := by
    rw [abs_of_nonneg hA0nn]; exact hA0up
  have hlogprod := wholeBox_prod_log_bound (x := x) (S := S) (J := J)
    (A0 := Real.log ((H x p0 + 1 : ℕ) : ℝ)) (Csp := 5) (U := C1 * (L x) ^ 2)
    (B := (b0 x : ℝ)) (AA := C1 * (L x) ^ 2)
    hJS hspreadS hVhiS hscR hJlo hJhi (by norm_num) hAabs hβ1
  have herr_prod : (1 - beta) * (C1 * (L x) ^ 2) +
      (2 * (1 - beta) * (b0 x : ℝ) + 1) * 5 + C1 * (L x) ^ 2 ≤ ε * x := by
    have hL2nn : 0 ≤ C1 * (L x) ^ 2 := by positivity
    have hcoef : 2 - beta ≤ beta + 1 := by linarith
    have hle1 : (2 - beta) * (C1 * (L x) ^ 2) ≤ (beta + 1) * (C1 * (L x) ^ 2) :=
      mul_le_mul_of_nonneg_right hcoef hL2nn
    have hb_le : 10 * (1 - beta) * (b0 x : ℝ) ≤ 10 * beta * (b0 x : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith : 10 * (1 - beta) ≤ 10 * beta)
        (Nat.cast_nonneg _)
    have h0 : (1 - beta) * (C1 * (L x) ^ 2) +
        (2 * (1 - beta) * (b0 x : ℝ) + 1) * 5 + C1 * (L x) ^ 2 =
        (2 - beta) * (C1 * (L x) ^ 2) + (10 * (1 - beta) * (b0 x : ℝ) + 5) := by ring
    linarith [hErr, hle1, hb_le, h0]
  have hlogprod2 : Real.log (∏ p ∈ J, ((H x p + 1 : ℕ) : ℝ)) ≤
      (1 - beta + ε) * x := by
    have h1 := hlogprod
    have heq : (1 - beta) * x +
        ((1 - beta) * (C1 * (L x) ^ 2) +
          (2 * (1 - beta) * (b0 x : ℝ) + 1) * 5 + C1 * (L x) ^ 2) ≤
        (1 - beta + ε) * x := by linarith [herr_prod]
    linarith
  have hposprod : (0 : ℝ) < (∏ p ∈ J, ((H x p + 1 : ℕ) : ℝ)) := by
    apply Finset.prod_pos; intro p hp; positivity
  have hprod_le_exp : (∏ p ∈ J, ((H x p + 1 : ℕ) : ℝ)) ≤
      Real.exp ((1 - beta + ε) * x) := by
    rw [← Real.exp_log hposprod]
    exact Real.exp_le_exp.mpr hlogprod2
  have hprod_cast : (∏ p ∈ J, ((H x p + 1 : ℕ) : ℝ)) =
      ∏ p ∈ J, ((H x p : ℝ) + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    push_cast
    ring
  rw [hprod_cast] at hprod_le_exp
  exact le_trans hrate hprod_le_exp

/-- Joint form of Theorems 4: a single application of `thm4_data` produces one
witness list `l`, stopping index `k`, subset `S` and the three conclusions
`Thm4`, `Thm4LogCount` and `Thm4WholeBox` simultaneously. -/
theorem thm4_joint :
    ∀ C1 : ℝ, 0 < C1 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ,
        Config x E → (∀ p ∈ E, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2) →
        ∃ l : List ℕ, l.Nodup ∧ l.toFinset = E ∧
          ∃ k : ℕ, FirstStop x l k ∧
            let S : Finset ℕ := (l.take k).toFinset
            S.card ≤ b0 x ∧ x ≤ Real.log (V x S) ∧
              Real.log (V x S) ≤ x + C * (L x) ^ 2 ∧
              NoShortDiff x S ∧
              (∀ I : Finset ℕ, I ⊆ S → (I.card : ℝ) ≤ beta * (S.card : ℝ) →
                BoxSeparated x I) ∧
              (∀ I : Finset ℕ, I ⊆ S → I.card = ⌊beta * (S.card : ℝ)⌋₊ →
                |Real.log (∏ p ∈ I, ((H x p + 1 : ℕ) : ℝ)) - beta * x| ≤ ε * x) ∧
              ∃ J : Finset ℕ, J ⊆ S ∧
                J.card = ⌈(1 - beta) * (S.card : ℝ)⌉₊ ∧
                WholeBoxRate x S ≤ Real.exp ((1 - beta + ε) * x) := by
  intro C1 hC1 ε hε
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp
    (eventually_thm4_conditions C1 ε hC1 hε)
  refine ⟨C1, hC1, x0, ?_⟩
  intro x hx E hE hlogp
  obtain ⟨hAnal, hCL, hCs, hErr⟩ := hx0 x hx
  obtain ⟨l, k, F, p0, hlNodup, hltof, hk, hupper, hspread, hA0nn, hA0up,
    hScard, hVlow, hVhigh, hSno⟩ := thm4_data hAnal hC1 hCL hCs hE hlogp
  refine ⟨l, hlNodup, hltof, k, hk, ?_⟩
  dsimp only
  refine ⟨hScard, hVlow, hVhigh, hSno, ?_, ?_, ?_⟩
  · intro I hIS hIcard
    exact boxSeparated_of_noShortDiff hAnal.x_ge_one hSno hIS hIcard
  · intro I hIS hIcard
    have hprod_eq : (V x I : ℝ) = ∏ p ∈ I, ((H x p + 1 : ℕ) : ℝ) := by
      unfold V
      rw [Nat.cast_prod]
    have hbound := subset_logV_error (x := x) (S := (l.take k).toFinset) (I := I)
      (A0 := Real.log ((H x p0 + 1 : ℕ) : ℝ)) (Csp := 5) (U := C1 * (L x) ^ 2)
      (B := (b0 x : ℝ))
      hIS hspread hVlow hVhigh
      (by rw [hIcard])
      (by exact_mod_cast hScard) (by norm_num)
    have ha0abs : |Real.log ((H x p0 + 1 : ℕ) : ℝ)| =
        Real.log ((H x p0 + 1 : ℕ) : ℝ) := abs_of_nonneg hA0nn
    rw [ha0abs] at hbound
    have herr_le : beta * (C1 * (L x) ^ 2) +
        (2 * beta * (b0 x : ℝ) + 1) * 5 + Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤ ε * x := by
      have hβn : 0 ≤ beta := by unfold beta; norm_num
      have hC := le_of_lt hC1
      have hL2 : 0 ≤ (L x) ^ 2 := by positivity
      have h1 : beta * (C1 * (L x) ^ 2) ≤ C1 * (L x) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right (show beta ≤ 1 by unfold beta; norm_num)
          (show 0 ≤ C1 * (L x) ^ 2 by positivity)]
      have h2 : (2 * beta * (b0 x : ℝ) + 1) * 5 = 10 * beta * (b0 x : ℝ) + 5 := by ring
      have h3 : beta * (C1 * (L x) ^ 2) ≤ (beta + 1) * C1 * (L x) ^ 2 := by
        nlinarith [mul_nonneg hβn (mul_nonneg hC hL2)]
      have h4 : Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤ C1 * (L x) ^ 2 := hA0up
      linarith [hErr, h1, h2, h3, h4]
    rw [← hprod_eq]
    linarith [hbound, herr_le]
  · let S : Finset ℕ := (l.take k).toFinset
    have hβ1 : beta ≤ 1 := by unfold beta; norm_num
    have hβhalf : (1 / 2 : ℝ) ≤ beta := by unfold beta; norm_num
    have hceil_le : Nat.ceil ((1 - beta) * (S.card : ℝ)) ≤ S.card := by
      have hnn : (0 : ℝ) ≤ (1 - beta) := by linarith
      have hsc : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have hle : (1 - beta) * (S.card : ℝ) ≤ (S.card : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_right (show 1 - beta ≤ 1 by linarith) hsc]
      have hceil_le_real : (Nat.ceil ((1 - beta) * (S.card : ℝ)) : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast (Nat.ceil_le.mpr hle)
      exact_mod_cast hceil_le_real
    obtain ⟨J, hJS, hJcard⟩ := Finset.exists_subset_card_eq (s := S) hceil_le
    refine ⟨J, hJS, hJcard, ?_⟩
    have hDge2 : 2 ≤ Dstar x := by
      have hDpos : (0 : ℝ) < Dstar x := by unfold Dstar; exact Real.rpow_pos_of_pos hAnal.x_pos _
      have hlog2le' : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have hlogD : Real.log (Dstar x) ≥ 1000 := by
        unfold Dstar
        rw [Real.log_rpow hAnal.x_pos]
        have hLbig := hAnal.hL_big
        have hxlog : Real.log x = L x := rfl
        rw [hxlog]
        nlinarith [hLbig]
      exact le_of_lt ((Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 2) hDpos).mp
        (by linarith))
    have hJcardR : (J.card : ℝ) = (Nat.ceil ((1 - beta) * (S.card : ℝ)) : ℝ) := by
      exact_mod_cast hJcard
    have hJlo : (1 - beta) * (S.card : ℝ) ≤ (J.card : ℝ) := by
      rw [hJcardR]
      exact Nat.le_ceil _
    have hJhi : (J.card : ℝ) ≤ (1 - beta) * (S.card : ℝ) + 1 := by
      rw [hJcardR]
      have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1 - beta) * (S.card : ℝ) by
        have : (0:ℝ) ≤ 1 - beta := by linarith
        positivity)
      linarith
    have hcardJ : ((S \ J).card : ℝ) ≤ beta * (S.card : ℝ) := by
      have hcard_sdiff : (S \ J).card = S.card - J.card := Finset.card_sdiff_of_subset hJS
      have hsubcard : J.card ≤ S.card := Finset.card_le_card hJS
      have hcast : ((S \ J).card : ℝ) = (S.card : ℝ) - (J.card : ℝ) := by
        rw [hcard_sdiff, Nat.cast_sub hsubcard]
      rw [hcast]
      linarith [hJlo]
    have hrate := wholeBoxRate_le_prod_of_noShortDiff (x := x) (S := S) (J := J)
      hJS (show NoShortDiff x S from hSno) hcardJ hDge2
    have hspreadS : ∀ p ∈ S,
        |Real.log ((H x p + 1 : ℕ) : ℝ) - Real.log ((H x p0 + 1 : ℕ) : ℝ)| ≤ 5 :=
      fun p hp => hspread p hp
    have hVhiS : Real.log (V x S : ℝ) ≤ x + C1 * (L x) ^ 2 := hVhigh
    have hscR : (S.card : ℝ) ≤ (b0 x : ℝ) := by exact_mod_cast hScard
    have hAabs : |Real.log ((H x p0 + 1 : ℕ) : ℝ)| ≤ C1 * (L x) ^ 2 := by
      rw [abs_of_nonneg hA0nn]; exact hA0up
    have hlogprod := wholeBox_prod_log_bound (x := x) (S := S) (J := J)
      (A0 := Real.log ((H x p0 + 1 : ℕ) : ℝ)) (Csp := 5) (U := C1 * (L x) ^ 2)
      (B := (b0 x : ℝ)) (AA := C1 * (L x) ^ 2)
      hJS hspreadS hVhiS hscR hJlo hJhi (by norm_num) hAabs hβ1
    have herr_prod : (1 - beta) * (C1 * (L x) ^ 2) +
        (2 * (1 - beta) * (b0 x : ℝ) + 1) * 5 + C1 * (L x) ^ 2 ≤ ε * x := by
      have hL2nn : 0 ≤ C1 * (L x) ^ 2 := by positivity
      have hcoef : 2 - beta ≤ beta + 1 := by linarith
      have hle1 : (2 - beta) * (C1 * (L x) ^ 2) ≤ (beta + 1) * (C1 * (L x) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef hL2nn
      have hb_le : 10 * (1 - beta) * (b0 x : ℝ) ≤ 10 * beta * (b0 x : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith : 10 * (1 - beta) ≤ 10 * beta)
          (Nat.cast_nonneg _)
      have h0 : (1 - beta) * (C1 * (L x) ^ 2) +
          (2 * (1 - beta) * (b0 x : ℝ) + 1) * 5 + C1 * (L x) ^ 2 =
          (2 - beta) * (C1 * (L x) ^ 2) + (10 * (1 - beta) * (b0 x : ℝ) + 5) := by ring
      linarith [hErr, hle1, hb_le, h0]
    have hlogprod2 : Real.log (∏ p ∈ J, ((H x p + 1 : ℕ) : ℝ)) ≤
        (1 - beta + ε) * x := by
      have h1 := hlogprod
      have heq : (1 - beta) * x +
          ((1 - beta) * (C1 * (L x) ^ 2) +
            (2 * (1 - beta) * (b0 x : ℝ) + 1) * 5 + C1 * (L x) ^ 2) ≤
          (1 - beta + ε) * x := by linarith [herr_prod]
      linarith
    have hposprod : (0 : ℝ) < (∏ p ∈ J, ((H x p + 1 : ℕ) : ℝ)) := by
      apply Finset.prod_pos; intro p hp; positivity
    have hprod_le_exp : (∏ p ∈ J, ((H x p + 1 : ℕ) : ℝ)) ≤
        Real.exp ((1 - beta + ε) * x) := by
      rw [← Real.exp_log hposprod]
      exact Real.exp_le_exp.mpr hlogprod2
    have hprod_cast : (∏ p ∈ J, ((H x p + 1 : ℕ) : ℝ)) =
        ∏ p ∈ J, ((H x p : ℝ) + 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      push_cast
      ring
    rw [hprod_cast] at hprod_le_exp
    exact le_trans hrate hprod_le_exp

end

end P312III
