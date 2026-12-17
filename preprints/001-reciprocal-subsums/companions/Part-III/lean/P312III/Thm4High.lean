import P312III.Thm4Class2
import P312III.Thm4Witness

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open Finset Filter

noncomputable section

lemma logH_lower_gamma {x : ℝ} {p0 : ℕ} (hs : AnalyticSmall x)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ)) (hγhi : 2.34 ≤ gammaOf x p0) :
    (gammaOf x p0 - 1 - 1 / 100000000) * L x ≤
      Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hlogH := log_H_add_one_bounds hs hp0dom
  have hlogp0 : gammaOf x p0 * L x = Real.log (p0 : ℝ) := by
    unfold gammaOf
    field_simp [ne_of_gt hLpos]
  have h3le : (3 : ℝ) ≤ (3 / 1000000000) * L x := by
    have h := mul_le_mul_of_nonneg_left hLbig (by norm_num : (0 : ℝ) ≤ 3 / 1000000000)
    norm_num at h ⊢
    linarith
  have hlogL3 : Real.log (L x) + 3 ≤ (1 / 100000000) * L x := by
    have hlogl := hs.logL_le
    nlinarith [hlogl, h3le, hLbig]
  have h := hlogH.1
  rw [← hlogp0] at h
  nlinarith [h, hlogL3]

lemma card_log2p0_bound {x C1 : ℝ} {p0 m : ℕ} (hs : AnalyticSmall x)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hp0log : Real.log (p0 : ℝ) ≤ C1 * (L x) ^ 2)
    (hC1 : 0 < C1)
    (hCsmall : 1000000 * (C1 + 1) * (L x) ^ 2 ≤ x)
    (hγhigh : 2.34 ≤ gammaOf x p0)
    (hm : (m : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ)) :
    (m : ℝ) * Real.log (2 * (p0 : ℝ)) ≤ 0.998 * x := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0dom
  have hγgt1 : (1 : ℝ) < gammaOf x p0 := by linarith
  have hγm1pos : 0 < gammaOf x p0 - 1 := by linarith
  have hlogp0 : gammaOf x p0 * L x = Real.log (p0 : ℝ) := by
    unfold gammaOf
    field_simp [ne_of_gt hLpos]
  have hlog2p0_eq : Real.log (2 * (p0 : ℝ)) = Real.log 2 + gammaOf x p0 * L x := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hp0pos), hlogp0]
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2p0_le : Real.log (2 * (p0 : ℝ)) ≤
      (1 + 1 / 100000000) * (gammaOf x p0 * L x) := by
    rw [hlog2p0_eq]
    have hγL_big : (100000000 : ℝ) ≤ gammaOf x p0 * L x := by
      have h1 : 2.34 * 1000000000 ≤ gammaOf x p0 * L x :=
        mul_le_mul hγhigh hLbig (by norm_num) (by linarith)
      norm_num at h1
      linarith
    have h2 : (1 : ℝ) ≤ (gammaOf x p0 * L x) / 100000000 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    nlinarith [hlog2_le, hγL_big, h2]
  have hlog2p0_nonneg : 0 ≤ Real.log (2 * (p0 : ℝ)) := by
    apply Real.log_nonneg
    have hp0nat : 0 < p0 := by exact_mod_cast hp0pos
    have hp0_ge1 : (1 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0nat
    linarith
  have hlogH_lb := logH_lower_gamma hs hp0dom hγhigh
  have hγm1 : (1.34 : ℝ) ≤ gammaOf x p0 - 1 := by linarith
  have hlogH_pos : 0 < Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ gammaOf x p0 - 1 - 1 / 100000000 := by linarith
    have h2 : (1 : ℝ) * L x ≤ (gammaOf x p0 - 1 - 1 / 100000000) * L x :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hLpos)
    linarith
  have harg_nonneg : 0 ≤ x / Real.log ((H x p0 + 1 : ℕ) : ℝ) :=
    div_nonneg (le_of_lt hx0) (le_of_lt hlogH_pos)
  have hceil := Nat.ceil_lt_add_one harg_nonneg
  have hden_lb : (1 - 1 / 100000000 : ℝ) * (gammaOf x p0 - 1) * L x ≤
      Real.log ((H x p0 + 1 : ℕ) : ℝ) := by
    have hprod : (1 - 1 / 100000000 : ℝ) * (gammaOf x p0 - 1) ≤
        gammaOf x p0 - 1 - 1 / 100000000 := by
      have hmul : (1 / 100000000 : ℝ) ≤ (1 / 100000000) * (gammaOf x p0 - 1) := by
        have := mul_le_mul_of_nonneg_left hγm1 (by norm_num : (0 : ℝ) ≤ 1 / 100000000)
        linarith
      nlinarith [hmul]
    calc (1 - 1 / 100000000 : ℝ) * (gammaOf x p0 - 1) * L x
        ≤ (gammaOf x p0 - 1 - 1 / 100000000) * L x :=
          mul_le_mul_of_nonneg_right hprod (le_of_lt hLpos)
      _ ≤ Real.log ((H x p0 + 1 : ℕ) : ℝ) := hlogH_lb
  have hden_pos : 0 < (1 - 1 / 100000000 : ℝ) * (gammaOf x p0 - 1) * L x := by
    apply mul_pos
    · exact mul_pos (by norm_num) hγm1pos
    · exact hLpos
  have hxlog_le : x / Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤
      (1 + 1 / 50000000) * (x / ((gammaOf x p0 - 1) * L x)) := by
    have hfac : 1 / (1 - 1 / 100000000 : ℝ) ≤ 1 + 1 / 50000000 := by norm_num
    have hEpos : 0 < (gammaOf x p0 - 1) * L x := mul_pos hγm1pos hLpos
    have h2 : x / Real.log ((H x p0 + 1 : ℕ) : ℝ) ≤
        x / ((1 - 1 / 100000000 : ℝ) * (gammaOf x p0 - 1) * L x) :=
      div_le_div_of_nonneg_left (le_of_lt hx0) hden_pos hden_lb
    have hD_eq : (1 - 1 / 100000000 : ℝ) * (gammaOf x p0 - 1) * L x =
        (1 - 1 / 100000000 : ℝ) * ((gammaOf x p0 - 1) * L x) := by ring
    have h1 : x / ((1 - 1 / 100000000 : ℝ) * (gammaOf x p0 - 1) * L x) ≤
        (1 + 1 / 50000000) * (x / ((gammaOf x p0 - 1) * L x)) := by
      rw [hD_eq]
      have hstep : x / ((1 - 1 / 100000000 : ℝ) * ((gammaOf x p0 - 1) * L x)) =
          (1 / (1 - 1 / 100000000 : ℝ)) * (x / ((gammaOf x p0 - 1) * L x)) := by
        field_simp [ne_of_gt hEpos, (by norm_num : (1 - 1 / 100000000 : ℝ) ≠ 0)]
      rw [hstep]
      have hnn : 0 ≤ x / ((gammaOf x p0 - 1) * L x) := by positivity
      exact mul_le_mul_of_nonneg_right hfac hnn
    exact le_trans h2 h1
  have hns_le : (nSample x p0 : ℝ) ≤
      (1 + 1 / 50000000) * (x / ((gammaOf x p0 - 1) * L x)) + 5 := by
    unfold nSample
    have hcast : ((Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) + 4 : ℕ) : ℝ) =
        (Nat.ceil (x / Real.log ((H x p0 + 1 : ℕ) : ℝ)) : ℝ) + 4 := by
      push_cast; ring
    rw [hcast]
    linarith [hceil, hxlog_le]
  have hnslog_le : (nSample x p0 : ℝ) * Real.log (2 * (p0 : ℝ)) ≤
      (1 + 1 / 50000000) * (1 + 1 / 100000000) *
          (gammaOf x p0 / (gammaOf x p0 - 1)) * x +
        5 * (1 + 1 / 100000000) * (gammaOf x p0 * L x) := by
    have h1 : (nSample x p0 : ℝ) * Real.log (2 * (p0 : ℝ)) ≤
        ((1 + 1 / 50000000) * (x / ((gammaOf x p0 - 1) * L x)) + 5) *
          ((1 + 1 / 100000000) * (gammaOf x p0 * L x)) :=
      mul_le_mul hns_le hlog2p0_le hlog2p0_nonneg (by positivity)
    have h2 : ((1 + 1 / 50000000) * (x / ((gammaOf x p0 - 1) * L x)) + 5) *
          ((1 + 1 / 100000000) * (gammaOf x p0 * L x)) =
        (1 + 1 / 50000000) * (1 + 1 / 100000000) *
          (gammaOf x p0 / (gammaOf x p0 - 1)) * x +
        5 * (1 + 1 / 100000000) * (gammaOf x p0 * L x) := by
      field_simp [ne_of_gt hLpos, ne_of_gt hγm1pos]
    rw [← h2]
    exact h1
  have hratio_le : gammaOf x p0 / (gammaOf x p0 - 1) ≤ 117 / 67 := by
    rw [div_le_div_iff₀ hγm1pos (by norm_num)]
    nlinarith [hγhigh]
  have hmain_coef : (beta + sigma61) * (1 + 1 / 50000000) * (1 + 1 / 100000000) *
      (gammaOf x p0 / (gammaOf x p0 - 1)) ≤ 0.99799 := by
    have hβσ_le : beta + sigma61 ≤ 0.571401 := by unfold beta sigma61; norm_num
    have hβσ_nn : (0 : ℝ) ≤ beta + sigma61 := by unfold beta sigma61; norm_num
    have hleft : (beta + sigma61) * (1 + 1 / 50000000) * (1 + 1 / 100000000) *
        (gammaOf x p0 / (gammaOf x p0 - 1)) ≤
        (0.571401 : ℝ) * (1 + 1 / 50000000) * (1 + 1 / 100000000) * (117 / 67) := by
      have h1 : (1 + 1 / 50000000) * (1 + 1 / 100000000) * (gammaOf x p0 / (gammaOf x p0 - 1)) ≤
          (1 + 1 / 50000000) * (1 + 1 / 100000000) * (117 / 67) :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
      have h2 := mul_le_mul hβσ_le h1 (by positivity) (by norm_num)
      nlinarith [h2]
    have hright : (0.571401 : ℝ) * (1 + 1 / 50000000) * (1 + 1 / 100000000) * (117 / 67) ≤ 0.99799 := by
      norm_num
    linarith
  have hterm2_le : 5 * (1 + 1 / 100000000) * (gammaOf x p0 * L x) ≤
      6 * (C1 + 1) * (L x) ^ 2 := by
    rw [hlogp0]
    have h1 : (1 + 1 / 100000000 : ℝ) * Real.log (p0 : ℝ) ≤
        (1 + 1 / 100000000) * (C1 * (L x)^2) :=
      mul_le_mul_of_nonneg_left hp0log (by norm_num)
    have h2 : 5 * (1 + 1 / 100000000 : ℝ) * (C1 * (L x)^2) ≤ 6 * (C1 + 1) * (L x)^2 := by
      have hL2nn : 0 ≤ (L x)^2 := by positivity
      have hc : 5 * (1 + 1 / 100000000 : ℝ) * C1 ≤ 6 * (C1 + 1) := by nlinarith [hC1]
      nlinarith [hc, hL2nn]
    nlinarith [h1, h2]
  have hCbound : 6 * (C1 + 1) * (L x)^2 ≤ 6 / 1000000 * x := by
    linarith [hCsmall]
  have hβσ_le1 : beta + sigma61 ≤ 1 := by unfold beta sigma61; norm_num
  have hβσ_nn : (0 : ℝ) ≤ beta + sigma61 := by unfold beta sigma61; norm_num
  have h1 : (m : ℝ) * Real.log (2 * (p0 : ℝ)) ≤
      (beta + sigma61) * ((nSample x p0 : ℝ) * Real.log (2 * (p0 : ℝ))) := by
    have h := mul_le_mul_of_nonneg_right hm hlog2p0_nonneg
    nlinarith [h]
  have h2 : (beta + sigma61) * ((nSample x p0 : ℝ) * Real.log (2 * (p0 : ℝ))) ≤
      (beta + sigma61) * ((1 + 1 / 50000000) * (1 + 1 / 100000000) *
          (gammaOf x p0 / (gammaOf x p0 - 1)) * x +
        5 * (1 + 1 / 100000000) * (gammaOf x p0 * L x)) :=
    mul_le_mul_of_nonneg_left hnslog_le hβσ_nn
  have h3 : (beta + sigma61) * ((1 + 1 / 50000000) * (1 + 1 / 100000000) *
          (gammaOf x p0 / (gammaOf x p0 - 1)) * x) ≤ 0.99799 * x := by
    have h := mul_le_mul_of_nonneg_right hmain_coef (le_of_lt hx0)
    have heq : (beta + sigma61) * ((1 + 1 / 50000000) * (1 + 1 / 100000000) *
        (gammaOf x p0 / (gammaOf x p0 - 1)) * x) =
        ((beta + sigma61) * (1 + 1 / 50000000) * (1 + 1 / 100000000) *
          (gammaOf x p0 / (gammaOf x p0 - 1))) * x := by ring
    linarith [h, heq]
  have h4 : (beta + sigma61) * (5 * (1 + 1 / 100000000) * (gammaOf x p0 * L x)) ≤
      6 / 1000000 * x := by
    have h := mul_le_mul_of_nonneg_left hterm2_le hβσ_nn
    have hb : (beta + sigma61) * (6 * (C1 + 1) * (L x)^2) ≤
        1 * (6 * (C1 + 1) * (L x)^2) :=
      mul_le_mul_of_nonneg_right hβσ_le1 (by positivity)
    linarith [h, hb, hCbound]
  have hsplit : (beta + sigma61) * ((1 + 1 / 50000000) * (1 + 1 / 100000000) *
          (gammaOf x p0 / (gammaOf x p0 - 1)) * x +
        5 * (1 + 1 / 100000000) * (gammaOf x p0 * L x)) =
      (beta + sigma61) * ((1 + 1 / 50000000) * (1 + 1 / 100000000) *
          (gammaOf x p0 / (gammaOf x p0 - 1)) * x) +
      (beta + sigma61) * (5 * (1 + 1 / 100000000) * (gammaOf x p0 * L x)) := by ring
  linarith [h1, h2, h3, h4, hsplit]

lemma no_short_of_gamma_high {x C1 : ℝ} {F S : Finset ℕ} {p0 : ℕ}
    (hs : AnalyticSmall x)
    (hFp : ∀ p ∈ F, p.Prime) (hp0F : p0 ∈ F)
    (hmin : ∀ p ∈ F, p0 ≤ p) (hlt : ∀ p ∈ F, p < 2 * p0)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hlogp : ∀ p ∈ F, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2)
    (hC1 : 0 < C1)
    (hCsmall : 1000000 * (C1 + 1) * (L x) ^ 2 ≤ x)
    (hγhigh : 2.34 ≤ gammaOf x p0)
    (hSF : S ⊆ F)
    (hmS : (S.card : ℝ) ≤ (nSample x p0 : ℝ)) :
    NoShortDiff x S := by
  classical
  intro d hsupp hbound hsum
  by_contra hnot
  have hex : ∃ p ∈ S, d p ≠ 0 := by
    by_contra hno
    apply hnot
    intro p hp
    by_contra hne
    exact hno ⟨p, hp, hne⟩
  rcases hex with ⟨pstar, hpstarS, hdne⟩
  let U : Finset ℕ := suppIn S d
  have hUne : U.Nonempty := by
    refine ⟨pstar, ?_⟩
    dsimp [U, suppIn]
    rw [Finset.mem_filter]
    exact ⟨hpstarS, hdne⟩
  let e : ℕ → ℤ := fun p => if p ∈ U then d p else 0
  have hUsubS : U ⊆ S := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hUsubF : U ⊆ F := hUsubS.trans hSF
  have he_zero : ∀ p, p ∉ U → e p = 0 := by
    intro p hp
    dsimp [e]
    rw [if_neg hp]
  have he_ne : ∀ p ∈ U, e p ≠ 0 := by
    intro p hp
    dsimp [e]
    rw [if_pos hp]
    have hmem := (Finset.mem_filter.mp hp).2
    exact hmem
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hDle : Dstar x ≤ x := by
    unfold Dstar
    have hx1 : (1 : ℝ) ≤ x := hs.x_ge_one
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 1000000 : ℝ) ≤ 1 by norm_num)
    simpa using h
  have he_ltp : ∀ p ∈ U, |e p| < (p : ℤ) := by
    intro p hp
    have hpS : p ∈ S := hUsubS hp
    have hpF : p ∈ F := hUsubF hp
    have hdp_bound : |(d p : ℝ)| ≤ Dstar x * (H x p : ℝ) := hbound p hpS
    have hHle := H_le_aux hx0 hLpos p
    have hHnn : (0 : ℝ) ≤ (H x p : ℝ) := Nat.cast_nonneg _
    have hDnn : 0 ≤ Dstar x := by
      unfold Dstar; exact Real.rpow_nonneg (le_of_lt hx0) _
    have hDprod : Dstar x * (H x p : ℝ) ≤ x * ((p : ℝ) / (3 * x * L x)) :=
      mul_le_mul hDle hHle hHnn (le_of_lt hx0)
    have hdenpos : (0 : ℝ) < 3 * x * L x := by positivity
    have hsimpl : x * ((p : ℝ) / (3 * x * L x)) = (p : ℝ) / (3 * L x) := by
      field_simp [ne_of_gt hx0, ne_of_gt hLpos]
    have hL3 : (1 : ℝ) < 3 * L x := by linarith
    have hltp : (p : ℝ) / (3 * L x) < (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        have hpp := hFp p hpF
        exact_mod_cast hpp.pos
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * L x)]
      nlinarith [hp_pos, hL3]
    have hreal : |(e p : ℝ)| < (p : ℝ) := by
      have hep : e p = d p := by
        dsimp [e]; rw [if_pos hp]
      rw [hep]
      linarith [hdp_bound, hDprod, hsimpl, hltp]
    have hcastR : ((|e p| : ℤ) : ℝ) < (p : ℝ) := by
      simpa [Int.cast_abs] using hreal
    exact_mod_cast hcastR
  have he_ex : ∃ p ∈ U, e p ≠ 0 := by
    rcases hUne with ⟨p, hp⟩
    exact ⟨p, hp, he_ne p hp⟩
  have hintne : intRecipNum U e ≠ 0 :=
    intRecipNum_ne_zero (U := U) (d := e)
      (fun p hp => hFp p (hUsubF hp)) he_ex he_ltp
  have hsum_eq : recipSumInt S d = recipSumInt U e := by
    unfold recipSumInt
    have h1 : (∑ p ∈ S, (d p : ℝ) / (p : ℝ)) = ∑ p ∈ U, (d p : ℝ) / (p : ℝ) := by
      symm
      apply Finset.sum_subset hUsubS
      intro p hpS hpnotU
      have hdp : d p = 0 := by
        by_contra hne
        apply hpnotU
        dsimp [U, suppIn]
        rw [Finset.mem_filter]
        exact ⟨hpS, hne⟩
      simp [hdp]
    have h2 : (∑ p ∈ U, (d p : ℝ) / (p : ℝ)) = ∑ p ∈ U, (e p : ℝ) / (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hpU
      have hep : e p = d p := by
        dsimp [e]; rw [if_pos hpU]
      rw [hep]
    linarith
  have hsumU : |recipSumInt U e| ≤ Dstar x * eta x := by
    rw [← hsum_eq]; exact hsum
  let Q : ℝ := ∏ q ∈ U, (q : ℝ)
  have hQpos : 0 < Q := by
    dsimp [Q]
    apply Finset.prod_pos
    intro q hq
    have hpp := hFp q (hUsubF hq)
    exact_mod_cast hpp.pos
  have hint_cast := intRecipNum_cast_real (U := U) (d := e)
    (fun p hp => hFp p (hUsubF hp))
  have hprod_eq : (intRecipNum U e : ℝ) = Q * recipSumInt U e := by
    have h := hint_cast
    rw [Nat.cast_prod] at h
    simpa [Q] using h
  have hint_abs_ge : (1 : ℝ) ≤ |(intRecipNum U e : ℝ)| := by
    have hz : intRecipNum U e ≠ 0 := hintne
    have hzpos : 0 < |intRecipNum U e| := abs_pos.mpr hz
    have habs := int_abs_eq_natAbs (intRecipNum U e)
    have hz1 : (1 : ℤ) ≤ |intRecipNum U e| := by
      rw [habs] at hzpos ⊢
      omega
    have hzR : (1 : ℝ) ≤ ((|intRecipNum U e| : ℤ) : ℝ) := by exact_mod_cast hz1
    have hcast : ((|intRecipNum U e| : ℤ) : ℝ) = |(intRecipNum U e : ℝ)| :=
      Int.cast_abs
    linarith [hzR, hcast]
  have hlow_abs : 1 / Q ≤ |recipSumInt U e| := by
    have habs : |(intRecipNum U e : ℝ)| = Q * |recipSumInt U e| := by
      rw [hprod_eq, abs_mul, abs_of_pos hQpos]
    have h1 : 1 ≤ Q * |recipSumInt U e| := by linarith [hint_abs_ge, habs]
    rw [div_le_iff₀ hQpos]
    nlinarith [h1]
  have hp0_ge1 : (1 : ℝ) ≤ (p0 : ℝ) := by
    have hp0nat : 0 < p0 := by
      have hp0pos : (0 : ℝ) < (p0 : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0dom
      exact_mod_cast hp0pos
    exact_mod_cast hp0nat
  have hQprod_le : Q ≤ (2 * (p0 : ℝ)) ^ U.card := by
    have hstep1 : Q ≤ ∏ q ∈ U, (2 * (p0 : ℝ)) := by
      dsimp [Q]
      apply Finset.prod_le_prod₀
      · intro q hq
        have hpp := hFp q (hUsubF hq)
        exact_mod_cast (Nat.zero_le q)
      · intro q hq
        have hqlt := hlt q (hUsubF hq)
        exact_mod_cast le_of_lt hqlt
    have hstep2 : (∏ q ∈ U, (2 * (p0 : ℝ))) = (2 * (p0 : ℝ)) ^ U.card := by
      rw [Finset.prod_const]
    rw [hstep2] at hstep1
    exact hstep1
  have hQle_pos : 0 < (2 * (p0 : ℝ)) ^ U.card := by
    have hp0pos : (0 : ℝ) < (p0 : ℝ) := by
      have : 0 < p0 := by exact_mod_cast (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0dom)
      exact_mod_cast this
    have hbase_ge1 : (1 : ℝ) ≤ 2 * (p0 : ℝ) := by linarith
    exact pow_pos (lt_of_lt_of_le one_pos hbase_ge1) _
  have hlogQ_le1 : Real.log Q ≤ Real.log ((2 * (p0 : ℝ)) ^ U.card) :=
    Real.log_le_log hQpos hQprod_le
  have hlog_pow : Real.log ((2 * (p0 : ℝ)) ^ U.card) =
      (U.card : ℝ) * Real.log (2 * (p0 : ℝ)) := by
    rw [Real.log_pow]
  have hlog2p0_nonneg : 0 ≤ Real.log (2 * (p0 : ℝ)) := by
    apply Real.log_nonneg
    have hp0pos : (0 : ℝ) < (p0 : ℝ) := by
      have : 0 < p0 := by exact_mod_cast (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hp0dom)
      exact_mod_cast this
    linarith
  have hlogQ_le2 : Real.log Q ≤ (U.card : ℝ) * Real.log (2 * (p0 : ℝ)) := by
    rw [hlog_pow] at hlogQ_le1
    exact hlogQ_le1
  have hmU : (U.card : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ) := by
    have hsuppU : (U.card : ℝ) ≤ beta * (S.card : ℝ) := hsupp
    have hβnn : 0 ≤ beta := by unfold beta; norm_num
    have h1 : beta * (S.card : ℝ) ≤ beta * (nSample x p0 : ℝ) :=
      mul_le_mul_of_nonneg_left hmS hβnn
    have h2 : beta * (nSample x p0 : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold sigma61; linarith
    linarith
  have hlogQ_le3 : Real.log Q ≤ 0.998 * x := by
    apply le_trans hlogQ_le2
    exact card_log2p0_bound hs hp0dom (hlogp p0 hp0F) hC1 hCsmall hγhigh hmU
  -- Compare with Dstar * eta
  have hlog_invQ : Real.log (1 / Q) = - Real.log Q := by
    rw [one_div, Real.log_inv]
  have hlogD : Real.log (Dstar x * eta x) = (1 / 1000000 : ℝ) * L x - x := by
    unfold Dstar eta
    have hDpos : 0 < x ^ ((1 : ℝ) / 1000000) := Real.rpow_pos_of_pos hx0 _
    have hetapos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    rw [Real.log_mul (ne_of_gt hDpos) (ne_of_gt hetapos)]
    rw [Real.log_rpow hx0, Real.log_exp]
    rw [show Real.log x = L x from rfl]
    ring
  have hLterm_le : (1 / 1000000 : ℝ) * L x ≤ 0.001 * x := by
    have hq := hs.x_ge_L_sq_div
    have hLle : L x ≤ (L x)^2 / 1000 := by
      have : L x * 1000 ≤ (L x)^2 := by nlinarith [hLbig]
      linarith
    have hx := hq
    nlinarith [hq, hLbig]
  have hlogD_le : Real.log (Dstar x * eta x) ≤ -0.999 * x := by
    rw [hlogD]
    linarith [hLterm_le]
  have hlog_cmp : Real.log (Dstar x * eta x) < Real.log (1 / Q) := by
    rw [hlog_invQ]
    linarith [hlogD_le, hlogQ_le3, hx0]
  have hDeta_pos : 0 < Dstar x * eta x := by
    have hD : 0 < Dstar x := by
      unfold Dstar; exact Real.rpow_pos_of_pos hx0 _
    exact mul_pos hD (Real.exp_pos _)
  have hinvQ_pos : 0 < 1 / Q := by positivity
  have hDlt : Dstar x * eta x < 1 / Q :=
    (Real.log_lt_log_iff hDeta_pos hinvQ_pos).mp hlog_cmp
  -- contradiction
  have : Dstar x * eta x < |recipSumInt U e| := lt_of_lt_of_le hDlt hlow_abs
  exact not_lt_of_ge hsumU this

end

end P312III
