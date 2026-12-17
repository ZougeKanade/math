import P312III.Section7MassBound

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

lemma bad_of_le_of_bad {x y : ℝ} {s : Multiset ℕ} (hxy : x ≤ y)
    (hb : P312.Bad x s) : P312.Bad y s := by
  rintro ⟨t, ht, hlo, hhi⟩
  refine hb ⟨t, ht, ?_, hhi⟩
  have hexp : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hxy)
  linarith

/-- Under `Prop71`, the hypothesis (7.6) implies the sharp conditional
consequence for general multisets. -/
theorem prop71_implies_conditionalSharpConsequence (h71 : Prop71) :
    ConditionalSharpConsequence := by
  intro h76
  rcases h71 with ⟨Clo, Chi, Crho, C73, c10,
    hClo, hChi, hCrho, hC73, hc10, x0, hmain, hW⟩
  have hNoV := not_vupper_of_hyp76 h76 hc10
  have hNo : ∀ᶠ x : ℝ in atTop, ∀ E : Finset ℕ, Config x E →
      ∀ b : ℕ → ℕ, (∀ p ∈ E, alpha x ≤ (b p : ℝ) / (p : ℝ)) →
        Avoids x E b → False := by
    filter_upwards [hNoV, eventually_ge_atTop x0] with x hnoV hx0
    intro E hE b hb havoid
    obtain ⟨r, ρ, hρ, hrlo, hrhi, hrho, h73, hVup⟩ :=
      hmain x hx0 E hE b hb havoid
    exact hnoV E hE hVup
  obtain ⟨C, hCpos, hCev⟩ := compressed_mass_bound hNo
  obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp hCev
  have hdelta_pos : 0 < delta := delta_pos
  have hdelta_lt : delta < 1 / 2 := by unfold delta; norm_num
  have h2d_pos : 0 < 2 - delta := by linarith
  have h2d_ne : 2 - delta ≠ 0 := ne_of_gt h2d_pos
  have hexp_pos : 0 < 1 / (2 - delta) := one_div_pos.mpr h2d_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Xpos : ℝ := max Xc 1
  have hXpos_ge1 : 1 ≤ Xpos := le_max_right _ _
  have hXpos_pos : 0 < Xpos := lt_of_lt_of_le zero_lt_one hXpos_ge1
  have hXpos_ge_Xc : Xc ≤ Xpos := le_max_left _ _
  let Kbound : ℝ := max 4 (1 + 2 * C * Xpos ^ (2 - delta))
  have hKbound_ge4 : 4 ≤ Kbound := le_max_left _ _
  have hKbound_ge1 : 1 < Kbound := by linarith
  have hKbound_pos : 0 < Kbound := by linarith
  let c1 : ℝ := (1 / (4 * C)) ^ (1 / (2 - delta))
  have hc1_pos : 0 < c1 := Real.rpow_pos_of_pos (by positivity) _
  have hc1_pow : c1 ^ (2 - delta) = 1 / (4 * C) := by
    dsimp [c1]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (4 * C))]
    have hmul : (1 / (2 - delta)) * (2 - delta) = 1 := by
      field_simp [h2d_ne]
    rw [hmul, Real.rpow_one]
  let c2 : ℝ := (Real.log 2 / 2) / (Kbound ^ (1 / (2 - delta)))
  have hc2_pos : 0 < c2 := by
    dsimp [c2]
    exact div_pos (by positivity) (Real.rpow_pos_of_pos hKbound_pos _)
  let c : ℝ := min c1 c2
  have hc_pos : 0 < c := lt_min hc1_pos hc2_pos
  refine ⟨c, hc_pos, ?_⟩
  intro K hK s hs_pos hKmass
  have hKpos : 0 < K := lt_trans zero_lt_one hK
  let x : ℝ := c * K ^ (1 / (2 - delta))
  have hx_pos : 0 < x := by
    dsimp [x]
    exact mul_pos hc_pos (Real.rpow_pos_of_pos hKpos _)
  have hc_le_c1 : c ≤ c1 := min_le_left _ _
  have hc_le_c2 : c ≤ c2 := min_le_right _ _
  have hC_c_pow_le : C * c ^ (2 - delta) ≤ 1 / 4 := by
    have hpow_le : c ^ (2 - delta) ≤ c1 ^ (2 - delta) :=
      Real.rpow_le_rpow hc_pos.le hc_le_c1 h2d_pos.le
    have hmul := mul_le_mul_of_nonneg_left hpow_le hCpos.le
    rw [hc1_pow] at hmul
    have heq : C * (1 / (4 * C)) = 1 / 4 := by field_simp [hCpos.ne']
    rwa [heq] at hmul
  have hcK_le : c * Kbound ^ (1 / (2 - delta)) ≤ Real.log 2 / 2 := by
    have hpow_pos : 0 ≤ Kbound ^ (1 / (2 - delta)) :=
      (Real.rpow_pos_of_pos hKbound_pos _).le
    have hmul := mul_le_mul_of_nonneg_right hc_le_c2 hpow_pos
    have heq : c2 * Kbound ^ (1 / (2 - delta)) = Real.log 2 / 2 := by
      dsimp [c2]
      field_simp [(Real.rpow_pos_of_pos hKbound_pos _).ne']
    rwa [heq] at hmul
  have hKexp_eq : (K ^ (1 / (2 - delta))) ^ (2 - delta) = K := by
    rw [← Real.rpow_mul hKpos.le]
    have hmul : (1 / (2 - delta)) * (2 - delta) = 1 := by
      field_simp [h2d_ne]
    rw [hmul, Real.rpow_one]
  have hx_pow : x ^ (2 - delta) = c ^ (2 - delta) * K := by
    dsimp [x]
    rw [Real.mul_rpow hc_pos.le (Real.rpow_pos_of_pos hKpos _).le, hKexp_eq]
  by_cases hKle : K ≤ Kbound
  · -- Small and medium K: deficit at most one half suffices.
    have hhalf_lt : (1 / 2 : ℝ) < P312.mass s := by linarith
    obtain ⟨t, ht, htlo, hthi⟩ := P312.exists_mass_half s hhalf_lt
    have hKpow_le : K ^ (1 / (2 - delta)) ≤ Kbound ^ (1 / (2 - delta)) :=
      Real.rpow_le_rpow hKpos.le hKle hexp_pos.le
    have hx_le : x ≤ Real.log 2 / 2 := by
      dsimp [x]
      have hc_nonneg : 0 ≤ c := hc_pos.le
      have h1 := mul_le_mul_of_nonneg_left hKpow_le hc_nonneg
      have h2 : c * Kbound ^ (1 / (2 - delta)) ≤ Real.log 2 / 2 := hcK_le
      exact h1.trans h2
    have hexp_gt : (1 / 2 : ℝ) < Real.exp (-x) := by
      have hneg : -x ≥ -(Real.log 2 / 2) := by linarith
      have h1 : Real.exp (-(Real.log 2 / 2)) ≤ Real.exp (-x) :=
        Real.exp_le_exp.mpr hneg
      have h2 : (1 / 2 : ℝ) < Real.exp (-(Real.log 2 / 2)) := by
        have hlog : Real.log 2 = 2 * (Real.log 2 / 2) := by ring
        have hinv : Real.exp (-(Real.log 2)) = (1 / 2 : ℝ) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          norm_num
        have hlt : -(Real.log 2) < -(Real.log 2 / 2) := by linarith
        have := Real.exp_lt_exp.mpr hlt
        linarith
      exact h2.trans_le h1
    have hGood_lo : 1 - Real.exp (-x) < P312.mass t := by linarith
    refine ⟨t, ht, hthi, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · exact ⟨t, ht, hGood_lo, hthi⟩
  · -- Large K: contradiction from the compressed-mass bound.
    have hKgt : Kbound < K := lt_of_not_ge hKle
    have hK_ge2 : 2 ≤ K := by linarith
    have hGood : P312.Good x s := by
      by_contra hbad
      have hbadX : P312.Bad x s := hbad
      let x1 : ℝ := max x Xpos
      have hx_le_x1 : x ≤ x1 := le_max_left _ _
      have hXpos_le_x1 : Xpos ≤ x1 := le_max_right _ _
      have hx1_ge1 : 1 ≤ x1 := hXpos_ge1.trans hXpos_le_x1
      have hx1_pos : 0 < x1 := by linarith
      have hx1_ge_Xc : Xc ≤ x1 := hXpos_ge_Xc.trans hXpos_le_x1
      have hbad1 : P312.Bad x1 s := bad_of_le_of_bad hx_le_x1 hbadX
      obtain ⟨t, htBad, htStable, hcompress⟩ :=
        P312.compress hx1_pos hbad1
      have hkmass : K - 1 < P312.mass t := by linarith
      have hmass_bound : P312.mass t ≤ C * x1 ^ (2 - delta) :=
        hXc x1 hx1_ge_Xc t htBad htStable
      have hbound_lt : C * x1 ^ (2 - delta) < K - 1 := by
        by_cases hx_le_X : x ≤ Xpos
        · have hx1_eq : x1 = Xpos := max_eq_right hx_le_X
          rw [hx1_eq]
          have hX_bound : C * Xpos ^ (2 - delta) < (K - 1) / 2 := by
            have hKb2 : 1 + 2 * C * Xpos ^ (2 - delta) ≤ Kbound := le_max_right _ _
            linarith
          linarith
        · have hX_le_x : Xpos ≤ x := le_of_not_ge hx_le_X
          have hx1_eq : x1 = x := max_eq_left hX_le_x
          rw [hx1_eq, hx_pow]
          have hC_c_le : C * c ^ (2 - delta) ≤ 1 / 4 := hC_c_pow_le
          have h1 : C * (c ^ (2 - delta) * K) = (C * c ^ (2 - delta)) * K := by ring
          rw [h1]
          have h2 : (C * c ^ (2 - delta)) * K ≤ (1 / 4) * K :=
            mul_le_mul_of_nonneg_right hC_c_le hKpos.le
          have hK_ge4 : 4 ≤ K := by linarith
          nlinarith
      linarith [hmass_bound, hbound_lt, hkmass]
    obtain ⟨t, ht, hlo, hthi⟩ := hGood
    have hdef_lt : 1 - P312.mass t < Real.exp (-x) := by linarith
    refine ⟨t, ht, hthi, ?_, ?_, ⟨t, ht, hlo, hthi⟩⟩
    · linarith
    · exact hdef_lt

/-- Under the geometric input (7.2)+(7.3) and hypothesis (7.6), the sharp
conditional consequence holds. -/
theorem geom73_implies_conditionalSharpConsequence (hG : Geom73) :
    ConditionalSharpConsequence :=
  prop71_implies_conditionalSharpConsequence (geom73_implies_prop71 hG)

end

end P312III
