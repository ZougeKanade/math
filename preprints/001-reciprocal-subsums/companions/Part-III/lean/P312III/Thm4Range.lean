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

open Finset

noncomputable section

/-- Uniform bound for the projective square sum over `p ∈ F`. -/
noncomputable def smaxBound (B p0 : ℕ) : ℝ :=
  200000 * (B : ℝ) ^ 4 / (p0 : ℝ) +
    1000 * (B : ℝ) ^ 2 * (1 + Real.log (2 * (B : ℝ) + 2))

/-- Uniform average bound for lattice counts over `F` for a primitive
direction with `q ≥ Qlo > T0`. -/
noncomputable def ravgBound (F : Finset ℕ) (B p0 Qhi T0 : ℕ) : ℝ :=
  24 * (B : ℝ) ^ 2 / (p0 : ℝ) +
    6 * (B : ℝ) *
      (1 / (T0 : ℝ) +
        9 * (T0 : ℝ) *
          (Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) / Real.log (p0 : ℝ)) /
            (F.card : ℝ))

lemma smaxBound_nonneg (B p0 : ℕ) : 0 ≤ smaxBound B p0 := by
  unfold smaxBound
  have h1 : (0 : ℝ) ≤ 200000 * (B : ℝ) ^ 4 / (p0 : ℝ) := by positivity
  have hlog : 0 ≤ 1 + Real.log (2 * (B : ℝ) + 2) := by
    have hle : (1 : ℝ) ≤ 2 * (B : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (B : ℝ) := by positivity
      linarith
    have := Real.log_nonneg hle
    linarith
  have h2 : 0 ≤ 1000 * (B : ℝ) ^ 2 * (1 + Real.log (2 * (B : ℝ) + 2)) := by
    apply mul_nonneg (by positivity)
    exact hlog
  linarith

lemma ravgBound_nonneg {F : Finset ℕ} (hFne : F.Nonempty) (B p0 Qhi T0 : ℕ)
    (hp0two : 2 ≤ p0) (hT1 : 1 ≤ T0) :
    0 ≤ ravgBound F B p0 Qhi T0 := by
  unfold ravgBound
  have hp0_pos : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast (show 0 < p0 by omega)
  have hlogp0 : 0 < Real.log (p0 : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < p0 by omega)
  have hlog_arg : (0 : ℝ) ≤ Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) := by
    apply Real.log_nonneg
    have hQ : (0 : ℝ) ≤ (Qhi : ℝ) := by positivity
    have hT : (1 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT1
    nlinarith
  have hFcard_pos : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  have hF1 : (0 : ℝ) < 1 / (T0 : ℝ) := by
    have hTpos : (0 : ℝ) < (T0 : ℝ) := by exact_mod_cast (show 0 < T0 by omega)
    positivity
  have hF2 : 0 ≤ 9 * (T0 : ℝ) *
      (Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) / Real.log (p0 : ℝ)) /
        (F.card : ℝ) := by
    apply div_nonneg
    · apply mul_nonneg (by positivity)
      exact div_nonneg hlog_arg (le_of_lt hlogp0)
    · exact le_of_lt hFcard_pos
  have hmain : 0 ≤ 1 / (T0 : ℝ) +
      9 * (T0 : ℝ) *
        (Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) / Real.log (p0 : ℝ)) /
          (F.card : ℝ) := by linarith
  have h1 : 0 ≤ 24 * (B : ℝ) ^ 2 / (p0 : ℝ) := by positivity
  have h2 : 0 ≤ 6 * (B : ℝ) * (1 / (T0 : ℝ) +
      9 * (T0 : ℝ) *
        (Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) / Real.log (p0 : ℝ)) /
          (F.card : ℝ)) := by
    apply mul_nonneg (by positivity)
    exact hmain
  linarith

lemma dirClassSqSumAt_le_smaxBound {F : Finset ℕ} {B p0 : ℕ}
    (hp0_16 : 16 ≤ p0) (hFp : ∀ p ∈ F, p.Prime) (hFge : ∀ p ∈ F, p0 ≤ p)
    {p : ℕ} (hpF : p ∈ F) :
    dirClassSqSumAt B p ≤ smaxBound B p0 := by
  classical
  have hpp : p.Prime := hFp p hpF
  letI : Fact p.Prime := ⟨hpp⟩
  have hp16 : 16 ≤ p := le_trans hp0_16 (hFge p hpF)
  have h1 := dirClassSqSum_le (p := p) (H := B) hp16
  rw [dirClassSqSumAt_prime hpp]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hp0_pos : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast (show 0 < p0 by omega)
  have hpge : (p0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hFge p hpF
  have hnum_nonneg : (0 : ℝ) ≤ 200000 * (B : ℝ) ^ 4 := by positivity
  have hdiv : 200000 * (B : ℝ) ^ 4 / (p : ℝ) ≤
      200000 * (B : ℝ) ^ 4 / (p0 : ℝ) := by
    rw [div_le_div_iff₀ hp_pos hp0_pos]
    have := mul_le_mul_of_nonneg_left hpge hnum_nonneg
    linarith
  unfold smaxBound
  linarith

lemma avg_dirCount_le_ravgBound {F : Finset ℕ} {B p0 Qhi T0 : ℕ} {c : ℤ × ℤ}
    (hp0two : 2 ≤ p0) (hFp : ∀ p ∈ F, p.Prime) (hFne : F.Nonempty)
    (hFge : ∀ p ∈ F, p0 ≤ p)
    (hcpos : 0 < c.1) (hcop : Nat.Coprime c.1.natAbs c.2.natAbs)
    (hT1 : 1 ≤ T0) (hTq : T0 < max c.1.natAbs c.2.natAbs)
    (hqhi : max c.1.natAbs c.2.natAbs ≤ Qhi) :
    (∑ p ∈ F, (dirCountAt B c.1 c.2 p : ℝ)) / (F.card : ℝ) ≤
      ravgBound F B p0 Qhi T0 := by
  classical
  have h1 := avg_dirCount_le (F := F) (p0 := p0) (B := B) (T := T0)
    (a := c.1) (a' := c.2) hp0two hFp hFne hFge hcpos hcop hT1 hTq
  have hp0_pos : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast (show 0 < p0 by omega)
  have hlogp0 : 0 < Real.log (p0 : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < p0 by omega)
  have hq_le : (max c.1.natAbs c.2.natAbs : ℝ) ≤ (Qhi : ℝ) := by
    exact_mod_cast hqhi
  have hTpos : (1 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT1
  have hlog_le :
      Real.log (2 * (max c.1.natAbs c.2.natAbs : ℝ) * (T0 : ℝ) + 1) ≤
        Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) := by
    apply Real.log_le_log
    · have hqnn : (0 : ℝ) ≤ (max c.1.natAbs c.2.natAbs : ℝ) := by positivity
      have hTnn : (0 : ℝ) ≤ (T0 : ℝ) := by positivity
      nlinarith
    · have hqnn : (0 : ℝ) ≤ (max c.1.natAbs c.2.natAbs : ℝ) := by positivity
      have hTnn : (0 : ℝ) ≤ (T0 : ℝ) := by positivity
      nlinarith
  have hdiv_log :
      Real.log (2 * (max c.1.natAbs c.2.natAbs : ℝ) * (T0 : ℝ) + 1) /
          Real.log (p0 : ℝ) ≤
        Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) / Real.log (p0 : ℝ) :=
    div_le_div_of_nonneg_right hlog_le (le_of_lt hlogp0)
  have hFcard_pos : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hFne
  have hterm : 9 * (T0 : ℝ) *
        (Real.log (2 * (max c.1.natAbs c.2.natAbs : ℝ) * (T0 : ℝ) + 1) /
          Real.log (p0 : ℝ)) / (F.card : ℝ) ≤
      9 * (T0 : ℝ) *
        (Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) / Real.log (p0 : ℝ)) /
          (F.card : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hFcard_pos)
    apply mul_le_mul_of_nonneg_left hdiv_log
    positivity
  have hinner :
      1 / (T0 : ℝ) +
          9 * (T0 : ℝ) *
            (Real.log (2 * (max c.1.natAbs c.2.natAbs : ℝ) * (T0 : ℝ) + 1) /
              Real.log (p0 : ℝ)) / (F.card : ℝ) ≤
        1 / (T0 : ℝ) +
          9 * (T0 : ℝ) *
            (Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) / Real.log (p0 : ℝ)) /
              (F.card : ℝ) := by
    linarith
  have hBnn : (0 : ℝ) ≤ 6 * (B : ℝ) := by positivity
  calc
    (∑ p ∈ F, (dirCountAt B c.1 c.2 p : ℝ)) / (F.card : ℝ)
        ≤ 24 * (B : ℝ) ^ 2 / (p0 : ℝ) +
            6 * (B : ℝ) *
              (1 / (T0 : ℝ) +
                9 * (T0 : ℝ) *
                  (Real.log (2 * (max c.1.natAbs c.2.natAbs : ℝ) * (T0 : ℝ) + 1) /
                    Real.log (p0 : ℝ)) / (F.card : ℝ)) := h1
    _ ≤ 24 * (B : ℝ) ^ 2 / (p0 : ℝ) +
            6 * (B : ℝ) *
              (1 / (T0 : ℝ) +
                9 * (T0 : ℝ) *
                  (Real.log (2 * (Qhi : ℝ) * (T0 : ℝ) + 1) / Real.log (p0 : ℝ)) /
                    (F.card : ℝ)) := by
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_left hinner hBnn
    _ = ravgBound F B p0 Qhi T0 := rfl

/-- Range-counting bound obtained by combining the combinatorial injection,
the elementary symmetric sum estimate, and the uniform lattice bounds. -/
lemma card_range_goodUnions_le {x : ℝ} {F : Finset ℕ}
    {B p0 Qlo Qhi j f l T0 Lmult : ℕ} {Ds : Finset (ℤ × ℤ)}
    (G : Finset (Finset ℕ))
    (hG_pow : ∀ U ∈ G, U ∈ F.powersetCard l)
    (hFp : ∀ p ∈ F, p.Prime) (hFne : F.Nonempty)
    (hFge : ∀ p ∈ F, p0 ≤ p) (hFlt : ∀ p ∈ F, p < 2 * p0)
    (hBlt : B < p0) (hp0_16 : 16 ≤ p0)
    (hpow : (2 * p0) ^ (l - f) < p0 ^ f) (hfl : f ≤ l)
    (hDs_prim : ∀ c ∈ Ds, 0 < c.1 ∧ Nat.Coprime c.1.natAbs c.2.natAbs)
    (hDs_lo : ∀ c ∈ Ds, Qlo ≤ max c.1.natAbs c.2.natAbs)
    (hDs_hi : ∀ c ∈ Ds, max c.1.natAbs c.2.natAbs ≤ Qhi)
    (hprod : 8 * Qhi ^ 2 < p0 ^ j) (h2j : 2 * j ≤ f)
    (hT1 : 1 ≤ T0) (hT0Q : T0 < Qlo)
    (hassign : ∀ U, U ∈ G →
      ∃ d d' : ℕ → ℤ, ∃ c ∈ Ds, ∃ ℓ : ℤ,
        PairOn x U B d d' ∧ LinIndep d d' ∧ |ℓ| ≤ (Lmult : ℤ) ∧
          intRecipNum U d = ℓ * c.1 ∧ intRecipNum U d' = ℓ * c.2) :
    (G.card : ℝ) ≤
      ((2 * Lmult + 1 : ℕ) : ℝ) * (Nat.choose F.card j : ℝ) *
        (((F.card : ℝ) * smaxBound B p0) ^ j / (Nat.factorial j : ℝ)) *
        (((F.card : ℝ) * ravgBound F B p0 Qhi T0) ^ (f - 2 * j) /
          (Nat.factorial (f - 2 * j) : ℝ)) := by
  classical
  have hp0two : 2 ≤ p0 := by omega
  have hcard := card_goodUnions_le (x := x) (F := F) (B := B) (p0 := p0)
    (l := l) (f := f) (Ds := Ds) (Lmult := Lmult) G hG_pow hFp hFge hFlt hBlt
    hpow hfl hassign
  have hcardR : (G.card : ℝ) ≤
      ((2 * Lmult + 1 : ℕ) : ℝ) *
        ((∑ c ∈ Ds, (goodFronts F B f c).card : ℕ) : ℝ) := by
    have h : (G.card : ℝ) ≤
        (((2 * Lmult + 1) * ∑ c ∈ Ds, (goodFronts F B f c).card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    simpa [Nat.cast_mul] using h
  have hsum_esym :
      ((∑ c ∈ Ds, (goodFronts F B f c).card : ℕ) : ℝ) =
        ∑ c ∈ Ds, esym F (fun p => (dirCountAt B c.1 c.2 p : ℝ)) f := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro c hc
    exact card_goodFronts_eq_esym c hFp
  rw [hsum_esym] at hcardR
  have hSmax : ∀ p ∈ F, dirClassSqSumAt B p ≤ smaxBound B p0 :=
    fun p hp => dirClassSqSumAt_le_smaxBound hp0_16 hFp hFge hp
  have hSmax_nn : 0 ≤ smaxBound B p0 := smaxBound_nonneg B p0
  have hRavg : ∀ c ∈ Ds,
      (∑ p ∈ F, (dirCountAt B c.1 c.2 p : ℝ)) ≤
        (F.card : ℝ) * ravgBound F B p0 Qhi T0 := by
    intro c hc
    have hFcard_pos : (0 : ℝ) < (F.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hFne
    have h1 := avg_dirCount_le_ravgBound (F := F) (B := B) (p0 := p0)
      (Qhi := Qhi) (T0 := T0) (c := c) hp0two hFp hFne hFge
      (hDs_prim c hc).1 (hDs_prim c hc).2 hT1
      (lt_of_lt_of_le hT0Q (hDs_lo c hc)) (hDs_hi c hc)
    rw [div_le_iff₀ hFcard_pos] at h1
    simpa [mul_comm] using h1
  have hRavg_nn : 0 ≤ ravgBound F B p0 Qhi T0 :=
    ravgBound_nonneg hFne B p0 Qhi T0 hp0two hT1
  have hsum_bound := sum_esym_dirCount_le (F := F) (B0 := B) (Ds := Ds)
    (p0 := p0) (Qhi := Qhi) (f := f) (j := j)
    (Smax := smaxBound B p0) (Ravg := ravgBound F B p0 Qhi T0)
    hFp hFge hFne hDs_prim hDs_hi hprod h2j hSmax hSmax_nn hRavg hRavg_nn
  have hK_nn : (0 : ℝ) ≤ ((2 * Lmult + 1 : ℕ) : ℝ) := by positivity
  calc
    (G.card : ℝ)
        ≤ ((2 * Lmult + 1 : ℕ) : ℝ) *
            ∑ c ∈ Ds, esym F (fun p => (dirCountAt B c.1 c.2 p : ℝ)) f := hcardR
    _ ≤ ((2 * Lmult + 1 : ℕ) : ℝ) *
          ((Nat.choose F.card j : ℝ) *
            (((F.card : ℝ) * smaxBound B p0) ^ j / (Nat.factorial j : ℝ)) *
            (((F.card : ℝ) * ravgBound F B p0 Qhi T0) ^ (f - 2 * j) /
              (Nat.factorial (f - 2 * j) : ℝ))) := by
          apply mul_le_mul_of_nonneg_left hsum_bound hK_nn
    _ = ((2 * Lmult + 1 : ℕ) : ℝ) * (Nat.choose F.card j : ℝ) *
          (((F.card : ℝ) * smaxBound B p0) ^ j / (Nat.factorial j : ℝ)) *
          (((F.card : ℝ) * ravgBound F B p0 Qhi T0) ^ (f - 2 * j) /
            (Nat.factorial (f - 2 * j) : ℝ)) := by ring

end

end P312III
