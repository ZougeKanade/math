import P312III.InjAverage
import P312III.BoxFourier
import P312III.FejerBound
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-! ### Symmetry of centered residues and prime factors -/

lemma cres_neg_abs {p : ℕ} (hp : 0 < p) (n : ℤ) :
    |(cres p (-n) : ℤ)| = |(cres p n : ℤ)| := by
  have h1 : |(cres p (-n) : ℤ)| ≤ |(cres p n : ℤ)| := by
    have hdvd : (p : ℤ) ∣ (-n) - (-(cres p n)) := by
      have h : (p : ℤ) ∣ -(n - cres p n) :=
        dvd_neg.mpr (P312.centered_dvd p n)
      convert h using 1
      ring
    have hmin := P312.centered_min hp (-n) (-(cres p n)) hdvd
    rw [show P312.centered p (-n) = cres p (-n) from rfl, abs_neg] at hmin
    exact hmin
  have h2 : |(cres p n : ℤ)| ≤ |(cres p (-n) : ℤ)| := by
    have hdvd : (p : ℤ) ∣ n - (-(cres p (-n))) := by
      have h : (p : ℤ) ∣ -((-n) - cres p (-n)) :=
        dvd_neg.mpr (P312.centered_dvd p (-n))
      convert h using 1
      ring
    have hmin := P312.centered_min hp n (-(cres p (-n))) hdvd
    rw [show P312.centered p n = cres p n from rfl, abs_neg] at hmin
    exact hmin
  exact le_antisymm h1 h2

lemma cres_neg_abs_real {p : ℕ} (hp : 0 < p) (n : ℤ) :
    |(cres p (-n) : ℝ)| = |(cres p n : ℝ)| := by
  have h := cres_neg_abs hp n
  exact_mod_cast h

lemma factorSum_conj (p M : ℕ) (n : ℤ) :
    starRingEnd ℂ (factorSum p M n) = factorSum p M (-n) := by
  unfold factorSum
  rw [map_mul, map_sum]
  have hscalar :
      starRingEnd ℂ ((((1 : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
        (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ) := by
    exact Complex.conj_ofReal _
  rw [hscalar]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  calc
    starRingEnd ℂ (cphase (((n : ℝ) * (u : ℝ)) / (p : ℝ)))
        = cphase (-(((n : ℝ) * (u : ℝ)) / (p : ℝ))) := conj_cphase _
    _ = cphase (((-(n : ℝ)) * (u : ℝ)) / (p : ℝ)) := by
          congr 1
          ring

lemma factorSum_neg_norm (p M : ℕ) (n : ℤ) :
    ‖factorSum p M (-n)‖ = ‖factorSum p M n‖ := by
  rw [← factorSum_conj p M n, Complex.norm_conj]

lemma tupleChar_neg_norm (x a : ℝ) {m : ℕ} (f : Fin m → ℕ) (n : ℤ) :
    ‖tupleChar x a f (-n)‖ = ‖tupleChar x a f n‖ := by
  unfold tupleChar
  rw [norm_prod, norm_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [factorSum_neg_norm]

lemma tupleChar_norm_le_one (x a : ℝ) {m : ℕ} (f : Fin m → ℕ)
    (hfpos : ∀ i, 0 < f i) (n : ℤ) :
    ‖tupleChar x a f n‖ ≤ 1 := by
  unfold tupleChar
  rw [norm_prod]
  calc
    (∏ i : Fin m, ‖factorSum (f i) (cap2 x a (f i) + 1) n‖)
        ≤ ∏ _i : Fin m, (1 : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro i hi
            exact norm_nonneg _
          · intro i hi
            exact factorSum_norm_le_one _ _ n (hfpos i)
    _ = 1 := by simp

/-- A prime with large centered residue contributes at most `1/200` to the
box characteristic function when `H = 100 m / λ`. -/
lemma factorSum_small_of_residue_large (x a : ℝ) {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hm2 : m = m2 x) (hlam : 0 < lam x a) (n : ℤ)
    (hbig : 100 * (m : ℝ) / lam x a + 1 < |(cres p n : ℝ)|) :
    ‖factorSum p (cap2 x a p + 1) n‖ ≤ 1 / 200 := by
  subst hm2
  have hmR : 0 < (m2 x : ℝ) := by exact_mod_cast hm
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  let Mp : ℕ := cap2 x a p + 1
  have hMpos : 0 < Mp := by dsimp [Mp]; omega
  have hMposR : 0 < (Mp : ℝ) := by exact_mod_cast hMpos
  have hrespos : 0 < |(cres p n : ℝ)| := by
    have hzero : 0 < 100 * (m2 x : ℝ) / lam x a := by positivity
    linarith
  have hne : cres p n ≠ 0 := by
    intro h0
    rw [h0] at hrespos
    simp at hrespos
  have hbound := factorSum_norm_le_inv p Mp n hp hMpos hne
  have hMgt : lam x a * (p : ℝ) / (m2 x : ℝ) < (Mp : ℝ) := by
    dsimp [Mp, cap2]
    push_cast
    exact Nat.lt_floor_add_one _
  have h2 : 100 * (m2 x : ℝ) / lam x a < |(cres p n : ℝ)| := by linarith
  have h2pos : 0 < 100 * (m2 x : ℝ) / lam x a := by positivity
  have hprod1 : (lam x a * (p : ℝ) / (m2 x : ℝ)) * (100 * (m2 x : ℝ) / lam x a) <
      (Mp : ℝ) * (100 * (m2 x : ℝ) / lam x a) :=
    mul_lt_mul_of_pos_right hMgt h2pos
  have hprod2 : (Mp : ℝ) * (100 * (m2 x : ℝ) / lam x a) <
      (Mp : ℝ) * |(cres p n : ℝ)| :=
    mul_lt_mul_of_pos_left h2 hMposR
  have hleft : (lam x a * (p : ℝ) / (m2 x : ℝ)) * (100 * (m2 x : ℝ) / lam x a) =
      100 * (p : ℝ) := by
    field_simp [hlam.ne', hmR.ne']
  have hdenom : 200 * (p : ℝ) < 2 * (Mp : ℝ) * |(cres p n : ℝ)| := by
    nlinarith
  calc
    ‖factorSum p Mp n‖ ≤ (p : ℝ) / (2 * (Mp : ℝ) * |(cres p n : ℝ)|) := hbound
    _ ≤ 1 / 200 := by
      have hdenpos : 0 < 2 * (Mp : ℝ) * |(cres p n : ℝ)| := by positivity
      rw [div_le_div_iff₀ hdenpos (by norm_num)]
      nlinarith

/-! ### Averages over injective samples -/

lemma injSamples_card_pos_of_two_mul_le (E : Finset ℕ) (m : ℕ)
    (hE : 0 < E.card) (h2m : 2 * m ≤ E.card) :
    0 < (injSamples E m).card := by
  have hge := injSamples_card_ge E m h2m
  have hposR : (0 : ℝ) < ((E.card : ℝ) / 2) ^ m := by
    have hN : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE
    positivity
  have hcardR : (0 : ℝ) < ((injSamples E m).card : ℝ) := lt_of_lt_of_le hposR hge
  exact_mod_cast hcardR

lemma avg_tupleChar_le_one (x a : ℝ) {m : ℕ} {E : Finset ℕ} {n : ℤ}
    (hE : 0 < E.card) (h2m : 2 * m ≤ E.card)
    (hprime : ∀ p ∈ E, p.Prime) :
    (1 / ((injSamples E m).card : ℝ)) *
      (∑ f ∈ injSamples E m, ‖tupleChar x a f n‖) ≤ 1 := by
  have hcardpos := injSamples_card_pos_of_two_mul_le E m hE h2m
  have hcardR : (0 : ℝ) < ((injSamples E m).card : ℝ) := by exact_mod_cast hcardpos
  have hterm (f : Fin m → ℕ) (hf : f ∈ injSamples E m) :
      ‖tupleChar x a f n‖ ≤ 1 := by
    have hmem := mem_injSamples_iff.mp hf
    have hfpos : ∀ i, 0 < f i := fun i => by
      have hp := hprime (f i) (hmem.1 i)
      exact hp.pos
    exact tupleChar_norm_le_one x a f hfpos n
  have hsum : (∑ f ∈ injSamples E m, ‖tupleChar x a f n‖) ≤
      ((injSamples E m).card : ℝ) := by
    calc
      (∑ f ∈ injSamples E m, ‖tupleChar x a f n‖)
          ≤ ∑ _f ∈ injSamples E m, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro f hf
            exact hterm f hf
      _ = ((injSamples E m).card : ℝ) := by simp
  calc
    (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m, ‖tupleChar x a f n‖)
        ≤ (1 / ((injSamples E m).card : ℝ)) * ((injSamples E m).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp [hcardR.ne']

/-- For a frequency which is not eligible, the average characteristic norm over
injective `m`-samples decays like `(2(ρ+1/200))^m`. -/
lemma avg_tupleChar_le_of_notEligible
    (x a : ℝ) {m : ℕ} {E : Finset ℕ} {U ρ : ℝ} {n : ℤ}
    (hE : 0 < E.card) (h2m : 2 * m ≤ E.card)
    (hprime : ∀ p ∈ E, p.Prime) (hlam : 0 < lam x a) (hm : 0 < m)
    (hm2 : m = m2 x) (hρ0 : 0 ≤ ρ)
    (hn0 : 0 ≤ (n : ℝ)) (hnU : (n : ℝ) ≤ U)
    (hnot : n ∉ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ) :
    (1 / ((injSamples E m).card : ℝ)) *
      (∑ f ∈ injSamples E m, ‖tupleChar x a f n‖)
      ≤ (2 * (ρ + 1/200)) ^ m := by
  classical
  let H : ℝ := 100 * (m : ℝ) / lam x a
  let near : Finset ℕ := E.filter fun p => |(cres p n : ℝ)| ≤ H + 1
  have hnotElig : ¬ Eligible E H U ρ n := by
    intro hEl
    exact hnot (mem_eligibleFin.mpr hEl)
  have hcount : ¬ (ρ * (E.card : ℝ) ≤ (near.card : ℝ)) := by
    intro hc
    apply hnotElig
    unfold Eligible
    exact ⟨hn0, hnU, hc⟩
  have hcountlt : (near.card : ℝ) < ρ * (E.card : ℝ) := lt_of_not_ge hcount
  let w : ℕ → ℝ := fun p => ‖factorSum p (cap2 x a p + 1) n‖
  have hw_nonneg : ∀ p ∈ E, 0 ≤ w p := fun p hp => norm_nonneg _
  have hsum_le : (∑ p ∈ E, w p) ≤ (ρ + 1/200) * (E.card : ℝ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := E)
      (p := fun p => |(cres p n : ℝ)| ≤ H + 1) (f := w)
    have hsmall : ∀ p ∈ E, p ∉ near → w p ≤ 1 / 200 := by
      intro p hp hpn
      have hp_not : ¬ |(cres p n : ℝ)| ≤ H + 1 := by
        intro hle
        exact hpn (Finset.mem_filter.mpr ⟨hp, hle⟩)
      have hbig : H + 1 < |(cres p n : ℝ)| := lt_of_not_ge hp_not
      have hp_pos : 0 < p := (hprime p hp).pos
      exact factorSum_small_of_residue_large x a hp_pos hm hm2 hlam n hbig
    have hlarge_le_one : ∀ p ∈ near, w p ≤ 1 := by
      intro p hp
      have hpE := (Finset.mem_filter.mp hp).1
      have hp_pos : 0 < p := (hprime p hpE).pos
      exact factorSum_norm_le_one p (cap2 x a p + 1) n hp_pos
    have h1 : (∑ p ∈ near, w p) ≤ (near.card : ℝ) := by
      calc
        (∑ p ∈ near, w p) ≤ ∑ _p ∈ near, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact hlarge_le_one p hp
        _ = (near.card : ℝ) := by simp
    have h2 : (∑ p ∈ E.filter (fun p => ¬ |(cres p n : ℝ)| ≤ H + 1), w p)
        ≤ (E.card : ℝ) * (1 / 200) := by
      calc
        (∑ p ∈ E.filter (fun p => ¬ |(cres p n : ℝ)| ≤ H + 1), w p)
            ≤ ∑ _p ∈ E.filter (fun p => ¬ |(cres p n : ℝ)| ≤ H + 1), (1 / 200 : ℝ) := by
              apply Finset.sum_le_sum
              intro p hp
              have hpE := (Finset.mem_filter.mp hp).1
              have hpn : p ∉ near := by
                intro hmem
                have hle := (Finset.mem_filter.mp hmem).2
                exact (Finset.mem_filter.mp hp).2 hle
              exact hsmall p hpE hpn
        _ = ((E.filter (fun p => ¬ |(cres p n : ℝ)| ≤ H + 1)).card : ℝ) * (1 / 200) := by
              simp
        _ ≤ (E.card : ℝ) * (1 / 200) := by
              have hcard_filter :
                  ((E.filter (fun p => ¬ |(cres p n : ℝ)| ≤ H + 1)).card : ℝ) ≤
                    (E.card : ℝ) := by
                exact_mod_cast Finset.card_filter_le _ _
              exact mul_le_mul_of_nonneg_right hcard_filter (by norm_num)
    have hEcard : (0 : ℝ) ≤ (E.card : ℝ) := by positivity
    have hnear0 : (0 : ℝ) ≤ (near.card : ℝ) := by positivity
    calc
      (∑ p ∈ E, w p)
          = (∑ p ∈ near, w p) +
              (∑ p ∈ E.filter (fun p => ¬ |(cres p n : ℝ)| ≤ H + 1), w p) := by
                rw [hsplit]
      _ ≤ (near.card : ℝ) + (E.card : ℝ) * (1 / 200) := add_le_add h1 h2
      _ ≤ (ρ * (E.card : ℝ)) + (E.card : ℝ) * (1 / 200) := by
            have : (near.card : ℝ) ≤ ρ * (E.card : ℝ) := le_of_lt hcountlt
            linarith
      _ = (ρ + 1/200) * (E.card : ℝ) := by ring
  have hrewrite : ∀ f ∈ injSamples E m,
      ‖tupleChar x a f n‖ = ∏ i : Fin m, w (f i) := by
    intro f hf
    unfold tupleChar
    rw [norm_prod]
  have hcardpos := injSamples_card_pos_of_two_mul_le E m hE h2m
  calc
    (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m, ‖tupleChar x a f n‖)
        = (1 / ((injSamples E m).card : ℝ)) *
            (∑ f ∈ injSamples E m, ∏ i : Fin m, w (f i)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro f hf
          exact hrewrite f hf
    _ ≤ (2 * (∑ p ∈ E, w p) / (E.card : ℝ)) ^ m :=
          inj_avg_prod_le E m w hw_nonneg hE h2m
    _ ≤ (2 * (ρ + 1/200)) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          have hEpos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE
          rw [div_le_iff₀ hEpos]
          nlinarith [hsum_le]

lemma avg_tupleChar_le_of_notEligible_neg
    (x a : ℝ) {m : ℕ} {E : Finset ℕ} {U ρ : ℝ} {n : ℤ}
    (hE : 0 < E.card) (h2m : 2 * m ≤ E.card)
    (hprime : ∀ p ∈ E, p.Prime) (hlam : 0 < lam x a) (hm : 0 < m)
    (hm2 : m = m2 x) (hρ0 : 0 ≤ ρ)
    (hn0 : (n : ℝ) ≤ 0) (hnU : -U ≤ (n : ℝ))
    (hnot : -n ∉ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ) :
    (1 / ((injSamples E m).card : ℝ)) *
      (∑ f ∈ injSamples E m, ‖tupleChar x a f n‖)
      ≤ (2 * (ρ + 1/200)) ^ m := by
  have h := avg_tupleChar_le_of_notEligible (x := x) (a := a) (m := m) (E := E)
    (U := U) (ρ := ρ) (n := -n) hE h2m hprime hlam hm hm2 hρ0
    (by push_cast; linarith) (by push_cast; linarith) hnot
  have hrewrite : (∑ f ∈ injSamples E m, ‖tupleChar x a f n‖) =
      (∑ f ∈ injSamples E m, ‖tupleChar x a f (-n)‖) := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [tupleChar_neg_norm]
  rw [hrewrite]
  exact h

/-- Pointwise average bound at a frequency `n` with `|n| ≤ U`. -/
lemma avg_tupleChar_bound
    (x a : ℝ) {m : ℕ} {E : Finset ℕ} {U ρ : ℝ} {n : ℤ}
    (hE : 0 < E.card) (h2m : 2 * m ≤ E.card)
    (hprime : ∀ p ∈ E, p.Prime) (hlam : 0 < lam x a) (hm : 0 < m)
    (hm2 : m = m2 x) (hρ0 : 0 ≤ ρ)
    (hnU : |(n : ℝ)| ≤ U) :
    (1 / ((injSamples E m).card : ℝ)) *
      (∑ f ∈ injSamples E m, ‖tupleChar x a f n‖)
      ≤ if (n ∈ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ ∨
            -n ∈ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ)
          then 1 else (2 * (ρ + 1/200)) ^ m := by
  classical
  by_cases hcond : n ∈ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ ∨
      -n ∈ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ
  · have hif : (if (n ∈ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ ∨
          -n ∈ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ)
        then (1 : ℝ) else (2 * (ρ + 1/200)) ^ m) = 1 := by simp [hcond]
    rw [hif]
    exact avg_tupleChar_le_one x a hE h2m hprime
  · have hif : (if (n ∈ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ ∨
          -n ∈ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ)
        then (1 : ℝ) else (2 * (ρ + 1/200)) ^ m) = (2 * (ρ + 1/200)) ^ m := by
      simp [hcond]
    rw [hif]
    have hnn : n ∉ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ := fun h => hcond (Or.inl h)
    have hneg : -n ∉ eligibleFin E (100 * (m : ℝ) / lam x a) U ρ := fun h => hcond (Or.inr h)
    have hlb := abs_le.mp hnU
    by_cases hn0 : 0 ≤ (n : ℝ)
    · exact avg_tupleChar_le_of_notEligible x a hE h2m hprime hlam hm hm2 hρ0
        hn0 hlb.2 hnn
    · push Not at hn0
      have hnUneg : -U ≤ (n : ℝ) := hlb.1
      exact avg_tupleChar_le_of_notEligible_neg x a hE h2m hprime hlam hm hm2 hρ0
        hn0.le hnUneg hneg

/-- Summing the pointwise bounds over all integer frequencies in `[-K,K]`. -/
lemma sum_avg_tupleChar_le
    (x a : ℝ) {m K : ℕ} {E : Finset ℕ} {U ρ Celig : ℝ}
    (hE : 0 < E.card) (h2m : 2 * m ≤ E.card)
    (hprime : ∀ p ∈ E, p.Prime) (hlam : 0 < lam x a) (hm : 0 < m)
    (hm2 : m = m2 x) (hρ0 : 0 ≤ ρ) (hKpos : 0 < K) (hKU : (K : ℝ) ≤ U)
    (hc1 : 2 * (ρ + 1/200) ≤ 1)
    (heligible : ((eligibleFin E (100 * (m : ℝ) / lam x a) U ρ).card : ℝ) ≤ Celig) :
    (1 / ((injSamples E m).card : ℝ)) *
        (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ∑ f ∈ injSamples E m, ‖tupleChar x a f n‖)
        ≤ 2 * Celig + (2 * (K : ℝ) + 1) * (2 * (ρ + 1/200)) ^ m := by
  classical
  let elig := eligibleFin E (100 * (m : ℝ) / lam x a) U ρ
  let c : ℝ := 2 * (ρ + 1/200)
  let cond : ℤ → Prop := fun n => n ∈ elig ∨ -n ∈ elig
  let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1' : c ≤ 1 := by simpa [c] using hc1
  have hpow_le_one : c ^ m ≤ 1 := pow_le_one₀ hc0 hc1'
  have hpow_nonneg : 0 ≤ c ^ m := pow_nonneg hc0 m
  have hcardpos := injSamples_card_pos_of_two_mul_le E m hE h2m
  have hcardR : (0 : ℝ) < ((injSamples E m).card : ℝ) := by exact_mod_cast hcardpos
  have hterm (n : ℤ) (hn : n ∈ I) :
      (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m, ‖tupleChar x a f n‖)
        ≤ if cond n then 1 else c ^ m := by
    have hmem := Finset.mem_Icc.mp hn
    have hn_abs_int : |n| ≤ (K : ℤ) := abs_le.mpr ⟨hmem.1, hmem.2⟩
    have hn_abs_real : |(n : ℝ)| ≤ (K : ℝ) := by
      have hcast : (|n| : ℝ) ≤ (K : ℝ) := by exact_mod_cast hn_abs_int
      simpa [Int.cast_abs] using hcast
    have hnU : |(n : ℝ)| ≤ U := hn_abs_real.trans hKU
    have hb := avg_tupleChar_bound (x := x) (a := a) (m := m) (E := E)
      (U := U) (ρ := ρ) (n := n) hE h2m hprime hlam hm hm2 hρ0 hnU
    simpa [cond, elig, c] using hb
  have hstep1 :
      (1 / ((injSamples E m).card : ℝ)) *
          (∑ n ∈ I, ∑ f ∈ injSamples E m, ‖tupleChar x a f n‖)
        ≤ ∑ n ∈ I, (if cond n then (1 : ℝ) else c ^ m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun n hn => hterm n hn)
  have hit (n : ℤ) :
      (if cond n then (1 : ℝ) else c ^ m) =
        c ^ m + (if cond n then (1 - c ^ m) else 0) := by
    by_cases h : cond n <;> simp [h]
  have hstep2 :
      (∑ n ∈ I, (if cond n then (1 : ℝ) else c ^ m))
        = (I.card : ℝ) * c ^ m +
            ∑ n ∈ I, (if cond n then (1 - c ^ m) else 0) := by
    calc
      (∑ n ∈ I, (if cond n then (1 : ℝ) else c ^ m))
          = ∑ n ∈ I, (c ^ m + (if cond n then (1 - c ^ m) else 0)) := by
            apply Finset.sum_congr rfl
            intro n hn
            exact hit n
      _ = (∑ _n ∈ I, c ^ m) + ∑ n ∈ I, (if cond n then (1 - c ^ m) else 0) := by
            rw [Finset.sum_add_distrib]
      _ = (I.card : ℝ) * c ^ m +
            ∑ n ∈ I, (if cond n then (1 - c ^ m) else 0) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  let A : Finset ℤ := I.filter cond
  have hstep3 :
      (∑ n ∈ I, (if cond n then (1 - c ^ m) else 0)) ≤ (A.card : ℝ) := by
    calc
      (∑ n ∈ I, (if cond n then (1 - c ^ m) else 0))
          ≤ ∑ n ∈ I, (if cond n then (1 : ℝ) else 0) := by
            apply Finset.sum_le_sum
            intro n hn
            by_cases h : cond n
            · have hif1 : (if cond n then (1 - c ^ m) else 0) = 1 - c ^ m := by simp [h]
              have hif2 : (if cond n then (1 : ℝ) else 0) = 1 := by simp [h]
              rw [hif1, hif2]
              linarith [hpow_nonneg]
            · simp [h]
      _ = (A.card : ℝ) := by
            dsimp [A]
            rw [Finset.sum_boole]
  have hIcccard : (I.card : ℝ) = 2 * (K : ℝ) + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    have harg : (K : ℤ) + 1 - (-(K : ℤ)) = ((2 * K + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [harg]
    rw [Int.toNat_natCast]
    push_cast
    ring
  have hAcard : (A.card : ℝ) ≤ 2 * Celig := by
    let negElig : Finset ℤ := elig.image (fun q : ℤ => -q)
    have hsub : A ⊆ elig ∪ negElig := by
      intro n hn
      have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
      have hcond : cond n := (Finset.mem_filter.mp hn).2
      rw [Finset.mem_union]
      dsimp [cond] at hcond
      by_cases h1 : n ∈ elig
      · exact Or.inl h1
      · right
        dsimp [negElig]
        rw [Finset.mem_image]
        exact ⟨-n, hcond.resolve_left h1, neg_neg n⟩
    have hcard_union : (A.card : ℝ) ≤ ((elig ∪ negElig).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcard_le : ((elig ∪ negElig).card : ℝ) ≤
        (elig.card : ℝ) + (negElig.card : ℝ) := by
      exact_mod_cast Finset.card_union_le elig negElig
    have hnegcard : negElig.card = elig.card := by
      dsimp [negElig]
      exact Finset.card_image_of_injective _ (fun a b hab => by simpa using congrArg Neg.neg hab)
    have hnegcardR : (negElig.card : ℝ) = (elig.card : ℝ) := by exact_mod_cast hnegcard
    have helig_le : (elig.card : ℝ) ≤ Celig := heligible
    linarith
  calc
    (1 / ((injSamples E m).card : ℝ)) *
        (∑ n ∈ I, ∑ f ∈ injSamples E m, ‖tupleChar x a f n‖)
        ≤ ∑ n ∈ I, (if cond n then (1 : ℝ) else c ^ m) := hstep1
    _ = (I.card : ℝ) * c ^ m +
          ∑ n ∈ I, (if cond n then (1 - c ^ m) else 0) := hstep2
    _ ≤ (I.card : ℝ) * c ^ m + (A.card : ℝ) := by
          have := hstep3
          linarith
    _ = (2 * (K : ℝ) + 1) * c ^ m + (A.card : ℝ) := by rw [hIcccard]
    _ ≤ (2 * (K : ℝ) + 1) * c ^ m + 2 * Celig := by linarith [hAcard]
    _ = 2 * Celig + (2 * (K : ℝ) + 1) * (2 * (ρ + 1/200)) ^ m := by
          dsimp [c]
          ring

/-- The characteristic function on the image of an injective tuple agrees with
the tuple characteristic function. -/
lemma boxChar_image_eq_tupleChar (x a : ℝ) {m : ℕ} (f : Fin m → ℕ)
    (hf : Function.Injective f) (n : ℤ) :
    boxChar x a (Finset.univ.image f) n = tupleChar x a f n := by
  classical
  unfold boxChar tupleChar
  let S : Finset ℕ := Finset.univ.image f
  change (∏ p : S, factorSum (p : ℕ) (cap2 x a (p : ℕ) + 1) n) =
    ∏ i : Fin m, factorSum (f i) (cap2 x a (f i) + 1) n
  rw [Finset.prod_coe_sort (s := S)
    (f := fun p : ℕ => factorSum p (cap2 x a p + 1) n)]
  rw [Finset.prod_image (g := f)]
  exact hf.injOn

end

end P312III
