module

public import P312II.SampleCount
public import P312II.SampleHConditions
public import P312II.Tables

@[expose] public section

open scoped BigOperators Classical
open MeasureTheory Set

namespace P312II

noncomputable section

set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

/-- The absolute gain used by the random-subset estimate. -/
def tableC : ℝ := (3 / 4 : ℝ) * extraGap

/-- The absolute constant c_* in Lemma 2.2. -/
def tableCstar : ℝ := tableC / 4

/-- The absolute lower threshold R_0 in Lemma 2.2. -/
def tableR0 : ℝ := max 4 (4 * Real.log 320 / (3 * tableC))

lemma tableC_pos : 0 < tableC := by
  dsimp [tableC]
  exact mul_pos (by norm_num) extraGap_pos

lemma tableCstar_pos : 0 < tableCstar := by
  dsimp [tableCstar]
  exact div_pos tableC_pos (by norm_num)

lemma four_le_tableR0 : 4 ≤ tableR0 := le_max_left _ _

lemma tableR0_pos : 0 < tableR0 := lt_of_lt_of_le (by norm_num) four_le_tableR0

/-- All elementary numerical inequalities required to run the finite Fourier
sampling argument.  They will be discharged eventually in a separate module. -/
structure FourierNumeric (P : Finset ℕ) (x y R : ℝ) (T : ℕ) : Prop where
  hy : 0 < y
  hx0 : 0 ≤ x
  hTpos : 0 < T
  hm : 0 < sampleM T (x / y)
  hJpos : 0 < sampleJ x
  hPpos : ∀ p ∈ P, 0 < p
  hparlow : Real.exp (-y) < 3 / (8 * (T : ℝ))
  hparup : 5 / (8 * (T : ℝ)) +
      5 / (8 * (sampleM T (x / y) : ℝ)) + Real.exp (-y) ≤ 2 / R
  hA10 : (1 / 10 : ℝ) ≤ 2 * (Nat.floor (x ^ 4) : ℝ) + 1
  hphaseA : 2 * Real.pi * (2 * (Nat.floor (x ^ 4) : ℝ) + 1) * (T : ℝ) *
      Real.exp (-y) ≤ 1 / 4
  hbfA : Real.exp (-x) * (2 * (Nat.floor (x ^ 4) : ℝ) + 1) ≤ bumpNearD
  hAa : 2 * (Nat.floor (x ^ 4) : ℝ) + 1 ≤ Real.exp (3 * x)
  hE : bumpFTEnergy * Real.exp (-x) ≤ 1 / 160
  hD : 0 < sampleD x T
  hU2 : ∀ p ∈ P, 2 * Nat.floor (x ^ 4) < p
  hDU : (sampleD x T : ℝ) ≤ (Nat.floor (x ^ 4) : ℝ) - 1
  hBadsmall :
    (Fintype.card (Fin (sampleM T (x / y)) ↪ PCols P) : ℝ) *
        (1 / 4 : ℝ) ^ sampleJ x *
        ((Nat.floor (Real.exp (3 * x)) + 1 : ℕ) : ℝ) <
      (Fintype.card (Fin (sampleM T (x / y)) ↪ PCols P) : ℝ) / 320
  hhlarge : ∀ p ∈ P, 32 ≤ sampleH1 (sampleM T (x / y)) p
  hp16 : ∀ p ∈ P, 16 * sampleM T (x / y) ≤ p
  hR0 : tableR0 ≤ R
  hm2 : (sampleM T (x / y) : ℝ) ≤ 2 * R
  hU2R : ∀ p ∈ P, 2 * Nat.floor R < p
  hmT : 8 * sampleM T (x / y) ≤ T
  hRU : Nat.floor R ≤ Nat.floor (x ^ 4)
  hg1 : 1 ≤ x / y
  hqRall : (Nat.floor (Real.exp (3 * x)) : ℝ) + R ≤ Real.exp (4 * x)

/-- Lemma 2.2: the finite Fourier sampling argument produces a large admissible
table on all given prime columns. -/
lemma exists_admissible_table_of_fourierNumeric
    (P : Finset ℕ) (A : Multiset ℕ) (x y R : ℝ) (T : ℕ)
    (hnum : FourierNumeric P x y R T)
    (hBad : P312.Bad x A)
    (hPcard : P.card = T)
    (hTle : (T : ℝ) ≤ x ^ 2)
    (hprime : ∀ p ∈ P, p.Prime)
    (hpexp : ∀ p ∈ P, Real.exp y ≤ (p : ℝ))
    (hwt : ∀ p ∈ P, 2 / R ≤ (A.count p : ℝ) / (p : ℝ))
    (hRdef : R = (T : ℝ) / (128 * (x / y))) :
    ∃ tau : TableData, tau.P = P ∧ tau.Admissible x y ∧
      tableCstar * R ≤ tableA tau := by
  let m : ℕ := sampleM T (x / y)
  let J : ℕ := sampleJ x
  let U : ℕ := Nat.floor (x ^ 4)
  have hJeq : J = sampleJ x := rfl
  have hR4 : 4 ≤ R := le_trans four_le_tableR0 hnum.hR0
  have hH := sample_H_conditions P A x y R T m J U hBad hPcard hnum.hTpos
    hnum.hm hJeq hnum.hJpos hnum.hPpos hpexp hnum.hparlow hnum.hparup hwt
    hnum.hA10 hnum.hphaseA hnum.hbfA hnum.hx0
  have hA0 : (0 : ℝ) ≤ 2 * (U : ℝ) + 1 := by linarith [hnum.hA10]
  have hlowInt := sample_F_good_integral_lower P x T m J U hA0 hnum.hAa hH.1
    hH.2.1 hH.2.2 hnum.hE hnum.hD hnum.hPpos hnum.hU2 hnum.hDU hnum.hBadsmall
  have hDsmall : ∀ q ∈ goodRows P x U,
      8 * (smallResidueSet P R q).card ≤ T := by
    intro q hq
    have hRdef' : (T : ℝ) = 128 * (x / y) * R := by
      have hgpos : 0 < x / y := by linarith [hnum.hg1]
      have hDne : (128 : ℝ) * (x / y) ≠ 0 := ne_of_gt (mul_pos (by norm_num) hgpos)
      have hmul : R * (128 * (x / y)) = T := (eq_div_iff hDne).mp hRdef
      calc (T : ℝ) = R * (128 * (x / y)) := hmul.symm
        _ = 128 * (x / y) * R := by ring
    exact smallResidueSet_card_le_of_goodRows P x y R U T q hprime hpexp
      hnum.hy hR4 hnum.hRU hRdef' hnum.hg1 hnum.hqRall hq
  have hcard := goodRows_card_ge_exp P x T m J U R hPcard hnum.hm hnum.hPpos
    hnum.hhlarge hnum.hp16 hR4 hnum.hm2 hnum.hU2R hnum.hmT hDsmall hlowInt
  let Q : Finset ℕ := goodRows P x U
  let v : ℕ → ℕ → ℤ := fun p q => ZMod.valMinAbs (q : ZMod p)
  let tau : TableData := { P := P, Q := Q, v := v }
  have hQpos : (0 : ℝ) < (Q.card : ℝ) := by
    have hpos : (0 : ℝ) < Real.exp (tableC * (m : ℝ)) / 320 := by positivity
    exact lt_of_lt_of_le hpos hcard
  have hAdm : tau.Admissible x y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hPc : 0 < P.card := by simpa [hPcard] using hnum.hTpos
      exact Finset.card_pos.mp hPc
    · exact Finset.card_pos.mp (by exact_mod_cast hQpos)
    · simpa [tau, hPcard] using hTle
    · intro p hp
      exact ⟨hprime p hp, hpexp p hp⟩
    · intro q hq
      have hqr : q ∈ Finset.range (Nat.floor (Real.exp (3 * x)) + 1) :=
        (Finset.mem_filter.mp hq).1
      have hqleNat : q ≤ Nat.floor (Real.exp (3 * x)) := by
        have := Finset.mem_range.mp hqr
        omega
      have hqleNatR : (q : ℝ) ≤ (Nat.floor (Real.exp (3 * x)) : ℝ) :=
        by exact_mod_cast hqleNat
      have hqle3 : (q : ℝ) ≤ Real.exp (3 * x) :=
        hqleNatR.trans (Nat.floor_le (Real.exp_pos _).le)
      have h34 : Real.exp (3 * x) ≤ Real.exp (4 * x) :=
        Real.exp_le_exp.mpr (by nlinarith [hnum.hx0])
      exact ⟨Nat.cast_nonneg q, hqle3.trans h34⟩
    · intro p hp q hq
      constructor
      · have h1 : ((ZMod.valMinAbs (q : ZMod p) : ℤ) : ZMod p) =
            ((q : ℤ) : ZMod p) := by
          simp
        exact (ZMod.intCast_eq_intCast_iff _ _ p).mp h1
      · exact (Finset.mem_filter.mp hq).2.2 p hp
  have hQle : Real.exp (tableC * (m : ℝ)) / 320 ≤ (Q.card : ℝ) := hcard
  have hlogineq : tableC * (m : ℝ) - Real.log 320 ≤ tableA tau := by
    have hlog := Real.log_le_log (by positivity : 0 < Real.exp (tableC * (m : ℝ)) / 320) hQle
    have hlogeq : Real.log (Real.exp (tableC * (m : ℝ)) / 320) =
        tableC * (m : ℝ) - Real.log 320 := by
      rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp]
    have hlogval : tableA tau = Real.log (Q.card : ℝ) := rfl
    rw [hlogeq] at hlog
    rw [hlogval]
    exact hlog
  have hRbig : Real.log 320 ≤ (3 / 4 : ℝ) * tableC * R := by
    have hRge : 4 * Real.log 320 / (3 * tableC) ≤ R :=
      le_trans (le_max_right _ _) hnum.hR0
    have h3cpos : 0 < 3 * tableC := by exact mul_pos (by norm_num) tableC_pos
    have htmp := (div_le_iff₀ h3cpos).mp hRge
    nlinarith
  have hmR : R ≤ (m : ℝ) := by
    dsimp [m, sampleM]
    rw [hRdef]
    exact Nat.le_ceil _
  have hmc : tableC * R ≤ tableC * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hmR (le_of_lt tableC_pos)
  have hstar : tableCstar * R ≤ tableC * (m : ℝ) - Real.log 320 := by
    dsimp [tableCstar]
    nlinarith
  exact ⟨tau, rfl, hAdm, hstar.trans hlogineq⟩

end

end P312II
