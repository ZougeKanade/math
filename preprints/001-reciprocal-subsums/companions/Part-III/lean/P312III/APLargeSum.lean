import P312III.APLarge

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

lemma card_Icc_symm_int (K : ℕ) :
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) = 2 * (K : ℝ) + 1 := by
  rw [Int.card_Icc]
  have harg : (K : ℤ) + 1 - (-(K : ℤ)) = ((2 * K + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [harg]
  rw [Int.toNat_natCast]
  push_cast
  ring

lemma card_good_freq_le (K : ℕ) (j : ℤ) (hj0 : j ≠ 0)
    (elig : Finset ℤ) :
    (((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter
        fun n => (|j * n| : ℤ) ∈ elig).card : ℝ) ≤ 2 * (elig.card : ℝ) := by
  classical
  let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let good : Finset ℤ := I.filter fun n => (|j * n| : ℤ) ∈ elig
  let pre1 : Finset ℤ := I.filter fun n => j * n ∈ elig
  let pre2 : Finset ℤ := I.filter fun n => -(j * n) ∈ elig
  have hsub : good ⊆ pre1 ∪ pre2 := by
    intro n hn
    have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
    have hmem : (|j * n| : ℤ) ∈ elig := (Finset.mem_filter.mp hn).2
    rw [Finset.mem_union]
    by_cases hz : 0 ≤ j * n
    · left
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      rwa [abs_of_nonneg hz] at hmem
    · push Not at hz
      right
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      have h : |j * n| = -(j * n) := abs_of_neg hz
      rwa [h] at hmem
  have hpre1 : pre1.card ≤ elig.card := by
    have hinj : Set.InjOn (fun n : ℤ => j * n) (pre1 : Set ℤ) := by
      intro a ha b hb hab
      exact mul_left_cancel₀ hj0 hab
    have hsub1 : pre1.image (fun n : ℤ => j * n) ⊆ elig := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨n, hn, rfl⟩ := hq
      exact (Finset.mem_filter.mp hn).2
    calc
      pre1.card = (pre1.image (fun n : ℤ => j * n)).card := by
        rw [Finset.card_image_of_injOn hinj]
      _ ≤ elig.card := Finset.card_le_card hsub1
  have hpre2 : pre2.card ≤ elig.card := by
    have hinj : Set.InjOn (fun n : ℤ => -(j * n)) (pre2 : Set ℤ) := by
      intro a ha b hb hab
      have h : j * a = j * b := by
        have := congrArg Neg.neg hab
        simpa using this
      exact mul_left_cancel₀ hj0 h
    have hsub2 : pre2.image (fun n : ℤ => -(j * n)) ⊆ elig := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨n, hn, rfl⟩ := hq
      exact (Finset.mem_filter.mp hn).2
    calc
      pre2.card = (pre2.image (fun n : ℤ => -(j * n))).card := by
        rw [Finset.card_image_of_injOn hinj]
      _ ≤ elig.card := Finset.card_le_card hsub2
  have hcard : good.card ≤ 2 * elig.card := by
    calc
      good.card ≤ (pre1 ∪ pre2).card := Finset.card_le_card hsub
      _ ≤ pre1.card + pre2.card := Finset.card_union_le pre1 pre2
      _ ≤ elig.card + elig.card := add_le_add hpre1 hpre2
      _ = 2 * elig.card := by ring
  exact_mod_cast hcard

/-- Average collision probability for a fixed large-support difference vector. -/
lemma avg_ap_w_prob_le
    (x : ℝ) (m Q K : ℕ) {E : Finset ℕ}
    (d : Fin m → ℤ) (j : ℤ) (P : Finset (Fin m))
    {ρ Celig h : ℝ}
    (hE : Config x E) (hQ : 2 ≤ Q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hm : 0 < m) (h2m : 2 * m ≤ E.card)
    (hLpos : 0 < L x)
    (hj0 : j ≠ 0) (hjQ : |j| ≤ ((Q - 1 : ℕ) : ℤ))
    (hP : ∀ i, i ∈ P ↔ d i = j)
    (hKpos : 0 < K) (hKexp : (K : ℝ) ≤ Real.exp x)
    (hh : 0 ≤ h) (hKh : (K : ℝ) * h ≤ 1 / 32)
    (hUbig : ∀ p ∈ E, 2 ≤ (p : ℝ) / ((m : ℝ) * (Q : ℝ) * (L x) ^ 2))
    (hstep_pos : ∀ p ∈ E, 0 < apStepCap x m Q p)
    (helig : ((eligibleFin E ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
        (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ).card : ℝ) ≤ Celig) :
    (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m,
          ((((wBox x m Q f).filter (fun u => |apDiffSum f d u| ≤ h)).card : ℝ) /
            ((wBox x m Q f).card : ℝ)))
      ≤ (4 / (K : ℝ)) *
          (2 * Celig + (2 * (K : ℝ) + 1) * ((2 * ρ) ^ P.card * 2 ^ m)) := by
  classical
  have hprime : ∀ p ∈ E, p.Prime := Config.primes hE
  have hEpos : 0 < E.card := by
    have : 0 < 2 * m := by omega
    omega
  have hcardpos : 0 < (injSamples E m).card :=
    injSamples_card_pos_of_two_mul_le E m hEpos h2m
  have hcardRpos : (0 : ℝ) < (injSamples E m).card := by exact_mod_cast hcardpos
  let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  -- Fejér bound for each injective sample.
  have hfej_each (f : Fin m → ℕ) (hf : f ∈ injSamples E m) :
      ((((wBox x m Q f).filter (fun u => |apDiffSum f d u| ≤ h)).card : ℝ) /
          ((wBox x m Q f).card : ℝ))
        ≤ (4 / (K : ℝ)) *
            ∑ n ∈ I, ∏ i : Fin m,
              ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖ := by
    have hf_mem := mem_injSamples_iff.mp hf
    have hp_f : ∀ i, 0 < f i := fun i => (hprime (f i) (hf_mem.1 i)).pos
    have hU_f : ∀ i, 0 < apStepCap x m Q (f i) := fun i => hstep_pos (f i) (hf_mem.1 i)
    exact ap_w_prob_le x m Q f d hp_f hU_f h hh hKpos hKh
  -- Move the average inside the frequency sum.
  have hswap :
      (1 / ((injSamples E m).card : ℝ)) *
          (∑ f ∈ injSamples E m, ∑ n ∈ I,
            ∏ i : Fin m,
              ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖)
        = ∑ n ∈ I, (1 / ((injSamples E m).card : ℝ)) *
            (∑ f ∈ injSamples E m,
              ∏ i : Fin m,
                ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖) := by
    calc
      (1 / ((injSamples E m).card : ℝ)) *
          (∑ f ∈ injSamples E m, ∑ n ∈ I,
            ∏ i : Fin m,
              ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖)
          = ∑ f ∈ injSamples E m,
              (1 / ((injSamples E m).card : ℝ)) *
                (∑ n ∈ I, ∏ i : Fin m,
                  ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖) := by
            rw [Finset.mul_sum]
      _ = ∑ f ∈ injSamples E m, ∑ n ∈ I,
              (1 / ((injSamples E m).card : ℝ)) *
                ∏ i : Fin m,
                  ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖ := by
            apply Finset.sum_congr rfl
            intro f hf
            rw [Finset.mul_sum]
      _ = ∑ n ∈ I, ∑ f ∈ injSamples E m,
              (1 / ((injSamples E m).card : ℝ)) *
                ∏ i : Fin m,
                  ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖ :=
            Finset.sum_comm
      _ = ∑ n ∈ I, (1 / ((injSamples E m).card : ℝ)) *
              (∑ f ∈ injSamples E m,
                ∏ i : Fin m,
                  ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [Finset.mul_sum]
  have hstep1 :
      (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m,
          ((((wBox x m Q f).filter (fun u => |apDiffSum f d u| ≤ h)).card : ℝ) /
            ((wBox x m Q f).card : ℝ)))
        ≤ (4 / (K : ℝ)) *
          ∑ n ∈ I, (1 / ((injSamples E m).card : ℝ)) *
            (∑ f ∈ injSamples E m,
              ∏ i : Fin m, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖) := by
    have hsum_le : (∑ f ∈ injSamples E m,
          ((((wBox x m Q f).filter (fun u => |apDiffSum f d u| ≤ h)).card : ℝ) /
            ((wBox x m Q f).card : ℝ)))
        ≤ (4 / (K : ℝ)) *
          ∑ f ∈ injSamples E m, ∑ n ∈ I, ∏ i : Fin m,
            ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖ := by
      calc
        (∑ f ∈ injSamples E m,
            ((((wBox x m Q f).filter (fun u => |apDiffSum f d u| ≤ h)).card : ℝ) /
              ((wBox x m Q f).card : ℝ)))
            ≤ ∑ f ∈ injSamples E m,
                (4 / (K : ℝ)) * ∑ n ∈ I, ∏ i : Fin m,
                  ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖ :=
              Finset.sum_le_sum (fun f hf => hfej_each f hf)
        _ = (4 / (K : ℝ)) * ∑ f ∈ injSamples E m, ∑ n ∈ I, ∏ i : Fin m,
              ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖ := by
              rw [Finset.mul_sum]
    calc
      (1 / ((injSamples E m).card : ℝ)) *
          (∑ f ∈ injSamples E m,
            ((((wBox x m Q f).filter (fun u => |apDiffSum f d u| ≤ h)).card : ℝ) /
              ((wBox x m Q f).card : ℝ)))
          ≤ (1 / ((injSamples E m).card : ℝ)) *
              ((4 / (K : ℝ)) * ∑ f ∈ injSamples E m, ∑ n ∈ I, ∏ i : Fin m,
                ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖) :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one hcardRpos.le)
      _ = (4 / (K : ℝ)) * ((1 / ((injSamples E m).card : ℝ)) *
              (∑ f ∈ injSamples E m, ∑ n ∈ I, ∏ i : Fin m,
                ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖)) := by
            ring
      _ = (4 / (K : ℝ)) * ∑ n ∈ I, (1 / ((injSamples E m).card : ℝ)) *
            (∑ f ∈ injSamples E m,
              ∏ i : Fin m,
                ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖) := by
            rw [hswap]
  -- Pointwise frequency estimate and counting bad frequencies.
  let elig := eligibleFin E ((m : ℝ) * (Q : ℝ) * (L x) ^ 2 / ρ)
    (((Q - 1 : ℕ) : ℝ) * Real.exp x) ρ
  let c : ℝ := (2 * ρ) ^ P.card * 2 ^ m
  let good : Finset ℤ := I.filter fun n => (|j * n| : ℤ) ∈ elig
  have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
  have hfreq (n : ℤ) (hn : n ∈ I) :
      (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m,
          ∏ i : Fin m, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖)
        ≤ if (|j * n| : ℤ) ∈ elig then 1 else c := by
    have hnI := Finset.mem_Icc.mp hn
    have h_abs_int : |n| ≤ (K : ℤ) := abs_le.mpr ⟨hnI.1, hnI.2⟩
    have h_abs_real : |(n : ℝ)| ≤ (K : ℝ) := by
      have hcast : (|n| : ℝ) ≤ (K : ℝ) := by exact_mod_cast h_abs_int
      simpa [Int.cast_abs] using hcast
    have hKexp_n : |(n : ℝ)| ≤ Real.exp x := h_abs_real.trans hKexp
    have hb := avg_ap_prod_freq_le x m Q d j P n hE hQ hρ0 hρ1 hm h2m hLpos
      hj0 hjQ hP hKexp_n hUbig hstep_pos
    simpa [elig, c] using hb
  have hsum_freq :
      (∑ n ∈ I, (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m,
          ∏ i : Fin m, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖))
        ≤ (2 * (K : ℝ) + 1) * c + 2 * Celig := by
    have hterm_sum : (∑ n ∈ I, (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m,
          ∏ i : Fin m, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖))
        ≤ ∑ n ∈ I, (if (|j * n| : ℤ) ∈ elig then 1 else c) :=
      Finset.sum_le_sum (fun n hn => hfreq n hn)
    have hpoint (n : ℤ) (hn : n ∈ I) :
        (if (|j * n| : ℤ) ∈ elig then (1 : ℝ) else c) ≤
          (if n ∈ good then (1 : ℝ) else 0) + c := by
      by_cases hg : (|j * n| : ℤ) ∈ elig
      · have hng : n ∈ good := by
          dsimp [good]
          exact Finset.mem_filter.mpr ⟨hn, hg⟩
        have hif1 : (if (|j * n| : ℤ) ∈ elig then (1 : ℝ) else c) = 1 := by
          rw [ite_eq_left hg]
        have hif2 : (if n ∈ good then (1 : ℝ) else 0) = 1 := by
          rw [ite_eq_left hng]
        rw [hif1, hif2]
        linarith [hc_nonneg]
      · have hng : n ∉ good := by
          intro h; exact hg (Finset.mem_filter.mp h).2
        have hif1 : (if (|j * n| : ℤ) ∈ elig then (1 : ℝ) else c) = c := by
          rw [ite_eq_right hg]
        have hif2 : (if n ∈ good then (1 : ℝ) else 0) = 0 := by
          rw [ite_eq_right hng]
        rw [hif1, hif2]
        linarith
    have hsum2 : (∑ n ∈ I, (if (|j * n| : ℤ) ∈ elig then 1 else c))
        ≤ (good.card : ℝ) + (I.card : ℝ) * c := by
      calc
        (∑ n ∈ I, (if (|j * n| : ℤ) ∈ elig then (1 : ℝ) else c))
            ≤ ∑ n ∈ I, ((if n ∈ good then (1 : ℝ) else 0) + c) :=
              Finset.sum_le_sum (fun n hn => hpoint n hn)
        _ = (∑ n ∈ I, (if n ∈ good then (1 : ℝ) else 0)) + ∑ _n ∈ I, c := by
              rw [Finset.sum_add_distrib]
        _ = (good.card : ℝ) + (I.card : ℝ) * c := by
              have hgood_sub : good ⊆ I := Finset.filter_subset _ _
              have hsum_good : (∑ n ∈ I, (if n ∈ good then (1 : ℝ) else 0)) =
                  (good.card : ℝ) := by
                rw [Finset.sum_boole]
                simp [hgood_sub]
              rw [hsum_good, Finset.sum_const, nsmul_eq_mul]
    have hcardI : (I.card : ℝ) = 2 * (K : ℝ) + 1 := by
      dsimp [I]; exact card_Icc_symm_int K
    have hgoodle : (good.card : ℝ) ≤ 2 * (elig.card : ℝ) := by
      have h := card_good_freq_le K j hj0 elig
      simpa [good, I] using h
    have heligle : (elig.card : ℝ) ≤ Celig := helig
    calc
      (∑ n ∈ I, (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m,
          ∏ i : Fin m, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖))
          ≤ ∑ n ∈ I, (if (|j * n| : ℤ) ∈ elig then 1 else c) := hterm_sum
      _ ≤ (good.card : ℝ) + (I.card : ℝ) * c := hsum2
      _ = (2 * (K : ℝ) + 1) * c + (good.card : ℝ) := by rw [hcardI]; ring
      _ ≤ (2 * (K : ℝ) + 1) * c + 2 * (elig.card : ℝ) := by linarith [hgoodle]
      _ ≤ (2 * (K : ℝ) + 1) * c + 2 * Celig := by linarith [heligle]
  -- Combine with the outer Fejér factor.
  calc
    (1 / ((injSamples E m).card : ℝ)) *
        (∑ f ∈ injSamples E m,
          ((((wBox x m Q f).filter (fun u => |apDiffSum f d u| ≤ h)).card : ℝ) /
            ((wBox x m Q f).card : ℝ)))
        ≤ (4 / (K : ℝ)) *
          ∑ n ∈ I, (1 / ((injSamples E m).card : ℝ)) *
            (∑ f ∈ injSamples E m,
              ∏ i : Fin m, ‖factorSum (f i) (apStepCap x m Q (f i)) (d i * n)‖) := hstep1
    _ ≤ (4 / (K : ℝ)) * ((2 * (K : ℝ) + 1) * c + 2 * Celig) :=
          mul_le_mul_of_nonneg_left hsum_freq (by positivity)
    _ = (4 / (K : ℝ)) *
          (2 * Celig + (2 * (K : ℝ) + 1) * ((2 * ρ) ^ P.card * 2 ^ m)) := by
          dsimp [c]
          ring

end

end P312III
