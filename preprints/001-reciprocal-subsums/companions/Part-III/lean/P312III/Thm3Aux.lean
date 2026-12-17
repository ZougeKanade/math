import P312III.APLargeSum
import P312III.APSmall
import P312III.Thm2Main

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

lemma theta0_lt_one : theta 0 < 1 :=
  theta_lt_one (le_refl (0 : ℝ)) (by norm_num [delta])

/-- There is an integer `Q ≥ 2` satisfying both inequalities of (5.1). -/
lemma exists_good_Q {b : ℝ} (hb0 : 0 < b) (hbt : b < theta 0) :
    ∃ Q : ℕ, 2 ≤ Q ∧
      b * Real.log (2 * (Q : ℝ) - 1) / Real.log (Q : ℝ) < theta 0 ∧
      b * (Real.log 2 + (1 / 100) * Real.log (2 * (Q : ℝ))) /
        Real.log (Q : ℝ) < 1 / 25 := by
  have hb1 : b < 1 := lt_trans hbt theta0_lt_one
  have hgap : 0 < theta 0 - b := sub_pos.mpr hbt
  let M : ℝ := max (max 1 (b / (theta 0 - b))) (b * (101 / 100) / (3 / 100))
  obtain ⟨N, hNgt⟩ := exists_nat_gt M
  have hN1 : (1 : ℝ) < N := by
    have hM1 : (1 : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hN_gt_gap : b / (theta 0 - b) < (N : ℝ) := by
    have hM2 : b / (theta 0 - b) ≤ M :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hN_gt_second : b * (101 / 100) / (3 / 100) < (N : ℝ) := by
    have hM3 : b * (101 / 100) / (3 / 100) ≤ M := le_max_right _ _
    linarith
  let Q : ℕ := 2 ^ N
  have hQ2 : 2 ≤ Q := by
    have hNposNat : 0 < N := by exact_mod_cast (lt_trans zero_lt_one hN1)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hNposNat)
    dsimp [Q]
    rw [hk, pow_succ]
    rw [Nat.mul_comm]
    have hk1 : 1 ≤ 2 ^ k := by
      have hpos : 0 < (2 : ℕ) ^ k := pow_pos (by norm_num) k
      omega
    calc
      2 = 2 * 1 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hk1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQcast : (Q : ℝ) = (2 : ℝ) ^ N := by
    dsimp [Q]
    push_cast
    ring
  have hlogQpos : 0 < Real.log (Q : ℝ) := by
    have hQgt1Nat : 1 < Q := lt_of_lt_of_le (by norm_num) hQ2
    have hQgt1R : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast hQgt1Nat
    exact Real.log_pos hQgt1R
  have hlogQ_eq : Real.log (Q : ℝ) = (N : ℝ) * Real.log 2 := by
    rw [hQcast, Real.log_pow]
  -- First inequality.
  have hfirst : b * Real.log (2 * (Q : ℝ) - 1) / Real.log (Q : ℝ) < theta 0 := by
    have hQge2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
    have harg_le : 2 * (Q : ℝ) - 1 ≤ 2 * (Q : ℝ) := by linarith
    have hpos_arg : 0 < 2 * (Q : ℝ) - 1 := by linarith
    have hlog_le : Real.log (2 * (Q : ℝ) - 1) ≤ Real.log (2 * (Q : ℝ)) :=
      Real.log_le_log hpos_arg harg_le
    have hlog2Q : Real.log (2 * (Q : ℝ)) = Real.log 2 + Real.log (Q : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    have hQlog_pos : 0 < Real.log (Q : ℝ) := hlogQpos
    have hlog_upper : Real.log (2 * (Q : ℝ) - 1) ≤
        Real.log (Q : ℝ) + Real.log 2 := by linarith
    have hlogQ_eq' : Real.log (Q : ℝ) = (N : ℝ) * Real.log 2 := hlogQ_eq
    have hNpos : 0 < (N : ℝ) := by linarith
    have hlog_upper_ratio : Real.log (2 * (Q : ℝ) - 1) / Real.log (Q : ℝ) ≤
        1 + 1 / (N : ℝ) := by
      rw [div_le_iff₀ hQlog_pos]
      have hlogpos : 0 < Real.log (Q : ℝ) := hQlog_pos
      calc
        Real.log (2 * (Q : ℝ) - 1)
            ≤ Real.log (Q : ℝ) + Real.log 2 := hlog_upper
        _ = Real.log (Q : ℝ) * (1 + 1 / (N : ℝ)) := by
              rw [hlogQ_eq']
              field_simp [hNpos.ne', hlog2pos.ne']
        _ = (1 + 1 / (N : ℝ)) * Real.log (Q : ℝ) := by ring
    have hbnonneg : 0 ≤ b := hb0.le
    have hmul_le : b * (Real.log (2 * (Q : ℝ) - 1) / Real.log (Q : ℝ)) ≤
        b * (1 + 1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hlog_upper_ratio hbnonneg
    have hdiv_eq : b * Real.log (2 * (Q : ℝ) - 1) / Real.log (Q : ℝ) =
        b * (Real.log (2 * (Q : ℝ) - 1) / Real.log (Q : ℝ)) := by ring
    rw [hdiv_eq]
    have hsmall : b * (1 + 1 / (N : ℝ)) < theta 0 := by
      have hbN : b / (N : ℝ) < theta 0 - b := by
        rw [div_lt_iff₀ hNpos]
        have := mul_lt_mul_of_pos_left hN_gt_gap hgap
        field_simp [hgap.ne'] at this
        linarith
      have hrew : b * (1 + 1 / (N : ℝ)) = b + b / (N : ℝ) := by
        field_simp [hNpos.ne']
      rw [hrew]
      linarith
    exact lt_of_le_of_lt hmul_le hsmall
  -- Second inequality.
  have hsecond : b * (Real.log 2 + (1 / 100) * Real.log (2 * (Q : ℝ))) /
        Real.log (Q : ℝ) < 1 / 25 := by
    have hlog2Q : Real.log (2 * (Q : ℝ)) = Real.log 2 + Real.log (Q : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    have hNpos : 0 < (N : ℝ) := by linarith
    have hQlog_ne : Real.log (Q : ℝ) ≠ 0 := hlogQpos.ne'
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2pos.ne'
    have hrew : b * (Real.log 2 + (1 / 100) * Real.log (2 * (Q : ℝ))) /
          Real.log (Q : ℝ) =
        b * (1 / 100 + (101 / 100) / (N : ℝ)) := by
      rw [hlog2Q, hlogQ_eq]
      field_simp [hNpos.ne', hlog2_ne]
      ring
    rw [hrew]
    have hb1' : b < 1 := hb1
    have hterm1 : b * (1 / 100) < 1 / 100 := by nlinarith
    have hterm2 : b * ((101 / 100) / (N : ℝ)) < 3 / 100 := by
      have hNbound : b * (101 / 100) / (N : ℝ) < 3 / 100 := by
        rw [div_lt_iff₀ hNpos]
        have := mul_lt_mul_of_pos_left hN_gt_second (by norm_num : (0 : ℝ) < 3 / 100)
        field_simp at this
        linarith
      have hEq : b * ((101 / 100) / (N : ℝ)) = b * (101 / 100) / (N : ℝ) := by
        field_simp [hNpos.ne']
      rwa [hEq]
    have hsumrew : b * (1 / 100 + (101 / 100) / (N : ℝ)) =
        b * (1 / 100) + b * ((101 / 100) / (N : ℝ)) := by ring
    rw [hsumrew]
    linarith
  exact ⟨Q, hQ2, hfirst, hsecond⟩

/-- Integer difference box with entries in `[-(Q-1),Q-1]`. -/
def diffBox (m Q : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ : Fin m =>
    Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ)

lemma mem_diffBox_iff {m Q : ℕ} {d : Fin m → ℤ} :
    d ∈ diffBox m Q ↔ ∀ i, |d i| ≤ ((Q - 1 : ℕ) : ℤ) := by
  unfold diffBox
  rw [Fintype.mem_piFinset]
  constructor
  · intro h i
    have hi := h i
    rw [Finset.mem_Icc] at hi
    exact abs_le.mpr ⟨hi.1, hi.2⟩
  · intro h i
    rw [Finset.mem_Icc]
    exact abs_le.mp (h i)

/-- Support of an integer vector on `Fin m`. -/
def supportOf {m : ℕ} (d : Fin m → ℤ) : Finset (Fin m) :=
  Finset.univ.filter fun i => d i ≠ 0

lemma card_diffBox (m Q : ℕ) (hQ : 1 ≤ Q) :
    (diffBox m Q).card = (2 * Q - 1) ^ m := by
  unfold diffBox
  rw [Fintype.card_piFinset]
  have hcard : (Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ)).card =
      2 * Q - 1 := by
    rw [Int.card_Icc]
    have h2Q : 2 * Q - 1 = 2 * (Q - 1) + 1 := by omega
    have harg : ((Q - 1 : ℕ) : ℤ) + 1 - (-((Q - 1 : ℕ) : ℤ)) =
        ((2 * Q - 1 : ℕ) : ℤ) := by
      rw [h2Q]
      push_cast
      ring
    rw [harg, Int.toNat_natCast]
  calc
    (∏ _i : Fin m,
        (Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ)).card) =
        ∏ _i : Fin m, (2 * Q - 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hcard
    _ = (2 * Q - 1) ^ m := by simp

/-- A vector with large support has a nonzero value attained on at least
`m / (200 (Q-1))` coordinates. -/
lemma exists_max_frequency {m Q : ℕ} (hQ : 2 ≤ Q) (hm : 0 < m)
    (d : Fin m → ℤ) (hd_abs : ∀ i, |d i| ≤ ((Q - 1 : ℕ) : ℤ))
    (hlarge : m ≤ 100 * (supportOf d).card) :
    ∃ j : ℤ, j ≠ 0 ∧ |j| ≤ ((Q - 1 : ℕ) : ℤ) ∧
      m ≤ 200 * (Q - 1) *
        ((Finset.univ.filter fun i => d i = j).card) := by
  classical
  let J : Finset ℤ :=
    (Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ)).erase 0
  have hQ1 : 1 ≤ Q := by omega
  have hIcccard : (Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ)).card =
      2 * Q - 1 := by
    rw [Int.card_Icc]
    have h2Q : 2 * Q - 1 = 2 * (Q - 1) + 1 := by omega
    have harg : ((Q - 1 : ℕ) : ℤ) + 1 - (-((Q - 1 : ℕ) : ℤ)) =
        ((2 * Q - 1 : ℕ) : ℤ) := by
      rw [h2Q]
      push_cast
      ring
    rw [harg, Int.toNat_natCast]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ) := by
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hJcard : J.card = 2 * (Q - 1) := by
    dsimp [J]
    rw [Finset.card_erase_of_mem h0mem, hIcccard]
    omega
  have hJne : J.Nonempty := by
    refine ⟨1, ?_⟩
    dsimp [J]
    rw [Finset.mem_erase, Finset.mem_Icc]
    constructor
    · norm_num
    · constructor <;> omega
  -- Sum of fibers over `J` equals the support size.
  have hJsum : (∑ j ∈ J, (Finset.univ.filter fun i => d i = j).card) =
      (supportOf d).card := by
    have hsum0 := Finset.card_eq_sum_card_fiberwise (f := d) (s := supportOf d)
      (t := J) (by
        intro i hi
        have hdi0 : d i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hdmem : d i ∈ Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ) := by
          rw [Finset.mem_Icc]
          exact abs_le.mp (hd_abs i)
        exact Finset.mem_erase.mpr ⟨hdi0, hdmem⟩)
    rw [hsum0]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    ext i
    constructor
    · intro hi
      have hdi : d i = j := (Finset.mem_filter.mp hi).2
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      rw [Finset.mem_filter]
      exact ⟨by
        rw [supportOf, Finset.mem_filter]
        exact ⟨Finset.mem_univ i, by rw [hdi]; exact hj0⟩,
        hdi⟩
    · intro hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, hi.2⟩
  obtain ⟨j, hjJ, hmax⟩ := Finset.exists_max_image J
    (fun j => (Finset.univ.filter fun i => d i = j).card) hJne
  have hj0 : j ≠ 0 := (Finset.mem_erase.mp hjJ).1
  have hjabs : |j| ≤ ((Q - 1 : ℕ) : ℤ) := by
    have hmem := (Finset.mem_erase.mp hjJ).2
    rw [Finset.mem_Icc] at hmem
    exact abs_le.mpr ⟨hmem.1, hmem.2⟩
  let fiberJ : ℕ := (Finset.univ.filter fun i => d i = j).card
  have hsum_le : (supportOf d).card ≤ J.card * fiberJ := by
    rw [← hJsum]
    calc
      (∑ b ∈ J, (Finset.univ.filter fun i => d i = b).card)
          ≤ ∑ _b ∈ J, fiberJ := by
            apply Finset.sum_le_sum
            intro b hb
            dsimp [fiberJ]
            exact hmax b hb
      _ = J.card * fiberJ := by simp
  have hsupp_pos : 0 < (supportOf d).card := by
    have : 0 < 100 * (supportOf d).card := by omega
    omega
  have hfiber_pos : 0 < fiberJ := by
    by_contra h
    have h0 : fiberJ = 0 := by omega
    rw [h0, Nat.mul_zero] at hsum_le
    omega
  refine ⟨j, hj0, hjabs, ?_⟩
  calc
    m ≤ 100 * (supportOf d).card := hlarge
    _ ≤ 100 * (J.card * fiberJ) := Nat.mul_le_mul_left 100 hsum_le
    _ = 200 * (Q - 1) * fiberJ := by rw [hJcard]; ring

/-- Number of difference vectors with fewer than `m/100` nonzero entries. -/
lemma card_small_support_le (m Q : ℕ) (hQ : 2 ≤ Q) :
    (((diffBox m Q).filter fun d => 100 * (supportOf d).card < m).card) ≤
      2 ^ m * (2 * Q) ^ (m / 100) := by
  classical
  let Dsmall : Finset (Fin m → ℤ) :=
    (diffBox m Q).filter fun d => 100 * (supportOf d).card < m
  let smallSupports : Finset (Finset (Fin m)) :=
    (Finset.univ.powerset).filter fun S => 100 * S.card < m
  have hmaps : ∀ d ∈ Dsmall, supportOf d ∈ smallSupports := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨?_, hd'.2⟩
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hcard_sum : Dsmall.card =
      ∑ S ∈ smallSupports, (Dsmall.filter fun d => supportOf d = S).card :=
    Finset.card_eq_sum_card_fiberwise (f := supportOf) (s := Dsmall)
      (t := smallSupports) hmaps
  have hIcccard : (Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ)).card =
      2 * Q - 1 := by
    rw [Int.card_Icc]
    have h2Q : 2 * Q - 1 = 2 * (Q - 1) + 1 := by omega
    have harg : ((Q - 1 : ℕ) : ℤ) + 1 - (-((Q - 1 : ℕ) : ℤ)) =
        ((2 * Q - 1 : ℕ) : ℤ) := by
      rw [h2Q]
      push_cast
      ring
    rw [harg, Int.toNat_natCast]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ) := by
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hvalCard : ((Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ)).erase 0).card ≤
      2 * Q := by
    rw [Finset.card_erase_of_mem h0mem, hIcccard]
    omega
  have hfiber_le : ∀ S ∈ smallSupports,
      (Dsmall.filter fun d => supportOf d = S).card ≤ (2 * Q) ^ (m / 100) := by
    intro S hS
    let F := Dsmall.filter fun d => supportOf d = S
    let V : Finset (S → ℤ) := Fintype.piFinset fun _ : S =>
      (Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ)).erase 0
    have hVcard : V.card ≤ (2 * Q) ^ S.card := by
      unfold V
      rw [Fintype.card_piFinset]
      calc
        (∏ _i : S,
            ((Finset.Icc (-((Q - 1 : ℕ) : ℤ)) ((Q - 1 : ℕ) : ℤ)).erase 0).card)
            ≤ ∏ _i : S, (2 * Q) := by
              apply Finset.prod_le_prod
              intro i hi
              exact hvalCard
        _ = (2 * Q) ^ S.card := by simp
    have hSle : S.card ≤ m / 100 := by
      have hlt : 100 * S.card < m := (Finset.mem_filter.mp hS).2
      have hle : S.card * 100 ≤ m := by omega
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 100)).mpr hle
    have hpow_le : (2 * Q) ^ S.card ≤ (2 * Q) ^ (m / 100) := by
      apply Nat.pow_le_pow_right (by omega)
      exact hSle
    let res : (Fin m → ℤ) → (S → ℤ) := fun d i => d i.1
    have hres_maps : ∀ d ∈ F, res d ∈ V := by
      intro d hd
      have hdD := (Finset.mem_filter.mp hd).1
      have hsupp : supportOf d = S := (Finset.mem_filter.mp hd).2
      have hdmem : d ∈ diffBox m Q := (Finset.mem_filter.mp hdD).1
      have hdabs := mem_diffBox_iff.mp hdmem
      unfold V
      rw [Fintype.mem_piFinset]
      intro i
      have hi_supp : (i : Fin m) ∈ supportOf d := by
        rw [hsupp]; exact i.2
      have hi_ne : d i ≠ 0 := (Finset.mem_filter.mp hi_supp).2
      rw [Finset.mem_erase]
      constructor
      · simpa using hi_ne
      · rw [Finset.mem_Icc]
        exact abs_le.mp (hdabs i)
    have hres_inj : Set.InjOn res (F : Set (Fin m → ℤ)) := by
      intro d1 hd1 d2 hd2 heq
      have hsupp1 : supportOf d1 = S := (Finset.mem_filter.mp hd1).2
      have hsupp2 : supportOf d2 = S := (Finset.mem_filter.mp hd2).2
      funext i
      by_cases hiS : i ∈ S
      · have h := congrFun heq ⟨i, hiS⟩
        simpa [res] using h
      · have h1zero : d1 i = 0 := by
          by_contra hne
          have : i ∈ supportOf d1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hsupp1] at this
          exact hiS this
        have h2zero : d2 i = 0 := by
          by_contra hne
          have : i ∈ supportOf d2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hsupp2] at this
          exact hiS this
        rw [h1zero, h2zero]
    have hcard_image : (F.image res).card = F.card := by
      rw [Finset.card_image_of_injOn hres_inj]
    have himage_le : (F.image res).card ≤ V.card := by
      apply Finset.card_le_card
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨d, hd, rfl⟩ := hv
      exact hres_maps d hd
    calc
      F.card = (F.image res).card := hcard_image.symm
      _ ≤ V.card := himage_le
      _ ≤ (2 * Q) ^ S.card := hVcard
      _ ≤ (2 * Q) ^ (m / 100) := hpow_le
  have hsum_bound : Dsmall.card ≤
      ∑ _S ∈ smallSupports, (2 * Q) ^ (m / 100) := by
    rw [hcard_sum]
    apply Finset.sum_le_sum
    intro S hS
    exact hfiber_le S hS
  have hsmallCard : smallSupports.card ≤ 2 ^ m := by
    calc
      smallSupports.card ≤ (Finset.univ.powerset : Finset (Finset (Fin m))).card :=
        Finset.card_filter_le _ _
      _ = 2 ^ m := by
        rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have hsmall_nonneg : 0 ≤ (2 * Q) ^ (m / 100) := by positivity
  calc
    Dsmall.card ≤ smallSupports.card * (2 * Q) ^ (m / 100) := by
      calc
        Dsmall.card ≤ ∑ _S ∈ smallSupports, (2 * Q) ^ (m / 100) := hsum_bound
        _ = smallSupports.card * (2 * Q) ^ (m / 100) := by simp
    _ ≤ 2 ^ m * (2 * Q) ^ (m / 100) :=
      Nat.mul_le_mul_right _ hsmallCard

/-- If a subset product of primes is at least `e^{x/3}` and the step caps are
at least `p/(2 m Q L^2)`, then the step-cap product is at least `e^{x/10}`. -/
lemma ap_prod_lower_of_large_product {ι : Type} [DecidableEq ι]
    (x : ℝ) (m Q : ℕ) (S : Finset ι) (p : ι → ℕ)
    (hm : 0 < m) (hQ : 0 < Q) (hLpos : 0 < L x) (hxpos : 0 < x)
    (hp_pos : ∀ i ∈ S, 0 < (p i : ℝ))
    (hlogp : ∀ i ∈ S, (2 - delta) * L x ≤ Real.log (p i : ℝ))
    (hU_half : ∀ i ∈ S,
      (p i : ℝ) / (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) ≤
        (apStepCap x m Q (p i) : ℝ))
    (hlog2m : Real.log (2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2) ≤ (103 / 100) * L x)
    (hprod : Real.exp (x / 3) ≤ ∏ i ∈ S, (p i : ℝ)) :
    Real.exp (x / 10) ≤ ∏ i ∈ S, (apStepCap x m Q (p i) : ℝ) := by
  classical
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let M2 : ℝ := 2 * (m : ℝ) * (Q : ℝ) * (L x) ^ 2
  have hM2pos : 0 < M2 := by dsimp [M2]; positivity
  have hprodPpos : 0 < ∏ i ∈ S, (p i : ℝ) :=
    Finset.prod_pos (fun i hi => hp_pos i hi)
  have hUpos : ∀ i ∈ S, 0 < (apStepCap x m Q (p i) : ℝ) := by
    intro i hi
    have hp := hp_pos i hi
    have hhalf := hU_half i hi
    have hpos : 0 < (p i : ℝ) / M2 := by positivity
    linarith
  have hprodUpos : 0 < ∏ i ∈ S, (apStepCap x m Q (p i) : ℝ) :=
    Finset.prod_pos (fun i hi => hUpos i hi)
  have hlogp_sum : Real.log (∏ i ∈ S, (p i : ℝ)) =
      ∑ i ∈ S, Real.log (p i : ℝ) := by
    rw [Real.log_prod]
    intro i hi
    exact (hp_pos i hi).ne'
  have hlogU_sum : Real.log (∏ i ∈ S, (apStepCap x m Q (p i) : ℝ)) =
      ∑ i ∈ S, Real.log (apStepCap x m Q (p i) : ℝ) := by
    rw [Real.log_prod]
    intro i hi
    exact (hUpos i hi).ne'
  have hterm (i : ι) (hi : i ∈ S) :
      Real.log (p i : ℝ) - Real.log M2 ≤
        Real.log (apStepCap x m Q (p i) : ℝ) := by
    have hdivpos : 0 < (p i : ℝ) / M2 := div_pos (hp_pos i hi) hM2pos
    have hlelog : Real.log ((p i : ℝ) / M2) ≤
        Real.log (apStepCap x m Q (p i) : ℝ) :=
      Real.log_le_log hdivpos (hU_half i hi)
    have hdivlog : Real.log ((p i : ℝ) / M2) =
        Real.log (p i : ℝ) - Real.log M2 :=
      Real.log_div (hp_pos i hi).ne' hM2pos.ne'
    linarith
  have hlog_lower : Real.log (∏ i ∈ S, (p i : ℝ)) -
      (S.card : ℝ) * Real.log M2 ≤
      Real.log (∏ i ∈ S, (apStepCap x m Q (p i) : ℝ)) := by
    rw [hlogU_sum, hlogp_sum]
    have hsum := Finset.sum_le_sum (fun i hi => hterm i hi)
    rw [Finset.sum_sub_distrib] at hsum
    have hconst : (∑ _i ∈ S, Real.log M2) = (S.card : ℝ) * Real.log M2 := by simp
    rw [hconst] at hsum
    exact hsum
  have hS_bound : (S.card : ℝ) * Real.log M2 ≤
      (103 / 100) / (2 - delta) * Real.log (∏ i ∈ S, (p i : ℝ)) := by
    have hlogp_sum' : (S.card : ℝ) * ((2 - delta) * L x) ≤
        Real.log (∏ i ∈ S, (p i : ℝ)) := by
      rw [hlogp_sum]
      calc
        (S.card : ℝ) * ((2 - delta) * L x)
            = ∑ _i ∈ S, ((2 - delta) * L x) := by simp
        _ ≤ ∑ i ∈ S, Real.log (p i : ℝ) :=
              Finset.sum_le_sum (fun i hi => hlogp i hi)
    have h2delta_pos : 0 < 2 - delta := by norm_num [delta]
    have hLpos' : 0 < L x := hLpos
    have hcard_mul : (S.card : ℝ) * L x ≤
        Real.log (∏ i ∈ S, (p i : ℝ)) / (2 - delta) := by
      rw [le_div_iff₀ h2delta_pos]
      have := hlogp_sum'
      nlinarith
    have hlog2m_rew : Real.log M2 ≤ (103 / 100) * L x := by
      dsimp [M2]
      exact hlog2m
    have hstep1 : (S.card : ℝ) * Real.log M2 ≤
        (S.card : ℝ) * ((103 / 100) * L x) :=
      mul_le_mul_of_nonneg_left hlog2m_rew (Nat.cast_nonneg _)
    have hstep2 : (S.card : ℝ) * ((103 / 100) * L x) =
        (103 / 100) * ((S.card : ℝ) * L x) := by ring
    have hstep3 : (103 / 100) * ((S.card : ℝ) * L x) ≤
        (103 / 100) * (Real.log (∏ i ∈ S, (p i : ℝ)) / (2 - delta)) :=
      mul_le_mul_of_nonneg_left hcard_mul (by norm_num)
    have hstep4 : (103 / 100) * (Real.log (∏ i ∈ S, (p i : ℝ)) / (2 - delta)) =
        (103 / 100) / (2 - delta) * Real.log (∏ i ∈ S, (p i : ℝ)) := by ring
    linarith
  have hlogprod_ge : x / 3 ≤ Real.log (∏ i ∈ S, (p i : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos (x / 3)) hprod
    rwa [Real.log_exp] at h
  have hcoef : (1 : ℝ) - (103 / 100) / (2 - delta) ≥ 1 / 3 := by
    have h2d : 0 < 2 - delta := by norm_num [delta]
    have hcalc : (103 / 100) / (2 - delta) ≤ 2 / 3 := by
      rw [div_le_iff₀ h2d]
      norm_num [delta]
    linarith
  have hlogU_ge : x / 10 ≤ Real.log (∏ i ∈ S, (apStepCap x m Q (p i) : ℝ)) := by
    have h1 : (1 - (103 / 100) / (2 - delta)) *
        Real.log (∏ i ∈ S, (p i : ℝ)) ≤
        Real.log (∏ i ∈ S, (apStepCap x m Q (p i) : ℝ)) := by
      have := hlog_lower
      have := hS_bound
      nlinarith
    have h2 : (1 - (103 / 100) / (2 - delta)) *
        Real.log (∏ i ∈ S, (p i : ℝ)) ≥ (1 / 3) * (x / 3) := by
      have hnn : 0 ≤ Real.log (∏ i ∈ S, (p i : ℝ)) := by
        apply Real.log_nonneg
        have := Real.one_le_exp (show 0 ≤ x / 3 by positivity)
        linarith
      exact mul_le_mul hcoef hlogprod_ge (by positivity : (0 : ℝ) ≤ x / 3)
        (by linarith [hcoef])
    have h3 : (1 / 3 : ℝ) * (x / 3) ≥ x / 10 := by nlinarith [hxpos]
    linarith
  have := Real.exp_le_exp.mpr hlogU_ge
  rwa [Real.exp_log hprodUpos] at this

end

end P312III
