import P312III.Thm4Prob
import P312III.Thm4Class2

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

lemma goodUnions_card_le {x : ℝ} {F : Finset ℕ} {p0 l : ℕ}
    (hs : AnalyticSmall x)
    (hFp : ∀ p ∈ F, p.Prime) (hFne : F.Nonempty)
    (hp0mem : p0 ∈ F) (hFmin : ∀ p ∈ F, p0 ≤ p)
    (hFlt : ∀ p ∈ F, p < 2 * p0)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ))
    (hMhi : Real.log (F.card : ℝ) ≤ (1 + (1 - delta)) * L x)
    (hγhi : gammaOf x p0 ≤ 2.34)
    (hl1 : 1 ≤ l)
    (hl_n : (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ))
    (hMl : (l : ℝ) + 1 ≤ (F.card : ℝ) / 2) :
    ((goodUnions x F (Bbox x p0) l).card : ℝ) ≤
      (Nat.choose F.card l : ℝ) * Real.exp (- marginEta * x) := by
  have hprob := goodUnions_prob_bound (x := x) (F := F) (p0 := p0) (l := l)
    hs hFp hFne hp0mem hFmin hFlt hp0dom hMlo hMhi hγhi hl1 hl_n hMl
  have hl_le_N : l ≤ F.card := by
    have h1 : (l : ℝ) ≤ (F.card : ℝ) := by linarith
    exact_mod_cast h1
  have hchoose_pos : (0 : ℝ) < (Nat.choose F.card l : ℝ) := by
    apply Nat.cast_pos.mpr
    exact Nat.choose_pos hl_le_N
  calc ((goodUnions x F (Bbox x p0) l).card : ℝ)
      = (((goodUnions x F (Bbox x p0) l).card : ℝ) /
          (Nat.choose F.card l : ℝ)) * (Nat.choose F.card l : ℝ) := by
        field_simp [ne_of_gt hchoose_pos]
    _ ≤ Real.exp (- marginEta * x) * (Nat.choose F.card l : ℝ) :=
        mul_le_mul_of_nonneg_right hprob (le_of_lt hchoose_pos)
    _ = (Nat.choose F.card l : ℝ) * Real.exp (- marginEta * x) := by ring

/-- An `m`-subset is bad if it contains the union of supports of an independent
pair of short differences of some size `l ≤ m`. -/
def badContain (x : ℝ) (F : Finset ℕ) (B m : ℕ) (S : Finset ℕ) : Prop :=
  ∃ l, 1 ≤ l ∧ l ≤ m ∧ ∃ U ∈ goodUnions x F B l, U ⊆ S

noncomputable def badContainFinset (x : ℝ) (F : Finset ℕ) (p0 m : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (F.powersetCard m).filter (fun S => badContain x F (Bbox x p0) m S)

lemma card_badContain_le {x : ℝ} {F : Finset ℕ} {p0 m : ℕ}
    (hs : AnalyticSmall x)
    (hFp : ∀ p ∈ F, p.Prime) (hFne : F.Nonempty)
    (hp0mem : p0 ∈ F) (hFmin : ∀ p ∈ F, p0 ≤ p)
    (hFlt : ∀ p ∈ F, p < 2 * p0)
    (hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ))
    (hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ))
    (hMhi : Real.log (F.card : ℝ) ≤ (1 + (1 - delta)) * L x)
    (hγhi : gammaOf x p0 ≤ 2.34)
    (hm1 : 1 ≤ m)
    (hm_n : (m : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ)) :
    ((badContainFinset x F p0 m).card : ℝ) ≤
      (Nat.choose F.card m : ℝ) * Real.exp (- (marginEta / 2) * x) := by
  classical
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hbs_nn : (0 : ℝ) ≤ beta + sigma61 := by unfold beta sigma61; norm_num
  have hbs_le1 : beta + sigma61 ≤ 1 := by unfold beta sigma61; norm_num
  have hmMl := half_card_of_l (F := F) (p0 := p0) (l := m) hs hp0dom hγhi hMlo hm_n
  have hm_le_N : m ≤ F.card := by
    have h1 : (m : ℝ) ≤ (F.card : ℝ) := by linarith
    exact_mod_cast h1
  have hchooseM_pos : (0 : ℝ) < (Nat.choose F.card m : ℝ) := by
    apply Nat.cast_pos.mpr
    exact Nat.choose_pos hm_le_N
  -- decomposition
  let B : ℕ := Bbox x p0
  let Bset : Finset (Finset ℕ) := F.powersetCard m
  let Bad : Finset (Finset ℕ) := Bset.filter (fun S => badContain x F B m S)
  let BadL : ℕ → Finset (Finset ℕ) := fun l =>
    Bset.filter (fun S => ∃ U ∈ goodUnions x F B l, U ⊆ S)
  have hBad_sub : Bad ⊆ (Finset.Icc 1 m).biUnion BadL := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rcases hS.2 with ⟨l, hl1, hlm, U, hU, hUS⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨l, ?_, ?_⟩
    · rw [Finset.mem_Icc]; exact ⟨hl1, hlm⟩
    · rw [Finset.mem_filter]
      exact ⟨hS.1, U, hU, hUS⟩
  have hcard_bad_le_sum : Bad.card ≤ ∑ l ∈ Finset.Icc 1 m, (BadL l).card := by
    calc Bad.card ≤ ((Finset.Icc 1 m).biUnion BadL).card := Finset.card_le_card hBad_sub
      _ ≤ ∑ l ∈ Finset.Icc 1 m, (BadL l).card := Finset.card_biUnion_le
  -- individual bounds
  have hBadL_card : ∀ l ∈ Finset.Icc 1 m,
      (BadL l).card ≤ (goodUnions x F B l).card * Nat.choose (F.card - l) (m - l) := by
    intro l hlI
    have hl := Finset.mem_Icc.mp hlI
    have hBadL_eq : BadL l = (goodUnions x F B l).biUnion
        (fun U => Bset.filter (fun S => U ⊆ S)) := by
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
    have hbi := Finset.card_biUnion_le (s := goodUnions x F B l)
      (t := fun U => Bset.filter (fun S => U ⊆ S))
    have hterm : ∀ U ∈ goodUnions x F B l,
        (Bset.filter (fun S => U ⊆ S)).card = Nat.choose (F.card - l) (m - l) := by
      intro U hU
      have hUf := Finset.mem_filter.mp hU
      have hUpow := hUf.1
      obtain ⟨hUF, hUcard⟩ := Finset.mem_powersetCard.mp hUpow
      have hl_le_m : l ≤ m := hl.2
      have h := Finset.card_filter_powersetCard_subset (s := U) (t := F) (n := m) hUF
        (by omega : U.card ≤ m)
      dsimp [Bset]
      rw [hUcard] at h
      exact h
    have hconst : (∑ U ∈ goodUnions x F B l,
        (Bset.filter (fun S => U ⊆ S)).card) =
        (goodUnions x F B l).card * Nat.choose (F.card - l) (m - l) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    linarith [hbi, hconst]
  -- sum termwise
  have hl_n_of_le : ∀ l, l ≤ m → (l : ℝ) ≤ (beta + sigma61) * (nSample x p0 : ℝ) := by
    intro l hlm
    have h1 : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlm
    exact le_trans h1 hm_n
  have hterm_bound : ∀ l ∈ Finset.Icc 1 m,
      ((BadL l).card : ℝ) ≤
        (Nat.choose F.card m : ℝ) * (Nat.choose m l : ℝ) * Real.exp (- marginEta * x) := by
    intro l hlI
    have hl := Finset.mem_Icc.mp hlI
    have hl1 : 1 ≤ l := hl.1
    have hlm : l ≤ m := hl.2
    have hl_n_l := hl_n_of_le l hlm
    have hlMl := half_card_of_l (F := F) (p0 := p0) (l := l) hs hp0dom hγhi hMlo hl_n_l
    have hG := goodUnions_card_le (x := x) (F := F) (p0 := p0) (l := l)
      hs hFp hFne hp0mem hFmin hFlt hp0dom hMlo hMhi hγhi hl1 hl_n_l hlMl
    have hBL := hBadL_card l hlI
    have hBLR : ((BadL l).card : ℝ) ≤
        ((goodUnions x F B l).card : ℝ) * (Nat.choose (F.card - l) (m - l) : ℝ) := by
      exact_mod_cast hBL
    have hmul : ((goodUnions x F B l).card : ℝ) * (Nat.choose (F.card - l) (m - l) : ℝ) ≤
        ((Nat.choose F.card l : ℝ) * Real.exp (- marginEta * x)) *
          (Nat.choose (F.card - l) (m - l) : ℝ) :=
      mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg _)
    have hid : (Nat.choose F.card l : ℝ) * (Nat.choose (F.card - l) (m - l) : ℝ) =
        (Nat.choose F.card m : ℝ) * (Nat.choose m l : ℝ) := by
      have h := Nat.choose_mul (n := F.card) (k := m) (s := l) hlm
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) h
      push_cast at hcast
      exact hcast.symm
    calc ((BadL l).card : ℝ)
        ≤ ((goodUnions x F B l).card : ℝ) * (Nat.choose (F.card - l) (m - l) : ℝ) := hBLR
      _ ≤ ((Nat.choose F.card l : ℝ) * Real.exp (- marginEta * x)) *
            (Nat.choose (F.card - l) (m - l) : ℝ) := hmul
      _ = (Nat.choose F.card m : ℝ) * (Nat.choose m l : ℝ) * Real.exp (- marginEta * x) := by
          rw [← hid]; ring
  have hstep1 : (Bad.card : ℝ) ≤
      ∑ l ∈ Finset.Icc 1 m, ((BadL l).card : ℝ) := by
    exact_mod_cast hcard_bad_le_sum
  have hstep2 : (∑ l ∈ Finset.Icc 1 m, ((BadL l).card : ℝ)) ≤
      ∑ l ∈ Finset.Icc 1 m,
        ((Nat.choose F.card m : ℝ) * (Nat.choose m l : ℝ) * Real.exp (- marginEta * x)) :=
    Finset.sum_le_sum hterm_bound
  have hsum_choose : (∑ l ∈ Finset.Icc 1 m, (Nat.choose m l : ℝ)) ≤ (2 : ℝ) ^ m := by
    have hsub : (∑ l ∈ Finset.Icc 1 m, (Nat.choose m l : ℝ)) ≤
        ∑ l ∈ Finset.range (m + 1), (Nat.choose m l : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        rw [Finset.mem_Icc] at hl
        rw [Finset.mem_range]
        omega
      · intro l hl hnot
        exact Nat.cast_nonneg _
    have htotal : (∑ l ∈ Finset.range (m + 1), (Nat.choose m l : ℝ)) = (2 : ℝ) ^ m := by
      have hnat := Nat.sum_range_choose m
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
      simpa [Nat.cast_sum, Nat.cast_pow] using hcast
    linarith
  have hstep3 : (∑ l ∈ Finset.Icc 1 m,
        ((Nat.choose F.card m : ℝ) * (Nat.choose m l : ℝ) * Real.exp (- marginEta * x))) ≤
      (Nat.choose F.card m : ℝ) * Real.exp (- marginEta * x) * (2 : ℝ) ^ m := by
    have hfac : (∑ l ∈ Finset.Icc 1 m,
          ((Nat.choose F.card m : ℝ) * (Nat.choose m l : ℝ) * Real.exp (- marginEta * x))) =
        ((Nat.choose F.card m : ℝ) * Real.exp (- marginEta * x)) *
          (∑ l ∈ Finset.Icc 1 m, (Nat.choose m l : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      ring
    rw [hfac]
    have hnn : 0 ≤ (Nat.choose F.card m : ℝ) * Real.exp (- marginEta * x) := by positivity
    exact mul_le_mul_of_nonneg_left hsum_choose hnn
  have hm_le_2xL : (m : ℝ) ≤ 2 * x / L x := by
    have hns := nSample_le_two hs hp0dom hγhi
    have h1 : (m : ℝ) ≤ (beta + sigma61) * (2 * x / L x) :=
      le_trans hm_n (mul_le_mul_of_nonneg_left hns hbs_nn)
    have h2 : (beta + sigma61) * (2 * x / L x) ≤ 1 * (2 * x / L x) :=
      mul_le_mul_of_nonneg_right hbs_le1 (by positivity)
    linarith
  have hm_le_exp : (m : ℝ) ≤ (marginEta / 2) * x := by
    have hL : (2 : ℝ) / L x ≤ marginEta / 2 := by
      unfold marginEta
      rw [div_le_iff₀ hLpos]
      nlinarith [hLbig]
    have h2x : 2 * x / L x = (2 / L x) * x := by field_simp [ne_of_gt hLpos]
    have h := mul_le_mul_of_nonneg_right hL (le_of_lt hx0)
    linarith
  have h2m_le : (2 : ℝ) ^ m ≤ Real.exp ((marginEta / 2) * x) := by
    have hmlog : (m : ℝ) * Real.log 2 ≤ (marginEta / 2) * x := by
      have h1 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2le (Nat.cast_nonneg _)
      linarith
    have heq : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [heq]
    exact Real.exp_le_exp.mpr hmlog
  have hfinal : (Bad.card : ℝ) ≤
      (Nat.choose F.card m : ℝ) * Real.exp (- (marginEta / 2) * x) := by
    have h1 : (Bad.card : ℝ) ≤
        (Nat.choose F.card m : ℝ) * Real.exp (- marginEta * x) * (2 : ℝ) ^ m := by
      linarith [hstep1, hstep2, hstep3]
    have h2 : (Nat.choose F.card m : ℝ) * Real.exp (- marginEta * x) * (2 : ℝ) ^ m ≤
        (Nat.choose F.card m : ℝ) * Real.exp (- marginEta * x) * Real.exp ((marginEta / 2) * x) := by
      apply mul_le_mul_of_nonneg_left h2m_le
      positivity
    have h3 : (Nat.choose F.card m : ℝ) * Real.exp (- marginEta * x) *
          Real.exp ((marginEta / 2) * x) =
        (Nat.choose F.card m : ℝ) * Real.exp (- (marginEta / 2) * x) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    linarith [h1, h2, h3]
  simpa [badContainFinset, Bad, Bset, B] using hfinal

end

end P312III
