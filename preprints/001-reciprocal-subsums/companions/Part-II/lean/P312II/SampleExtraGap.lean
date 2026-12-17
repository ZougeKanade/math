module

public import P312II.SampleResidue
public import P312II.SampleModel
public import P312II.SubsetAverage

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

def extraGap : ℝ := 1 / 134217728
lemma extraGap_pos : 0 < extraGap := by norm_num [extraGap]
lemma extraGap_le_one : extraGap ≤ 1 := by norm_num [extraGap]

lemma sampleExtra_two_pi_eq (m : ℕ) (t : ℝ) (p : ℕ) :
    sampleExtra m (2 * Real.pi * t) p =
      Complex.normSq (osc (sampleH1 m p) (t / (p : ℝ))) := by
  rw [sampleExtra]
  by_cases hp : p = 0
  · simp [hp]
  · have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    have harg : 2 * Real.pi * t / (2 * Real.pi * (p : ℝ)) = t / (p : ℝ) := by
      field_simp
    rw [harg]

lemma p_le_sampleH1_add_one_mul (m p : ℕ) (hm : 0 < m) :
    p ≤ (sampleH1 m p + 1) * (8 * m) := by
  have hmpos : 0 < 8 * m := by omega
  have hmul := Nat.div_add_mod p (8 * m)
  have hmod := Nat.mod_lt p hmpos
  have hprod : (p / (8 * m) + 1) * (8 * m) =
      p / (8 * m) * (8 * m) + 8 * m := by ring
  have hnat : p ≤ (p / (8 * m) + 1) * (8 * m) := by
    calc p = 8 * m * (p / (8 * m)) + p % (8 * m) := hmul.symm
      _ = p / (8 * m) * (8 * m) + p % (8 * m) := by rw [mul_comm]
      _ ≤ p / (8 * m) * (8 * m) + 8 * m := by
          exact Nat.add_le_add_left (Nat.le_of_lt hmod) _
      _ = (p / (8 * m) + 1) * (8 * m) := hprod.symm
  simpa [sampleH1] using hnat

lemma sampleExtra_le_quarter_of_dist_ge {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    {t : ℝ} (hδ : (8 : ℝ) * (m : ℝ) ≤
      |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)|) :
    sampleExtra m (2 * Real.pi * t) p ≤ 1 / 4 := by
  rw [sampleExtra_two_pi_eq]
  have hδpos : 0 < |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)| := by
    have : (0 : ℝ) < 8 * (m : ℝ) := by positivity
    linarith
  have hg := norm_osc_le_div_dist (sampleH1 m p) hp t hδpos
  have hle : ‖osc (sampleH1 m p) (t / (p : ℝ))‖ ≤ 1 / 2 := by
    have hpdN := p_le_sampleH1_add_one_mul m p hm
    have hpd : (p : ℝ) ≤ ((sampleH1 m p : ℝ) + 1) * (8 * (m : ℝ)) := by
      exact_mod_cast hpdN
    have hhpos : (0 : ℝ) ≤ (sampleH1 m p : ℝ) + 1 := by positivity
    have hden : 0 < 2 * ((sampleH1 m p : ℝ) + 1) *
        |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)| := by
      exact mul_pos (mul_pos (by norm_num) (by linarith)) hδpos
    have hb := mul_le_mul_of_nonneg_left hδ hhpos
    have hden_ge : (p : ℝ) ≤ 2 * ((sampleH1 m p : ℝ) + 1) *
        |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)| := by
      nlinarith [hpd, hb]
    have hhalf : (p : ℝ) / (2 * ((sampleH1 m p : ℝ) + 1) *
        |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)|) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]
      nlinarith
    exact hg.trans hhalf
  rw [Complex.normSq_eq_norm_sq]
  calc ‖osc (sampleH1 m p) (t / (p : ℝ))‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 1 / 4 := by norm_num

lemma card_good_diff_pairs_ge (h : ℕ) (hh : 32 ≤ h) :
    (h : ℝ) ^ 2 / 1024 ≤
      ((Finset.univ : Finset (Fin (h + 1) × Fin (h + 1))).filter
        (fun z : Fin (h + 1) × Fin (h + 1) =>
          h / 4 ≤ z.1.val - z.2.val ∧ z.1.val - z.2.val ≤ h / 2)).card := by
  let kk : Finset ℕ := Finset.range (h / 8 + 1)
  let dd : Finset ℕ := Finset.Icc (h / 4) (h / 2)
  let s : Finset (ℕ × ℕ) := kk.product dd
  let target : Finset (Fin (h + 1) × Fin (h + 1)) :=
    Finset.univ.filter (fun z : Fin (h + 1) × Fin (h + 1) =>
      h / 4 ≤ z.1.val - z.2.val ∧ z.1.val - z.2.val ≤ h / 2)
  let f : {z // z ∈ s} → {z : Fin (h + 1) × Fin (h + 1) // z ∈ target} := by
    intro z
    have hz := z.2
    have hk : z.1.1 ≤ h / 8 := by
      have h := (Finset.mem_range.mp (Finset.mem_product.mp hz).1)
      omega
    have hd := Finset.mem_Icc.mp (Finset.mem_product.mp hz).2
    have hj : z.1.1 + z.1.2 ≤ h := by omega
    refine ⟨(⟨z.1.1 + z.1.2, by omega⟩, ⟨z.1.1, by omega⟩), ?_⟩
    simp only [target, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> omega
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : a.1.1 = b.1.1 := by
      have h := congrArg (fun z : {z : Fin (h + 1) × Fin (h + 1) // z ∈ target} =>
        z.1.2.val) hab
      simpa [f] using h
    have h2 : a.1.1 + a.1.2 = b.1.1 + b.1.2 := by
      have h := congrArg (fun z : {z : Fin (h + 1) × Fin (h + 1) // z ∈ target} =>
        z.1.1.val) hab
      simpa [f] using h
    have h3 : a.1.2 = b.1.2 := by omega
    exact Subtype.ext (Prod.ext h1 h3)
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  change (h : ℝ) ^ 2 / 1024 ≤ (target.card : ℝ)
  have h1N : h ≤ 32 * (h / 8 + 1) := by omega
  have h2N : h ≤ 32 * (h / 2 - h / 4 + 1) := by omega
  have h1R : (h : ℝ) ≤ 32 * ((h / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast h1N
  have h2R : (h : ℝ) ≤ 32 * ((h / 2 - h / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast h2N
  have hscN : s.card = (h / 8 + 1) * (h / 2 - h / 4 + 1) := by
    simp [s, kk, dd, Finset.card_product]
    omega
  have hprod := mul_le_mul h1R h2R (by positivity) (by positivity)
  have hsq : (h : ℝ) ^ 2 ≤ 1024 * (s.card : ℝ) := by
    rw [hscN, Nat.cast_mul]
    nlinarith
  have hscle : (s.card : ℝ) ≤ (target.card : ℝ) := by exact_mod_cast hc
  nlinarith

lemma cos_le_one_sub_of_angle {θ : ℝ}
    (hlo : Real.pi / 256 ≤ |θ|) (hhi : |θ| ≤ Real.pi) :
    Real.cos θ ≤ 1 - 1 / 32768 := by
  have hhalf : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div]
    linarith [abs_nonneg θ]
  have hs := Real.mul_abs_le_abs_sin hhalf
  have h2 : Real.pi / 512 ≤ |θ / 2| := by
    rw [abs_div]
    linarith [abs_nonneg θ]
  have hsin : (1 / 256 : ℝ) ≤ |Real.sin (θ / 2)| := by
    have hconst : (2 / Real.pi) * (Real.pi / 512) = 1 / 256 := by
      field_simp
      norm_num
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    rw [hconst] at hmul
    exact hmul.trans hs
  have hsin2 : (1 / 256 : ℝ) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have ha : |(1 / 256 : ℝ)| ≤ |Real.sin (θ / 2)| := by
      simpa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/256)] using hsin
    have hsq := sq_le_sq.mpr ha
    simpa [sq_abs] using hsq
  have hcos := Real.cos_two_mul_eq_one_sub (θ / 2)
  have h2θ : 2 * (θ / 2) = θ := by ring
  rw [h2θ] at hcos
  nlinarith

lemma sum_cos_le_of_good_diff (h : ℕ) (hh : 32 ≤ h) (θ : ℝ)
    (hgood : ∀ j k : Fin (h + 1), h / 4 ≤ j.val - k.val →
      j.val - k.val ≤ h / 2 →
      Real.cos (θ * ((j : ℝ) - (k : ℝ))) ≤ 1 - 1 / 32768) :
    (1 / ((h + 1 : ℕ) : ℝ) ^ 2) *
      (∑ j : Fin (h + 1), ∑ k : Fin (h + 1),
        Real.cos (θ * ((j : ℝ) - (k : ℝ)))) ≤ 1 - extraGap := by
  let Q : Fin (h + 1) × Fin (h + 1) → Prop := fun z =>
    h / 4 ≤ z.1.val - z.2.val ∧ z.1.val - z.2.val ≤ h / 2
  let F : Finset (Fin (h + 1) × Fin (h + 1)) := Finset.univ.filter Q
  have hFreal : (h : ℝ) ^ 2 / 1024 ≤ (F.card : ℝ) := by
    simpa [F, Q] using card_good_diff_pairs_ge h hh
  let comp : Finset (Fin (h + 1) × Fin (h + 1)) :=
    Finset.univ.filter (fun z => ¬ Q z)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (h + 1) × Fin (h + 1))))
    (p := Q) (f := fun z : Fin (h + 1) × Fin (h + 1) =>
      Real.cos (θ * ((z.1 : ℝ) - (z.2 : ℝ))))
  have hleft : (∑ z ∈ F, Real.cos (θ * ((z.1 : ℝ) - (z.2 : ℝ)))) ≤
      (F.card : ℝ) * (1 - 1 / 32768) := by
    calc (∑ z ∈ F, Real.cos (θ * ((z.1 : ℝ) - (z.2 : ℝ))))
        ≤ ∑ z ∈ F, (1 - 1 / 32768) := by
          apply Finset.sum_le_sum
          intro z hz
          have hq : Q z := (Finset.mem_filter.mp hz).2
          exact hgood z.1 z.2 hq.1 hq.2
      _ = (F.card : ℝ) * (1 - 1 / 32768) := by simp; ring
  have hright : (∑ z ∈ comp, Real.cos (θ * ((z.1 : ℝ) - (z.2 : ℝ)))) ≤
      (comp.card : ℝ) := by
    calc (∑ z ∈ comp, Real.cos (θ * ((z.1 : ℝ) - (z.2 : ℝ))))
        ≤ ∑ z ∈ comp, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro z _
          exact Real.cos_le_one _
      _ = (comp.card : ℝ) := by simp
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (h + 1) × Fin (h + 1)))) (p := Q)
  have htotalcard : F.card + comp.card = (h + 1) * (h + 1) := by
    simpa [F, comp, Fintype.card_prod, Fintype.card_fin] using hcard
  have htotalcardR : (F.card : ℝ) + (comp.card : ℝ) = ((h + 1 : ℕ) : ℝ) ^ 2 := by
    have hz := congrArg (fun n : ℕ => (n : ℝ)) htotalcard
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hz
    rw [show ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 by push_cast; ring]
    rw [hz]
    ring
  have hsumprod : (∑ z : Fin (h + 1) × Fin (h + 1),
      Real.cos (θ * ((z.1 : ℝ) - (z.2 : ℝ)))) ≤
      ((h + 1 : ℕ) : ℝ) ^ 2 - (1 / 32768) * (F.card : ℝ) := by
    have hsplit' := hsplit
    have hle := add_le_add hleft hright
    linarith
  have hgoal : (∑ j : Fin (h + 1), ∑ k : Fin (h + 1),
      Real.cos (θ * ((j : ℝ) - (k : ℝ)))) =
      ∑ z : Fin (h + 1) × Fin (h + 1),
        Real.cos (θ * ((z.1 : ℝ) - (z.2 : ℝ))) := by
    rw [Fintype.sum_prod_type]
  have hNpos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hNle : ((h + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (h : ℝ) ^ 2 := by
    have hhR : (32 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    push_cast
    nlinarith
  have hFfrac : (1 / 4096 : ℝ) ≤ (F.card : ℝ) / ((h + 1 : ℕ) : ℝ) ^ 2 := by
    rw [le_div_iff₀ hNpos]
    nlinarith [hFreal, hNle]
  rw [hgoal]
  calc (1 / ((h + 1 : ℕ) : ℝ) ^ 2) *
        (∑ z : Fin (h + 1) × Fin (h + 1),
          Real.cos (θ * ((z.1 : ℝ) - (z.2 : ℝ))))
      ≤ (1 / ((h + 1 : ℕ) : ℝ) ^ 2) *
          (((h + 1 : ℕ) : ℝ) ^ 2 - (1 / 32768) * (F.card : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hsumprod (by positivity)
    _ = 1 - (1 / 32768) * ((F.card : ℝ) / ((h + 1 : ℕ) : ℝ) ^ 2) := by
        field_simp
    _ ≤ 1 - (1 / 32768) * (1 / 4096 : ℝ) := by
        nlinarith [hFfrac]
    _ = 1 - extraGap := by norm_num [extraGap]

lemma normSq_osc_le_one_sub_extraGap_of_near (h : ℕ) {p m : ℕ} {t R : ℝ}
    (hh : 32 ≤ h) (hp : 0 < p) (hm : 0 < m)
    (hheq : h = sampleH1 m p)
    (hp16 : (16 : ℝ) * (m : ℝ) ≤ (p : ℝ))
    (hm2 : (m : ℝ) ≤ 2 * R) (hR4 : 4 ≤ R)
    (hδlo : R / 2 ≤ |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)|)
    (hδhi : |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)| < 8 * (m : ℝ)) :
    Complex.normSq (osc h (t / (p : ℝ))) ≤ 1 - extraGap := by
  let r : ℤ := round (t / (p : ℝ))
  let δ : ℝ := |t - (r : ℝ) * (p : ℝ)|
  let y : ℝ := (t - (r : ℝ) * (p : ℝ)) / (p : ℝ)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hδnonneg : 0 ≤ δ := abs_nonneg _
  have hyabs : |y| = δ / (p : ℝ) := by
    dsimp [y, δ]
    rw [abs_div, abs_of_pos hpR]
  have hhle : (h : ℝ) ≤ (p : ℝ) / (8 * (m : ℝ)) := by
    rw [hheq, sampleH1]
    have hc := Nat.cast_div_le (α := ℝ) (m := p) (n := 8 * m)
    norm_num at hc ⊢
    exact hc
  have hhlower : (p : ℝ) / (16 * (m : ℝ)) ≤ (h : ℝ) := by
    have hpd := p_le_sampleH1_add_one_mul m p hm
    have hpdR : (p : ℝ) ≤ ((h : ℝ) + 1) * (8 * (m : ℝ)) := by
      rw [hheq]; exact_mod_cast hpd
    have hp8 : (2 : ℝ) ≤ (p : ℝ) / (8 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ))]
      nlinarith
    have hdiv : (p : ℝ) / (8 * (m : ℝ)) ≤ (h : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ))]
      nlinarith
    have hhalf : (p : ℝ) / (16 * (m : ℝ)) = (p : ℝ) / (8 * (m : ℝ)) / 2 := by ring_nf
    have hhR : (32 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have hshift : ∀ j k : Fin (h + 1),
      Real.cos (2 * Real.pi * (t / (p : ℝ)) * ((j : ℝ) - (k : ℝ))) =
        Real.cos (2 * Real.pi * y * ((j : ℝ) - (k : ℝ))) := by
    intro j k
    have harg : 2 * Real.pi * (t / (p : ℝ)) * ((j : ℝ) - (k : ℝ)) =
        2 * Real.pi * y * ((j : ℝ) - (k : ℝ)) +
          (((r * ((j.val : ℤ) - (k.val : ℤ))) : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp [y, r]
      push_cast
      field_simp
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hcosgood : ∀ j k : Fin (h + 1), h / 4 ≤ j.val - k.val →
      j.val - k.val ≤ h / 2 →
      Real.cos ((2 * Real.pi * y) * ((j : ℝ) - (k : ℝ))) ≤ 1 - 1 / 32768 := by
    intro j k hj hk
    have hdnonneg : 0 ≤ (j : ℝ) - (k : ℝ) := by
      have : (k.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (by omega : k.val ≤ j.val)
      linarith
    have hjk : k.val ≤ j.val := by omega
    have hdlo : (h : ℝ) / 8 ≤ (j : ℝ) - (k : ℝ) := by
      have hn : h ≤ 8 * (h / 4) := by omega
      have hnr : (h : ℝ) ≤ 8 * ((h / 4 : ℕ) : ℝ) := by exact_mod_cast hn
      have hjn : (h / 4 : ℕ) ≤ j.val - k.val := by omega
      have hjr : ((h / 4 : ℕ) : ℝ) ≤ (j : ℝ) - (k : ℝ) := by
        have hcast : ((h / 4 : ℕ) : ℝ) ≤ ((j.val - k.val : ℕ) : ℝ) := by exact_mod_cast hjn
        rwa [Nat.cast_sub hjk] at hcast
      nlinarith
    have hdhi : (j : ℝ) - (k : ℝ) ≤ (h : ℝ) / 2 := by
      have hkR : ((j.val - k.val : ℕ) : ℝ) ≤ ((h / 2 : ℕ) : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_sub hjk] at hkR
      have hdiv2 := Nat.cast_div_le (α := ℝ) (m := h) (n := 2)
      norm_num at hdiv2
      linarith
    have hdrealnonneg : 0 ≤ (j : ℝ) - (k : ℝ) := hdnonneg
    have hθabs : |(2 * Real.pi * y) * ((j : ℝ) - (k : ℝ))| =
        2 * Real.pi * |y| * ((j : ℝ) - (k : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_nonneg hdnonneg]
    have hθlo : Real.pi / 256 ≤ |(2 * Real.pi * y) * ((j : ℝ) - (k : ℝ))| := by
      rw [hθabs]
      have hdle : (p : ℝ) / (128 * (m : ℝ)) ≤ (j : ℝ) - (k : ℝ) := by
        have hstep : (p : ℝ) / (128 * (m : ℝ)) ≤ (h : ℝ) / 8 := by
          have hdiv8 : (p : ℝ) / (16 * (m : ℝ)) / 8 ≤ (h : ℝ) / 8 := by gcongr
          have heq : (p : ℝ) / (128 * (m : ℝ)) = (p : ℝ) / (16 * (m : ℝ)) / 8 := by ring_nf
          rw [heq]
          exact hdiv8
        linarith
      have hbp : (p : ℝ) / (128 * (m : ℝ)) / (p : ℝ) * (p : ℝ) =
          (p : ℝ) / (128 * (m : ℝ)) := by field_simp
      have hprod : (R / 2) / (p : ℝ) * ((p : ℝ) / (128 * (m : ℝ))) =
          R / (256 * (m : ℝ)) := by field_simp; ring
      have hstep1 : (R / 2) / (p : ℝ) ≤ |y| := by
        rw [hyabs]
        gcongr
      have hstep2 : R / (256 * (m : ℝ)) ≤ 2 * Real.pi * |y| * ((j : ℝ) - (k : ℝ))
          / (2 * Real.pi) := by
        have := mul_le_mul hstep1 hdle (by positivity) (by positivity)
        calc R / (256 * (m : ℝ)) = (R/2)/(p:ℝ) * ((p:ℝ)/(128*(m:ℝ))) := hprod.symm
          _ ≤ |y| * ((j : ℝ) - (k : ℝ)) := by exact this
          _ = 2 * Real.pi * |y| * ((j : ℝ) - (k : ℝ)) / (2 * Real.pi) := by
              field_simp
      have hRle : R / (256 * (m : ℝ)) ≥ 1 / 512 := by
        rw [ge_iff_le]
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 512) (by positivity : (0 : ℝ) < 256 * (m : ℝ))]
        nlinarith
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hstep2
      have hmul2 := mul_le_mul_of_nonneg_left hRle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have hconst : (1 / 512 : ℝ) * (2 * Real.pi) = Real.pi / 256 := by ring
      linarith
    have hθhi : |(2 * Real.pi * y) * ((j : ℝ) - (k : ℝ))| ≤ Real.pi := by
      rw [hθabs, hyabs]
      have hle1 : (j : ℝ) - (k : ℝ) ≤ (p : ℝ) / (16 * (m : ℝ)) := by
        have hhalf : (h : ℝ) / 2 ≤ (p : ℝ) / (16 * (m : ℝ)) := by
          have hhcopy := hhle
          rw [show (p : ℝ) / (16 * (m : ℝ)) = (p : ℝ) / (8 * (m : ℝ)) / 2 by ring_nf]
          gcongr
        linarith
      calc 2 * Real.pi * (δ / (p : ℝ)) * ((j : ℝ) - (k : ℝ))
          ≤ 2 * Real.pi * ((8 * (m : ℝ)) / (p : ℝ)) * ((p : ℝ) / (16 * (m : ℝ))) := by
            gcongr
        _ = Real.pi := by field_simp; ring
    exact cos_le_one_sub_of_angle hθlo hθhi
  have havg := norm_sq_osc_eq_average h (t / (p : ℝ))
  rw [havg]
  have hsumshift : (∑ j : Fin (h + 1), ∑ k : Fin (h + 1),
      Real.cos (2 * Real.pi * (t / (p : ℝ)) * ((j : ℝ) - (k : ℝ)))) =
      (∑ j : Fin (h + 1), ∑ k : Fin (h + 1),
        Real.cos ((2 * Real.pi * y) * ((j : ℝ) - (k : ℝ)))) := by
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    exact hshift j k
  rw [hsumshift]
  exact sum_cos_le_of_good_diff h hh (2 * Real.pi * y) hcosgood

end

end P312II
