module

public import P312II.TailParams

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

lemma mass_filter_eq_sum_weight (s : Multiset ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    P312.mass (s.filter Q) = ∑ p ∈ s.toFinset.filter Q, weight s p := by
  rw [P312.mass_eq_count_sum, Multiset.toFinset_filter]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hQ : Q p := (Finset.mem_filter.mp hp).2
  have hc : Multiset.count p (s.filter Q) = s.count p :=
    Multiset.count_filter_of_pos (p := Q) (s := s) (a := p) hQ
  rw [hc]
  rfl

lemma weight_nonneg (s : Multiset ℕ) (p : ℕ) : 0 ≤ weight s p := by
  unfold weight
  positivity

def tailAlpha (g : ℝ) (i : ℕ) : ℝ := (2 : ℝ) ^ i / g

def tailBand (M : Multiset ℕ) (g : ℝ) (i : ℕ) : Multiset ℕ :=
  M.filter (fun p => tailAlpha g i / 2 < weight M p ∧ weight M p ≤ tailAlpha g i)

lemma tailAlpha_pos {g : ℝ} (hg : 0 < g) (i : ℕ) : 0 < tailAlpha g i := by
  unfold tailAlpha
  positivity

lemma heavy_subset_biUnion_tailBand {M : Multiset ℕ} {g : ℝ}
    (hg : 1 < g) (hwlt : ∀ p ∈ M, weight M p < 1) :
    M.toFinset.filter (fun p => 1 / g < weight M p) ⊆
      (Finset.Icc 1 (tailK g)).biUnion
        (fun i => M.toFinset.filter (fun p =>
          tailAlpha g i / 2 < weight M p ∧ weight M p ≤ tailAlpha g i)) := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpM, hw⟩
  have hpMs : p ∈ M := Multiset.mem_toFinset.mp hpM
  have hgpos : 0 < g := by linarith
  have hl2 : 0 < Real.log 2 := log_two_pos'
  have hgw1 : 1 < g * weight M p := by
    have := (div_lt_iff₀ hgpos).mp hw
    simpa [mul_comm] using this
  have hgwlt : g * weight M p < g := by
    have h := mul_lt_mul_of_pos_left (hwlt p hpMs) hgpos
    simpa using h
  have hgwpos : 0 < g * weight M p := by linarith
  let i : ℕ := Nat.ceil (Real.log (g * weight M p) / Real.log 2)
  have ht0 : 0 < Real.log (g * weight M p) / Real.log 2 :=
    div_pos (Real.log_pos hgw1) hl2
  have hi0 : 0 < i := Nat.ceil_pos.mpr ht0
  have hi1 : 1 ≤ i := hi0
  have hiK : i ≤ tailK g := by
    apply Nat.ceil_le_ceil
    apply div_le_div_of_nonneg_right _ hl2.le
    exact Real.log_le_log hgwpos hgwlt.le
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hiK⟩, ?_⟩
  refine Finset.mem_filter.mpr ⟨hpM, ?_⟩
  have hiff := (Nat.ceil_eq_iff (a := Real.log (g * weight M p) / Real.log 2)
      (n := i) (Nat.ne_of_gt hi0)).mp rfl
  have hlowerlog : ((i - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (g * weight M p) := by
    have h := mul_lt_mul_of_pos_right hiff.1 hl2
    have hdiv : Real.log (g * weight M p) / Real.log 2 * Real.log 2 =
        Real.log (g * weight M p) := div_mul_cancel₀ _ (ne_of_gt hl2)
    rw [hdiv] at h
    exact h
  have hupperlog : Real.log (g * weight M p) ≤ (i : ℝ) * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right hiff.2 hl2.le
    have hdiv : Real.log (g * weight M p) / Real.log 2 * Real.log 2 =
        Real.log (g * weight M p) := div_mul_cancel₀ _ (ne_of_gt hl2)
    rw [hdiv] at h
    exact h
  have hlowpow : (2 : ℝ) ^ (i - 1) < g * weight M p := by
    have he := Real.exp_lt_exp.mpr hlowerlog
    rwa [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hgwpos] at he
  have huppow : g * weight M p ≤ (2 : ℝ) ^ i := by
    have he := Real.exp_le_exp.mpr hupperlog
    rwa [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hgwpos] at he
  have hpoweq : (2 : ℝ) ^ i = (2 : ℝ) ^ (i - 1) * 2 := by
    have hsub : (i - 1) + 1 = i := Nat.sub_add_cancel hi1
    have h := pow_succ (2 : ℝ) (i - 1)
    simpa [hsub] using h
  have hαhalf : tailAlpha g i / 2 = (2 : ℝ) ^ (i - 1) / g := by
    unfold tailAlpha
    rw [hpoweq]
    field_simp [hgpos.ne']
  constructor
  · rw [hαhalf, div_lt_iff₀ hgpos]
    simpa [mul_comm] using hlowpow
  · rw [tailAlpha, le_div_iff₀ hgpos]
    simpa [mul_comm] using huppow

lemma tailBandFamily_pairwiseDisjoint {M : Multiset ℕ} {g : ℝ} (hg : 1 < g) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 (tailK g)) : Set ℕ)
      (fun i => M.toFinset.filter (fun p =>
        tailAlpha g i / 2 < weight M p ∧ weight M p ≤ tailAlpha g i)) := by
  intro i hi j hj hij
  have hgpos : 0 < g := by linarith
  have step : ∀ a b : ℕ, a ∈ Finset.Icc 1 (tailK g) → b ∈ Finset.Icc 1 (tailK g) → a < b →
      Disjoint (M.toFinset.filter (fun p =>
        tailAlpha g a / 2 < weight M p ∧ weight M p ≤ tailAlpha g a))
        (M.toFinset.filter (fun p =>
        tailAlpha g b / 2 < weight M p ∧ weight M p ≤ tailAlpha g b)) := by
    intro a b ha hb hab
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hle : weight M p ≤ tailAlpha g a := (Finset.mem_filter.mp hpa).2.2
    have hgt : tailAlpha g b / 2 < weight M p := (Finset.mem_filter.mp hpb).2.1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hab1 : a ≤ b - 1 := by omega
    have hpow : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (b - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hab1
    have hhalf : tailAlpha g a ≤ tailAlpha g b / 2 := by
      calc tailAlpha g a = (2 : ℝ) ^ a / g := rfl
        _ ≤ (2 : ℝ) ^ (b - 1) / g := div_le_div_of_nonneg_right hpow hgpos.le
        _ = tailAlpha g b / 2 := by
              have hpowb : (2 : ℝ) ^ b = (2 : ℝ) ^ (b - 1) * 2 := by
                have hsub : (b - 1) + 1 = b := Nat.sub_add_cancel hb1
                have h := pow_succ (2 : ℝ) (b - 1)
                simpa [hsub] using h
              unfold tailAlpha
              rw [hpowb]
              field_simp [hgpos.ne']
    linarith
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact step i j hi hj hlt
  · exact (step j i hj hi hgt).symm


lemma mass_tailBand_le (M : Multiset ℕ) (g : ℝ) (i : ℕ) :
    P312.mass (tailBand M g i) ≤ (tailBand M g i).toFinset.card * tailAlpha g i := by
  rw [P312.mass_eq_count_sum]
  calc
    (∑ p ∈ (tailBand M g i).toFinset, (tailBand M g i).count p / (p : ℝ))
        = ∑ p ∈ (tailBand M g i).toFinset, weight (tailBand M g i) p := by rfl
    _ = ∑ p ∈ (tailBand M g i).toFinset, weight M p := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          have hp' : p ∈ tailBand M g i := Multiset.mem_toFinset.mp hp
          unfold tailBand at hp'
          exact weight_filter_eq hp'
    _ ≤ ∑ p ∈ (tailBand M g i).toFinset, tailAlpha g i := by
          refine Finset.sum_le_sum ?_
          intro p hp
          have hp' : p ∈ tailBand M g i := Multiset.mem_toFinset.mp hp
          exact (Multiset.mem_filter.mp hp').2.2
    _ = (tailBand M g i).toFinset.card * tailAlpha g i := by
          rw [Finset.sum_const, nsmul_eq_mul]

lemma mass_tailBand_le_of_card_lt {M : Multiset ℕ} {g : ℝ} {i T : ℕ}
    (hcard : (tailBand M g i).toFinset.card < T) (hα : 0 < tailAlpha g i) :
    P312.mass (tailBand M g i) ≤ (T : ℝ) * tailAlpha g i :=
  (mass_tailBand_le M g i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard.le) hα.le)

lemma mass_heavy_le_sum_tailBand {M : Multiset ℕ} {g : ℝ}
    (hg : 1 < g) (hwlt : ∀ p ∈ M, weight M p < 1) :
    P312.mass (M.filter (fun p => 1 / g < weight M p)) ≤
      ∑ i ∈ Finset.Icc 1 (tailK g), P312.mass (tailBand M g i) := by
  rw [mass_filter_eq_sum_weight]
  let B : ℕ → Finset ℕ := fun i => M.toFinset.filter (fun p =>
    tailAlpha g i / 2 < weight M p ∧ weight M p ≤ tailAlpha g i)
  have hsub : M.toFinset.filter (fun p => 1 / g < weight M p) ⊆
      (Finset.Icc 1 (tailK g)).biUnion B := by
    simpa [B] using heavy_subset_biUnion_tailBand (M := M) hg hwlt
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (tailK g)) : Set ℕ) B :=
    tailBandFamily_pairwiseDisjoint (M := M) hg
  calc
    (∑ p ∈ M.toFinset.filter (fun p => 1 / g < weight M p), weight M p)
        ≤ ∑ p ∈ (Finset.Icc 1 (tailK g)).biUnion B, weight M p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (by intro x hx hxH; exact weight_nonneg M x)
    _ = ∑ i ∈ Finset.Icc 1 (tailK g), ∑ p ∈ B i, weight M p :=
          Finset.sum_biUnion hdisj
    _ = ∑ i ∈ Finset.Icc 1 (tailK g), P312.mass (tailBand M g i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact (mass_filter_eq_sum_weight M (fun p =>
            tailAlpha g i / 2 < weight M p ∧ weight M p ≤ tailAlpha g i)).symm


end
end P312II
