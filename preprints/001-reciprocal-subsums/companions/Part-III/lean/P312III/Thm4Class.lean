import P312III.Thm4Analytic2
import P312III.Elementary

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

/-- The dyadic exponent `floor(log p / log 2)` of a natural number. -/
def dyK (p : ℕ) : ℕ := Nat.floor (Real.log (p : ℝ) / Real.log 2)

lemma dyadic_floor_bounds_nat {p : ℕ} (hp : 1 ≤ p) :
    (2 : ℕ) ^ dyK p ≤ p ∧ p < 2 ^ (dyK p + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_nonneg : 0 ≤ Real.log (p : ℝ) / Real.log 2 :=
    div_nonneg hlogp_nonneg (le_of_lt hlog2pos)
  have hle : (dyK p : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 := by
    unfold dyK
    exact Nat.floor_le hr_nonneg
  have hlt : Real.log (p : ℝ) / Real.log 2 < (dyK p : ℝ) + 1 := by
    unfold dyK
    exact Nat.lt_floor_add_one _
  have hlow : Real.log ((2 : ℝ) ^ dyK p) ≤ Real.log (p : ℝ) := by
    rw [Real.log_pow]
    have h := mul_le_mul_of_nonneg_right hle (le_of_lt hlog2pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hlog2pos)] at h
  have hhigh : Real.log (p : ℝ) < Real.log ((2 : ℝ) ^ (dyK p + 1)) := by
    rw [Real.log_pow]
    push_cast
    have h := mul_lt_mul_of_pos_right hlt hlog2pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hlog2pos)] at h
  have h2kposR : (0 : ℝ) < (2 : ℝ) ^ dyK p := by positivity
  have h1 := (Real.log_le_log_iff h2kposR hp_pos).mp hlow
  have h2 := (Real.log_lt_log_iff hp_pos (by positivity)).mp hhigh
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

lemma N_ge_x_div_L {x : ℝ} (hs : AnalyticSmall x) :
    x ^ (2 - delta) / L x ≤ (N x : ℝ) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hX0 : 0 < x ^ (2 - delta) := Real.rpow_pos_of_pos hx0 _
  have h1 : x ^ (2 - delta) ≤ (Nat.ceil (x ^ (2 - delta)) : ℝ) := Nat.le_ceil _
  have h2 : (Nat.ceil (x ^ (2 - delta)) : ℝ) / L x ≤
      (Nat.ceil ((Nat.ceil (x ^ (2 - delta)) : ℝ) / L x) : ℝ) := Nat.le_ceil _
  calc x ^ (2 - delta) / L x ≤ (Nat.ceil (x ^ (2 - delta)) : ℝ) / L x :=
        div_le_div_of_nonneg_right h1 (le_of_lt hLpos)
    _ ≤ (N x : ℝ) := by simpa [N] using h2

lemma N_le_x_pow {x : ℝ} (hs : AnalyticSmall x) :
    (N x : ℝ) ≤ x ^ (2 - delta) := by
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hX0 : 0 < x ^ (2 - delta) := Real.rpow_pos_of_pos hx0 _
  set X : ℝ := x ^ (2 - delta)
  have hXL : 2 * (L x + 1) ≤ X := by
    have h := hs.hp0_dom
    dsimp [X]
    nlinarith [hs.hx_big, hLbig]
  have hN_lt : (N x : ℝ) < (X + 1) / L x + 1 := by
    unfold N
    have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ (Nat.ceil X : ℝ) / L x by positivity)
    have hceilX_le : (Nat.ceil X : ℝ) ≤ X + 1 := le_of_lt (Nat.ceil_lt_add_one (le_of_lt hX0))
    calc (Nat.ceil ((Nat.ceil X : ℝ) / L x) : ℝ)
        < (Nat.ceil X : ℝ) / L x + 1 := hceil_lt
      _ ≤ (X + 1) / L x + 1 := by
          have h := div_le_div_of_nonneg_right hceilX_le (le_of_lt hLpos)
          linarith
  have hfrac : (X + 1) / L x ≤ X - 1 := by
    rw [div_le_iff₀ hLpos]
    have hLm1 : 1 ≤ L x - 1 := by linarith
    have hprod : X * (L x - 1) ≥ 2 * (L x + 1) * 1 := by
      exact mul_le_mul hXL hLm1 (by norm_num) (le_of_lt hX0)
    nlinarith [hprod, hLbig, hXL]
  linarith

lemma log_rpow_x_eq {x : ℝ} (hx : 0 < x) :
    Real.log (x ^ (2 - delta)) = (2 - delta) * L x := by
  rw [Real.log_rpow hx]
  rfl

lemma exists_dyadic_class {x C1 : ℝ} {E : Finset ℕ}
    (hs : AnalyticSmall x) (hC1 : 0 < C1) (hE : Config x E)
    (hlogp : ∀ p ∈ E, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2)
    (hCL : 4 * (C1 + 1) ≤ L x) :
    ∃ F : Finset ℕ, ∃ p0 : ℕ,
      F ⊆ E ∧ F.Nonempty ∧ p0 ∈ F ∧ (∀ p ∈ F, p0 ≤ p) ∧
      (∀ p ∈ F, p.Prime) ∧ (∀ p ∈ F, p < 2 * p0) ∧
      x ^ (2 - delta) ≤ (p0 : ℝ) ∧
      (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ) ∧
      Real.log (F.card : ℝ) ≤ (1 + (1 - delta)) * L x := by
  classical
  have hx0 := hs.x_pos
  have hLpos := hs.L_pos
  have hLbig := hs.hL_big
  have hL1 := hs.L_ge_one
  have hLge1 : (1 : ℝ) ≤ L x := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  -- class index bound
  set K : ℕ := Nat.ceil (C1 * (L x) ^ 2 / Real.log 2) + 1
  let cls : ℕ → Finset ℕ := fun k => E.filter fun p =>
    Nat.floor (Real.log (p : ℝ) / Real.log 2) = k
  -- show every p in E belongs to a class k < K
  have hmem_cls : ∀ p ∈ E, dyK p < K ∧ p ∈ cls (dyK p) := by
    intro p hpE
    have hp_prime : p.Prime := hE.2.1 p hpE
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 1 ≤ p := by have := hp_prime.two_le; omega
      exact_mod_cast this
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by
      have : 1 < p := hp_prime.one_lt
      exact_mod_cast this)
    have hr_le : Real.log (p : ℝ) / Real.log 2 ≤ C1 * (L x) ^ 2 / Real.log 2 := by
      apply div_le_div_of_nonneg_right (hlogp p hpE) (le_of_lt hlog2pos)
    have hcl : C1 * (L x) ^ 2 / Real.log 2 ≤
        (Nat.ceil (C1 * (L x) ^ 2 / Real.log 2) : ℝ) := Nat.le_ceil _
    have hKlt : dyK p < K := by
      have hdy : (dyK p : ℝ) ≤ Nat.ceil (C1 * (L x) ^ 2 / Real.log 2) := by
        have : (dyK p : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 := by
          unfold dyK
          exact Nat.floor_le (div_nonneg (le_of_lt hlogp_pos) (le_of_lt hlog2pos))
        linarith
      have hnat : dyK p ≤ Nat.ceil (C1 * (L x) ^ 2 / Real.log 2) := by
        exact_mod_cast hdy
      dsimp [K]
      omega
    refine ⟨hKlt, ?_⟩
    dsimp [cls]
    rw [Finset.mem_filter]
    exact ⟨hpE, rfl⟩
  have hcover : E = (Finset.range K).biUnion cls := by
    ext p
    constructor
    · intro hpE
      obtain ⟨hlt, hmem⟩ := hmem_cls p hpE
      exact Finset.mem_biUnion.mpr ⟨dyK p, Finset.mem_range.mpr hlt, hmem⟩
    · intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨k, hk, hpcls⟩
      exact (Finset.mem_filter.mp hpcls).1
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) cls := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hpa hpb
    have hpa' := (Finset.mem_filter.mp hpa).2
    have hpb' := (Finset.mem_filter.mp hpb).2
    exact hab (hpa'.symm.trans hpb')
  have hsum : ∑ k ∈ Finset.range K, (cls k).card = E.card := by
    rw [hcover]
    exact (Finset.card_biUnion hdisj).symm
  have hKne : (Finset.range K).Nonempty := by
    apply Finset.nonempty_range_iff.mpr
    dsimp [K]
    omega
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range K) (fun j => (cls j).card) hKne
  set F : Finset ℕ := cls k
  have hEcard_pos : 0 < E.card := by
    rw [hE.2.2.1]
    exact N_pos (by linarith [hs.hx_big])
  have hsum_le : E.card ≤ K * F.card := by
    rw [← hsum]
    calc ∑ j ∈ Finset.range K, (cls j).card
        ≤ ∑ j ∈ Finset.range K, (cls k).card :=
          Finset.sum_le_sum fun j hj => hmax j hj
      _ = K * (cls k).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hFcard_pos : 0 < F.card := by
    by_contra hnot
    have h0 : F.card = 0 := by omega
    have : E.card ≤ 0 := by
      calc E.card ≤ K * F.card := hsum_le
        _ = 0 := by rw [h0, Nat.mul_zero]
    omega
  have hFne : F.Nonempty := Finset.card_pos.mp hFcard_pos
  have hFE : F ⊆ E := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  set p0 : ℕ := F.min' hFne
  have hp0F : p0 ∈ F := Finset.min'_mem F hFne
  have hp0min : ∀ p ∈ F, p0 ≤ p := fun p hp => Finset.min'_le F p hp
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => hE.2.1 p (hFE hp)
  have hp0dom : x ^ (2 - delta) ≤ (p0 : ℝ) := by
    have hp0E : p0 ∈ E := hFE hp0F
    have hp0ge : (N x : ℝ) * (L x) ^ 2 ≤ (p0 : ℝ) := hE.2.2.2 p0 hp0E
    have hNge := N_ge_x_div_L hs
    have hL2 : (1 : ℝ) ≤ (L x) ^ 2 := by nlinarith [hLbig]
    have h1 : x ^ (2 - delta) ≤ (N x : ℝ) * L x := by
      calc x ^ (2 - delta) = (x ^ (2 - delta) / L x) * L x := by
            field_simp [ne_of_gt hLpos]
        _ ≤ (N x : ℝ) * L x := mul_le_mul_of_nonneg_right hNge (le_of_lt hLpos)
    have h2 : (N x : ℝ) * L x ≤ (N x : ℝ) * (L x) ^ 2 := by
      have hNpos : (0 : ℝ) ≤ (N x : ℝ) := Nat.cast_nonneg _
      have hLle : L x ≤ (L x) ^ 2 := by nlinarith [hLbig]
      exact mul_le_mul_of_nonneg_left hLle hNpos
    linarith
  have hFlt : ∀ p ∈ F, p < 2 * p0 := by
    intro p hp
    have hdy := (dyadic_floor_bounds_nat (p := p) (by
      have hpp := hFp p hp
      have := hpp.two_le; omega)).2
    have hk_eq : dyK p = k := (Finset.mem_filter.mp hp).2
    rw [hk_eq] at hdy
    have hdy0 := (dyadic_floor_bounds_nat (p := p0) (by
      have hpp := hFp p0 hp0F
      have := hpp.two_le; omega)).1
    have hk0_eq : dyK p0 = k := (Finset.mem_filter.mp hp0F).2
    rw [hk0_eq] at hdy0
    have hle_pow : (2 : ℕ) ^ k ≤ p0 := hdy0
    calc p < 2 ^ (k + 1) := hdy
      _ = 2 * 2 ^ k := by rw [pow_succ]; ring
      _ ≤ 2 * p0 := Nat.mul_le_mul_left 2 hle_pow
  -- cardinal bounds
  have hFcard_le_N : F.card ≤ N x := by
    have := Finset.card_le_card hFE
    rwa [hE.2.2.1] at this
  have hMhi : Real.log (F.card : ℝ) ≤ (1 + (1 - delta)) * L x := by
    have hleX : (F.card : ℝ) ≤ x ^ (2 - delta) := by
      have h1 : (F.card : ℝ) ≤ (N x : ℝ) := by exact_mod_cast hFcard_le_N
      exact le_trans h1 (N_le_x_pow hs)
    have hFposR : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFcard_pos
    have hlogle := Real.log_le_log hFposR hleX
    have hlogX : Real.log (x ^ (2 - delta)) = (2 - delta) * L x := log_rpow_x_eq hx0
    have hcoef : (2 - delta : ℝ) = 1 + (1 - delta) := by ring
    linarith [hlogX, hcoef]
  -- lower bound on F.card
  have hK_le : (K : ℝ) ≤ 4 * (C1 + 1) * (L x) ^ 2 := by
    have hceille : (Nat.ceil (C1 * (L x) ^ 2 / Real.log 2) : ℝ) <
        C1 * (L x) ^ 2 / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlog2inv : 1 / Real.log 2 ≤ 2 := by
      have hpos := hlog2pos
      rw [div_le_iff₀ hpos]
      linarith
    have hdiv : C1 * (L x) ^ 2 / Real.log 2 ≤ 2 * (C1 * (L x) ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hlog2inv (show 0 ≤ C1 * (L x) ^ 2 by positivity)
      calc C1 * (L x) ^ 2 / Real.log 2 = C1 * (L x) ^ 2 * (1 / Real.log 2) := by ring
        _ ≤ C1 * (L x) ^ 2 * 2 := h
        _ = 2 * (C1 * (L x) ^ 2) := by ring
    have hL2ge1 : (1 : ℝ) ≤ (L x) ^ 2 := by nlinarith [hLbig]
    have hK_eq : (K : ℝ) =
        (Nat.ceil (C1 * (L x) ^ 2 / Real.log 2) : ℝ) + 1 := by
      dsimp [K]
      push_cast
      ring
    have hfin : 2 * (C1 * (L x) ^ 2) + 2 ≤ 4 * (C1 + 1) * (L x) ^ 2 := by
      nlinarith [hL2ge1, hC1]
    linarith [hK_eq, hceille, hdiv, hfin]
  have hF_ge : (x ^ (2 - delta) / L x) / (4 * (C1 + 1) * (L x) ^ 2) ≤ (F.card : ℝ) := by
    have hEge := N_ge_x_div_L hs
    have hEge' : x ^ (2 - delta) / L x ≤ (E.card : ℝ) := by
      rw [hE.2.2.1]; exact hEge
    have hsum_leR : (E.card : ℝ) ≤ (K : ℝ) * (F.card : ℝ) := by exact_mod_cast hsum_le
    have hdenpos : (0 : ℝ) < (K : ℝ) := by
      have hKpos : 0 < K := by
        dsimp [K]
        omega
      exact_mod_cast hKpos
    have hFge1 : (E.card : ℝ) / (K : ℝ) ≤ (F.card : ℝ) := by
      rw [div_le_iff₀ hdenpos]
      linarith [hsum_leR]
    have hKleR : (K : ℝ) ≤ 4 * (C1 + 1) * (L x) ^ 2 := hK_le
    have h1 : (E.card : ℝ) / (4 * (C1 + 1) * (L x) ^ 2) ≤ (E.card : ℝ) / (K : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg E.card) hdenpos hKleR
    have h2 : (x ^ (2 - delta) / L x) / (4 * (C1 + 1) * (L x) ^ 2) ≤
        (E.card : ℝ) / (4 * (C1 + 1) * (L x) ^ 2) := by
      apply div_le_div_of_nonneg_right hEge' (by positivity)
    linarith
  have hMlo : (1 + (1 - delta)) * L x - 4 * Real.log (L x) ≤ Real.log (F.card : ℝ) := by
    have hFposR : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFcard_pos
    have hbase_pos : 0 < x ^ (2 - delta) / L x / (4 * (C1 + 1) * (L x) ^ 2) := by
      have hX0 : 0 < x ^ (2 - delta) := Real.rpow_pos_of_pos hx0 _
      positivity
    have hlogle := Real.log_le_log hbase_pos hF_ge
    have hlog_base : Real.log (x ^ (2 - delta) / L x / (4 * (C1 + 1) * (L x) ^ 2)) =
        (2 - delta) * L x - Real.log (L x) - Real.log (4 * (C1 + 1)) - 2 * Real.log (L x) := by
      have hX0 : 0 < x ^ (2 - delta) := Real.rpow_pos_of_pos hx0 _
      have h4pos : 0 < 4 * (C1 + 1) := by linarith
      have hden2 : (0 : ℝ) < 4 * (C1 + 1) * (L x) ^ 2 := by positivity
      rw [Real.log_div (ne_of_gt (div_pos hX0 hLpos)) (ne_of_gt hden2)]
      rw [Real.log_div (ne_of_gt hX0) (ne_of_gt hLpos)]
      rw [log_rpow_x_eq hx0]
      rw [Real.log_mul (ne_of_gt h4pos) (ne_of_gt (pow_pos hLpos 2))]
      rw [Real.log_pow]
      push_cast
      ring
    have hlogCL : Real.log (4 * (C1 + 1)) ≤ Real.log (L x) := by
      have hpos4 : 0 < 4 * (C1 + 1) := by linarith
      have hCL' : 4 * (C1 + 1) ≤ L x := hCL
      exact Real.log_le_log hpos4 hCL'
    have hcoef : (2 - delta : ℝ) = 1 + (1 - delta) := by ring
    nlinarith [hlogle, hlog_base, hlogCL, hcoef]
  refine ⟨F, p0, hFE, hFne, hp0F, hp0min, hFp, hFlt, hp0dom, ?_, hMhi⟩
  linarith [hMlo]

end

end P312III
