import P312III.Thm4Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- Number of integers `d` with `|d| ≤ h` and fixed `|d| = k`. -/
def triCard (h : ℕ) (z : ℤ) : ℕ :=
  if Int.natAbs z ≤ h then h + 1 - Int.natAbs z else 0

/-- Values `v ∈ [0,h]` for which `v + z ∈ [0,h]`. -/
def intTriFinset (h : ℕ) (z : ℤ) : Finset ℕ :=
  (Finset.range (h + 1)).filter fun v => 0 ≤ (v : ℤ) + z ∧ (v : ℤ) + z ≤ (h : ℤ)

lemma card_intTriFinset (h : ℕ) (z : ℤ) :
    (intTriFinset h z).card = triCard h z := by
  classical
  unfold triCard intTriFinset
  by_cases hle : Int.natAbs z ≤ h
  · rw [ite_eq_left hle]
    by_cases hz : 0 ≤ z
    · have hz1 : (Int.natAbs z : ℤ) = z := by
        rw [Int.natCast_natAbs, abs_of_nonneg hz]
      have hfilt : (Finset.range (h + 1)).filter
          (fun v : ℕ => 0 ≤ (v : ℤ) + z ∧ (v : ℤ) + z ≤ (h : ℤ)) =
          Finset.range (h + 1 - Int.natAbs z) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hv, h0, hle'⟩
          omega
        · intro hv
          refine ⟨?_, ?_, ?_⟩ <;> omega
      rw [hfilt, Finset.card_range]
    · have hzneg : z < 0 := lt_of_not_ge hz
      have hz1 : (Int.natAbs z : ℤ) = -z := by
        rw [Int.natCast_natAbs, abs_of_neg hzneg]
      let n := Int.natAbs z
      have hfilt : (Finset.range (h + 1)).filter
          (fun v : ℕ => 0 ≤ (v : ℤ) + z ∧ (v : ℤ) + z ≤ (h : ℤ)) =
          (Finset.range (h + 1 - n)).image (fun w : ℕ => w + n) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hv, h0, hle'⟩
          refine ⟨v - n, ?_, ?_⟩
          · omega
          · omega
        · rintro ⟨w, hw, rfl⟩
          refine ⟨?_, ?_, ?_⟩ <;> omega
      rw [hfilt, Finset.card_image_of_injective _ (fun a b hab => by omega),
        Finset.card_range]
  · rw [ite_eq_right hle]
    have hfilt : (Finset.range (h + 1)).filter
        (fun v : ℕ => 0 ≤ (v : ℤ) + z ∧ (v : ℤ) + z ≤ (h : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v hv
      simp only [Finset.mem_range] at hv
      by_cases hz : 0 ≤ z
      · have hz1 : (Int.natAbs z : ℤ) = z := by
          rw [Int.natCast_natAbs, abs_of_nonneg hz]
        omega
      · have hzneg : z < 0 := lt_of_not_ge hz
        have hz1 : (Int.natAbs z : ℤ) = -z := by
          rw [Int.natCast_natAbs, abs_of_neg hzneg]
        omega
    rw [hfilt, Finset.card_empty]

lemma sum_range_cast_eq (n : ℕ) :
    (∑ m ∈ Finset.range n, (m : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

lemma sum_Icc_abs_int (h : ℕ) :
    (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), |(z : ℝ)|) =
      (h : ℝ) * ((h : ℝ) + 1) := by
  have heven : Function.Even (fun z : ℤ => |(z : ℝ)|) := by
    intro a
    simp
  rw [Finset.sum_Icc_of_even_eq_range heven h]
  -- now sum over range (h+1) of |z| = m
  have hsum : (∑ m ∈ Finset.range (h + 1), |((m : ℤ) : ℝ)|) =
      (∑ m ∈ Finset.range (h + 1), (m : ℝ)) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
  have hsum2 : (∑ m ∈ Finset.range (h + 1), (m : ℝ)) =
      ((h : ℝ) * ((h : ℝ) + 1)) / 2 := by
    rw [sum_range_cast_eq (h + 1)]
    push_cast
    ring
  have h0 : |((0 : ℤ) : ℝ)| = 0 := by norm_num
  have hsum_eq : (∑ m ∈ Finset.range (h + 1), |((m : ℤ) : ℝ)|) =
      ((h : ℝ) * ((h : ℝ) + 1)) / 2 := hsum.trans hsum2
  simp only [hsum_eq, h0]
  ring

lemma sum_Icc_real_weight (h : ℕ) :
    (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        ((1 : ℝ) - |(z : ℝ)| / ((h : ℝ) + 1))) = (h : ℝ) + 1 := by
  have hpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hcard : (Finset.Icc (-(h : ℤ)) (h : ℤ)).card = 2 * h + 1 := by
    rw [Int.card_Icc]
    have hsub : ((h : ℤ) + 1 - (-(h : ℤ))) = ((2 * h + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hsub, Int.toNat_natCast]
  have hstep1 : (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (1 - |(z : ℝ)| / ((h : ℝ) + 1))) =
      (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (1 : ℝ)) -
        (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), |(z : ℝ)| / ((h : ℝ) + 1)) := by
    exact Finset.sum_sub_distrib (s := Finset.Icc (-(h : ℤ)) (h : ℤ))
      (f := fun _ : ℤ => (1 : ℝ))
      (g := fun z : ℤ => |(z : ℝ)| / ((h : ℝ) + 1))
  have hstep2 : (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        |(z : ℝ)| / ((h : ℝ) + 1)) =
      (1 / ((h : ℝ) + 1)) *
        (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), |(z : ℝ)|) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  calc
    (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        ((1 : ℝ) - |(z : ℝ)| / ((h : ℝ) + 1)))
        = (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (1 : ℝ)) -
            (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
              |(z : ℝ)| / ((h : ℝ) + 1)) := hstep1
    _ = (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), (1 : ℝ)) -
            (1 / ((h : ℝ) + 1)) *
              (∑ z ∈ Finset.Icc (-(h : ℤ)) (h : ℤ), |(z : ℝ)|) := by
          rw [hstep2]
    _ = ((2 * h + 1 : ℕ) : ℝ) -
            (1 / ((h : ℝ) + 1)) * ((h : ℝ) * ((h : ℝ) + 1)) := by
          rw [Finset.sum_const, hcard]
          simp [nsmul_eq_mul, sum_Icc_abs_int]
    _ = (h : ℝ) + 1 := by
          push_cast
          field_simp [hpos.ne']
          ring

/-- Difference of two coefficient functions on a subtype. -/
def coeffPairDiff {S : Finset ℕ} (uv : (S → ℕ) × (S → ℕ)) : S → ℤ :=
  fun p => (uv.1 p : ℤ) - (uv.2 p : ℤ)

lemma card_fiber_coeffBox {x : ℝ} {S : Finset ℕ} (d : S → ℤ) :
    (((coeffBoxH x S).product (coeffBoxH x S)).filter
      (fun uv => coeffPairDiff uv = d)).card =
      ∏ p : S, triCard (H x (p : ℕ)) (d p) := by
  classical
  let B : Finset (S → ℕ) := coeffBoxH x S
  let Fiber : Finset ((S → ℕ) × (S → ℕ)) :=
    (B.product B).filter fun uv => coeffPairDiff uv = d
  let ValidV : Finset (S → ℕ) := Fintype.piFinset fun p : S =>
    intTriFinset (H x (p : ℕ)) (d p)
  have hbij : Fiber.card = ValidV.card := by
    refine Finset.card_bij (s := Fiber) (t := ValidV) (fun uv _ => uv.2) ?_ ?_ ?_
    · intro uv huv
      have huv' := Finset.mem_filter.mp huv
      have hprod := Finset.mem_product.mp huv'.1
      dsimp [ValidV]
      rw [Fintype.mem_piFinset]
      intro p
      have h1B : uv.1 ∈ B := hprod.1
      have h2B : uv.2 ∈ B := hprod.2
      dsimp [B, coeffBoxH] at h1B h2B
      rw [Fintype.mem_piFinset] at h1B h2B
      have hp1 := h1B p
      have hp2 := h2B p
      simp only [Finset.mem_range] at hp1 hp2
      have hdiff := congrFun huv'.2 p
      simp only [coeffPairDiff] at hdiff
      have hEq : (uv.2 p : ℤ) + d p = (uv.1 p : ℤ) := by linarith
      rw [intTriFinset, Finset.mem_filter, Finset.mem_range]
      refine ⟨hp2, ?_, ?_⟩
      · rw [hEq]
        exact_mod_cast Nat.zero_le (uv.1 p)
      · rw [hEq]
        exact_mod_cast (Nat.le_of_lt_succ hp1)
    · intro uv huv uv' huv' heq
      have hdiff1 := (Finset.mem_filter.mp huv).2
      have hdiff2 := (Finset.mem_filter.mp huv').2
      apply Prod.ext
      · funext p
        apply Nat.cast_injective (R := ℤ)
        have h3 : uv.2 p = uv'.2 p := congrFun heq p
        have h3z : (uv.2 p : ℤ) = (uv'.2 p : ℤ) := by exact_mod_cast h3
        have h1 := congrFun hdiff1 p
        have h2 := congrFun hdiff2 p
        simp only [coeffPairDiff] at h1 h2
        linarith
      · exact heq
    · intro v hv
      dsimp [ValidV] at hv
      rw [Fintype.mem_piFinset] at hv
      let u : S → ℕ := fun p => ((v p : ℤ) + d p).toNat
      have hu_int : ∀ p : S, (u p : ℤ) = (v p : ℤ) + d p := by
        intro p
        have hp := hv p
        rw [intTriFinset, Finset.mem_filter] at hp
        exact Int.toNat_of_nonneg hp.2.1
      have hu_mem : u ∈ B := by
        dsimp [B, coeffBoxH]
        rw [Fintype.mem_piFinset]
        intro p
        rw [Finset.mem_range]
        have hp := hv p
        rw [intTriFinset, Finset.mem_filter] at hp
        have hle : (v p : ℤ) + d p ≤ (H x (p : ℕ) : ℤ) := hp.2.2
        have hle' : (u p : ℤ) ≤ (H x (p : ℕ) : ℤ) := by
          rw [hu_int p]
          exact hle
        exact Nat.lt_succ_of_le (by exact_mod_cast hle')
      have hv_mem : v ∈ B := by
        dsimp [B, coeffBoxH]
        rw [Fintype.mem_piFinset]
        intro p
        have hp := hv p
        rw [intTriFinset, Finset.mem_filter] at hp
        exact hp.1
      refine ⟨(u, v), ?_, rfl⟩
      show (u, v) ∈ Fiber
      dsimp [Fiber]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩, ?_⟩
      funext p
      simp only [coeffPairDiff]
      have hu := hu_int p
      linarith
  have hValidV_card : ValidV.card = ∏ p : S, triCard (H x (p : ℕ)) (d p) := by
    dsimp [ValidV]
    rw [Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro p hp
    exact card_intTriFinset _ _
  have h : Fiber.card = ∏ p : S, triCard (H x (p : ℕ)) (d p) :=
    hbij.trans hValidV_card
  simpa [Fiber, B] using h

lemma fiber_card_div_V {x : ℝ} {S : Finset ℕ} {d : S → ℤ}
    (hd : ∀ p : S, Int.natAbs (d p) ≤ H x (p : ℕ)) :
    ((((coeffBoxH x S).product (coeffBoxH x S)).filter
      (fun uv => coeffPairDiff uv = d)).card : ℝ) / (V x S : ℝ) =
      ∏ p : S,
        ((1 : ℝ) - |(d p : ℝ)| / ((H x (p : ℕ) : ℝ) + 1)) := by
  classical
  have htri : ∀ p : S, (triCard (H x (p : ℕ)) (d p) : ℝ) =
      ((H x (p : ℕ) : ℝ) + 1) - |(d p : ℝ)| := by
    intro p
    have hle := hd p
    unfold triCard
    rw [ite_eq_left hle]
    have hle' : Int.natAbs (d p) ≤ H x (p : ℕ) + 1 := le_trans hle (Nat.le_succ _)
    rw [Nat.cast_sub hle']
    have habs : ((Int.natAbs (d p) : ℕ) : ℝ) = |(d p : ℝ)| := by
      rw [Nat.cast_natAbs]
      exact Int.cast_abs
    rw [habs]
    push_cast
    ring
  have hV : (V x S : ℝ) = ∏ p : S, ((H x (p : ℕ) : ℝ) + 1) := by
    unfold V
    rw [Nat.cast_prod]
    rw [← Finset.prod_coe_sort S (fun p : ℕ => ((H x p + 1 : ℕ) : ℝ))]
    apply Finset.prod_congr rfl
    intro p hp
    push_cast
    rfl
  rw [card_fiber_coeffBox d, Nat.cast_prod, hV]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [htri p]
  have hpos : ((H x (p : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

/-- The bounded integer difference box on a prime set `S`. -/
def coeffDiffBox (x : ℝ) (S : Finset ℕ) : Finset (S → ℤ) :=
  Fintype.piFinset fun p : S => Finset.Icc (-(H x (p : ℕ) : ℤ)) (H x (p : ℕ) : ℤ)

/-- Reciprocal sum of an integer difference on the subtype `S`. -/
def diffRecip (S : Finset ℕ) (d : S → ℤ) : ℝ :=
  ∑ p : S, (d p : ℝ) / ((p : ℕ) : ℝ)

/-- Real triangular weight of a difference on `S`. -/
def diffWeight (x : ℝ) (S : Finset ℕ) (d : S → ℤ) : ℝ :=
  ∏ p : S, ((1 : ℝ) - |(d p : ℝ)| / ((H x (p : ℕ) : ℝ) + 1))

lemma diffRecip_coeffPairDiff {S : Finset ℕ} (uv : (S → ℕ) × (S → ℕ)) :
    diffRecip S (coeffPairDiff uv) = coeffHSum S uv.1 - coeffHSum S uv.2 := by
  unfold diffRecip coeffHSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  dsimp [coeffPairDiff]
  push_cast
  ring

lemma mem_coeffDiffBox_abs_le {x : ℝ} {S : Finset ℕ} {d : S → ℤ} (hd : d ∈ coeffDiffBox x S) (p : S) :
    |(d p : ℝ)| ≤ (H x (p : ℕ) : ℝ) := by
  rw [coeffDiffBox, Fintype.mem_piFinset] at hd
  have hp := hd p
  rw [Finset.mem_Icc] at hp
  have habs : |(d p : ℤ)| ≤ (H x (p : ℕ) : ℤ) := abs_le.mpr hp
  have hcast : (((|(d p : ℤ)| : ℤ) : ℝ)) = |(d p : ℝ)| := Int.cast_abs
  rw [← hcast]
  exact_mod_cast habs

/-- Extend a difference on the subtype `S` by zero outside `S`. -/
def extendDiff (S : Finset ℕ) (d : S → ℤ) : ℕ → ℤ :=
  fun p => if hp : p ∈ S then d ⟨p, hp⟩ else 0

lemma recipSumInt_extendDiff (S : Finset ℕ) (d : S → ℤ) :
    recipSumInt S (extendDiff S d) = diffRecip S d := by
  classical
  let f : ℕ → ℝ := fun p => if hp : p ∈ S then (d ⟨p, hp⟩ : ℝ) / (p : ℝ) else 0
  have h := Finset.sum_coe_sort S f
  unfold recipSumInt diffRecip
  calc
    (∑ p ∈ S, ((extendDiff S d p : ℤ) : ℝ) / (p : ℝ))
        = ∑ p ∈ S, f p := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [f, extendDiff, hp]
    _ = ∑ p : S, f (p : ℕ) := h.symm
    _ = ∑ p : S, (d p : ℝ) / ((p : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [f, p.2]

lemma diffRecip_sub (S : Finset ℕ) (d d' : S → ℤ) :
    diffRecip S (fun p => d p - d' p) = diffRecip S d - diffRecip S d' := by
  unfold diffRecip
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  push_cast
  ring

lemma extendDiff_sub (S : Finset ℕ) (d d' : S → ℤ) :
    (fun p => extendDiff S d p - extendDiff S d' p) =
      extendDiff S (fun p => d p - d' p) := by
  funext p
  by_cases hp : p ∈ S <;> simp [extendDiff, hp]

lemma suppIn_extend_sub_subset {S J : Finset ℕ} (hJ : J ⊆ S)
    {d d' : S → ℤ}
    (heq : ∀ p : J, d ⟨p.1, hJ p.2⟩ = d' ⟨p.1, hJ p.2⟩) :
    suppIn S (fun p => extendDiff S d p - extendDiff S d' p) ⊆ S \ J := by
  classical
  intro p hp
  rw [suppIn, Finset.mem_filter] at hp
  have hpS : p ∈ S := hp.1
  rw [Finset.mem_sdiff]
  refine ⟨hpS, ?_⟩
  intro hpJ
  apply hp.2
  have h := heq ⟨p, hpJ⟩
  simp only [extendDiff, hpS]
  rw [sub_eq_zero]
  simpa using h

def shortDiffSet (x : ℝ) (S : Finset ℕ) : Finset (S → ℤ) :=
  (coeffDiffBox x S).filter fun d => |diffRecip S d| ≤ eta x

lemma proj_injOn_short {x : ℝ} {S J : Finset ℕ} (hJ : J ⊆ S)
    (hno : NoShortDiff x S) (hD2 : 2 ≤ Dstar x)
    (hcardJ : ((S \ J).card : ℝ) ≤ beta * (S.card : ℝ))
    {d d' : S → ℤ} (hd : d ∈ shortDiffSet x S) (hd' : d' ∈ shortDiffSet x S)
    (heq : ∀ p : J, d ⟨p.1, hJ p.2⟩ = d' ⟨p.1, hJ p.2⟩) : d = d' := by
  classical
  have hdbox : d ∈ coeffDiffBox x S := (Finset.mem_filter.mp hd).1
  have hd'box : d' ∈ coeffDiffBox x S := (Finset.mem_filter.mp hd').1
  have hdshort : |diffRecip S d| ≤ eta x := (Finset.mem_filter.mp hd).2
  have hd'short : |diffRecip S d'| ≤ eta x := (Finset.mem_filter.mp hd').2
  let e : ℕ → ℤ := fun p => extendDiff S d p - extendDiff S d' p
  have hsupp : suppIn S e ⊆ S \ J := suppIn_extend_sub_subset hJ heq
  have hsupp_card : (suppIn S e).card ≤ beta * (S.card : ℝ) := by
    have h1 : ((suppIn S e).card : ℝ) ≤ ((S \ J).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsupp
    exact h1.trans hcardJ
  have hbound : ∀ p ∈ S, |(e p : ℝ)| ≤ Dstar x * (H x p : ℝ) := by
    intro p hpS
    have hdp : |(d ⟨p, hpS⟩ : ℝ)| ≤ (H x p : ℝ) := by
      simpa using mem_coeffDiffBox_abs_le hdbox ⟨p, hpS⟩
    have hd'p : |(d' ⟨p, hpS⟩ : ℝ)| ≤ (H x p : ℝ) := by
      simpa using mem_coeffDiffBox_abs_le hd'box ⟨p, hpS⟩
    have hep : (e p : ℝ) = (d ⟨p, hpS⟩ : ℝ) - (d' ⟨p, hpS⟩ : ℝ) := by
      simp [e, extendDiff, hpS]
    have habs : |(e p : ℝ)| ≤ |(d ⟨p, hpS⟩ : ℝ)| + |(d' ⟨p, hpS⟩ : ℝ)| := by
      rw [hep]
      simpa [sub_eq_add_neg] using
        abs_add_le (d ⟨p, hpS⟩ : ℝ) (-(d' ⟨p, hpS⟩ : ℝ))
    have hHnonneg : (0 : ℝ) ≤ (H x p : ℝ) := Nat.cast_nonneg _
    have hmul : 2 * (H x p : ℝ) ≤ Dstar x * (H x p : ℝ) :=
      mul_le_mul_of_nonneg_right hD2 hHnonneg
    linarith
  have hshort : |recipSumInt S e| ≤ Dstar x * eta x := by
    have he_sum : recipSumInt S e = diffRecip S d - diffRecip S d' := by
      have h1 := recipSumInt_extendDiff S d
      have h2 := recipSumInt_extendDiff S d'
      have hlin : recipSumInt S e =
          recipSumInt S (extendDiff S d) - recipSumInt S (extendDiff S d') := by
        dsimp [e, recipSumInt]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        push_cast
        ring
      rw [hlin, h1, h2]
    rw [he_sum]
    have habs : |diffRecip S d - diffRecip S d'| ≤
        |diffRecip S d| + |diffRecip S d'| := by
      simpa [sub_eq_add_neg] using
        abs_add_le (diffRecip S d) (-(diffRecip S d') : ℝ)
    have h2eta : eta x + eta x ≤ Dstar x * eta x := by
      have hpos : 0 ≤ eta x := le_of_lt (eta_pos x)
      have hmul : 2 * eta x ≤ Dstar x * eta x := mul_le_mul_of_nonneg_right hD2 hpos
      linarith
    calc
      |diffRecip S d - diffRecip S d'|
          ≤ |diffRecip S d| + |diffRecip S d'| := habs
      _ ≤ eta x + eta x := add_le_add hdshort hd'short
      _ ≤ Dstar x * eta x := h2eta
  have hzero := hno e hsupp_card hbound hshort
  funext p
  have hpS : (p : ℕ) ∈ S := p.2
  have hz := hzero (p : ℕ) hpS
  have hsub : d p - d' p = 0 := by
    simpa [e, extendDiff, hpS] using hz
  exact sub_eq_zero.mp hsub

lemma diffWeight_nonneg {x : ℝ} {S : Finset ℕ} {d : S → ℤ} (hd : d ∈ coeffDiffBox x S) :
    0 ≤ diffWeight x S d := by
  unfold diffWeight
  apply Finset.prod_nonneg
  intro p hp
  have hle := mem_coeffDiffBox_abs_le hd p
  have hpos : (0 : ℝ) < (H x (p : ℕ) : ℝ) + 1 := by positivity
  have hdiv_nonneg : 0 ≤ |(d p : ℝ)| / ((H x (p : ℕ) : ℝ) + 1) := by positivity
  have hdiv_le1 : |(d p : ℝ)| / ((H x (p : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  linarith

lemma diffWeight_le_subset {x : ℝ} {S J : Finset ℕ} (hJ : J ⊆ S) {d : S → ℤ}
    (hd : d ∈ coeffDiffBox x S) :
    diffWeight x S d ≤
      ∏ p : J, ((1 : ℝ) - |(d ⟨p.1, hJ p.2⟩ : ℝ)| / ((H x (p : ℕ) : ℝ) + 1)) := by
  classical
  let w : S → ℝ := fun q =>
    (1 : ℝ) - |(d q : ℝ)| / ((H x (q : ℕ) : ℝ) + 1)
  let T : Finset S := Finset.univ.filter fun q : S => (q : ℕ) ∈ J
  have hJprod : (∏ p : J, w ⟨p.1, hJ p.2⟩) = ∏ q ∈ T, w q := by
    dsimp [T]
    refine Finset.prod_bij (s := (Finset.univ : Finset J))
      (t := Finset.univ.filter fun q : S => (q : ℕ) ∈ J)
      (f := fun p : J => w ⟨p.1, hJ p.2⟩) (g := w)
      (fun p hp => (⟨p.1, hJ p.2⟩ : S)) ?_ ?_ ?_ ?_
    · intro p hp
      simp
    · intro p hp p' hp' heq
      apply Subtype.ext
      exact congrArg (fun q : S => (q : ℕ)) heq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨⟨q.1, hq⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      rfl
    · intro p hp
      rfl
  have hnonneg : ∀ q ∈ (Finset.univ : Finset S), 0 ≤ w q := by
    intro q hq
    have hle := mem_coeffDiffBox_abs_le hd q
    have hpos : (0 : ℝ) < (H x (q : ℕ) : ℝ) + 1 := by positivity
    have hdiv_nonneg : 0 ≤ |(d q : ℝ)| / ((H x (q : ℕ) : ℝ) + 1) := by positivity
    have hdiv_le1 : |(d q : ℝ)| / ((H x (q : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      linarith
    dsimp [w]
    linarith
  have hle1 : ∀ q ∈ (Finset.univ : Finset S), q ∉ T → w q ≤ 1 := by
    intro q hq hqT
    have hdiv_nonneg : 0 ≤ |(d q : ℝ)| / ((H x (q : ℕ) : ℝ) + 1) := by positivity
    dsimp [w]
    linarith
  have hle := Finset.prod_le_prod_of_subset_of_le_one₀ (s := T)
    (t := (Finset.univ : Finset S)) (f := w) (Finset.subset_univ T) hnonneg hle1
  have hgoal : diffWeight x S d ≤ ∏ p : J, w ⟨p.1, hJ p.2⟩ := by
    calc
      diffWeight x S d = ∏ q : S, w q := rfl
      _ = ∏ q ∈ (Finset.univ : Finset S), w q := by simp
      _ ≤ ∏ q ∈ T, w q := hle
      _ = ∏ p : J, w ⟨p.1, hJ p.2⟩ := hJprod.symm
  simpa [w] using hgoal

lemma sum_coeffDiffBox_prod_weight {x : ℝ} {J : Finset ℕ} :
    (∑ d ∈ coeffDiffBox x J,
        ∏ p : J, ((1 : ℝ) - |(d p : ℝ)| / ((H x (p : ℕ) : ℝ) + 1))) =
      ∏ p : J, ((H x (p : ℕ) : ℝ) + 1) := by
  classical
  rw [coeffDiffBox]
  calc
    (∑ d ∈ Fintype.piFinset (fun p : J =>
          Finset.Icc (-(H x (p : ℕ) : ℤ)) (H x (p : ℕ) : ℤ)),
        ∏ p : J, ((1 : ℝ) - |(d p : ℝ)| / ((H x (p : ℕ) : ℝ) + 1)))
        = ∏ p : J, (∑ z ∈ Finset.Icc (-(H x (p : ℕ) : ℤ)) (H x (p : ℕ) : ℤ),
            ((1 : ℝ) - |(z : ℝ)| / ((H x (p : ℕ) : ℝ) + 1))) := by
          exact (Finset.prod_univ_sum
            (fun p : J => Finset.Icc (-(H x (p : ℕ) : ℤ)) (H x (p : ℕ) : ℤ))
            (fun (p : J) (z : ℤ) =>
              ((1 : ℝ) - |(z : ℝ)| / ((H x (p : ℕ) : ℝ) + 1)))).symm
    _ = ∏ p : J, ((H x (p : ℕ) : ℝ) + 1) := by
          apply Finset.prod_congr rfl
          intro p hp
          exact sum_Icc_real_weight (H x (p : ℕ))

lemma wholeBoxRate_le_prod_of_noShortDiff {x : ℝ} {S J : Finset ℕ}
    (hJ : J ⊆ S) (hno : NoShortDiff x S)
    (hcardJ : ((S \ J).card : ℝ) ≤ beta * (S.card : ℝ))
    (hD2 : 2 ≤ Dstar x) :
    WholeBoxRate x S ≤ ∏ p ∈ J, ((H x p : ℝ) + 1) := by
  classical
  let B : Finset (S → ℕ) := coeffBoxH x S
  let Pairs : Finset ((S → ℕ) × (S → ℕ)) :=
    (B.product B).filter fun uv => |coeffHSum S uv.1 - coeffHSum S uv.2| ≤ eta x
  let Short : Finset (S → ℤ) := shortDiffSet x S
  let Fiber : (S → ℤ) → Finset ((S → ℕ) × (S → ℕ)) := fun d =>
    (B.product B).filter fun uv => coeffPairDiff uv = d
  have hWhole : WholeBoxRate x S = (Pairs.card : ℝ) / (V x S : ℝ) := by
    dsimp [WholeBoxRate, Pairs, B, coeffBoxH]
  have hcover : Pairs ⊆ Short.biUnion Fiber := by
    intro uv huv
    rw [Finset.mem_filter] at huv
    refine Finset.mem_biUnion.mpr ⟨coeffPairDiff uv, ?_, ?_⟩
    · show coeffPairDiff uv ∈ Short
      dsimp [Short]
      rw [shortDiffSet, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [coeffDiffBox, Fintype.mem_piFinset]
        intro p
        rw [Finset.mem_Icc]
        have hprod := Finset.mem_product.mp huv.1
        have h1B : uv.1 ∈ B := hprod.1
        have h2B : uv.2 ∈ B := hprod.2
        dsimp [B, coeffBoxH] at h1B h2B
        rw [Fintype.mem_piFinset] at h1B h2B
        have h1p : uv.1 p ∈ Finset.range (H x (p : ℕ) + 1) := h1B p
        have h2p : uv.2 p ∈ Finset.range (H x (p : ℕ) + 1) := h2B p
        rw [Finset.mem_range] at h1p h2p
        have h1_0 : (0 : ℤ) ≤ (uv.1 p : ℤ) := by exact_mod_cast Nat.zero_le _
        have h1_H : (uv.1 p : ℤ) ≤ (H x (p : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_of_lt_succ h1p
        have h2_0 : (0 : ℤ) ≤ (uv.2 p : ℤ) := by exact_mod_cast Nat.zero_le _
        have h2_H : (uv.2 p : ℤ) ≤ (H x (p : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_of_lt_succ h2p
        dsimp [coeffPairDiff]
        constructor <;> omega
      · rw [diffRecip_coeffPairDiff]
        exact huv.2
    · show uv ∈ Fiber (coeffPairDiff uv)
      dsimp [Fiber]
      exact Finset.mem_filter.mpr ⟨huv.1, rfl⟩
  have hcard_bound : (Pairs.card : ℝ) ≤
      ∑ d ∈ Short, ((Fiber d).card : ℝ) := by
    have hnat : Pairs.card ≤ (Short.biUnion Fiber).card :=
      Finset.card_le_card hcover
    have hnat2 : (Short.biUnion Fiber).card ≤ ∑ d ∈ Short, (Fiber d).card :=
      Finset.card_biUnion_le
    exact_mod_cast hnat.trans hnat2
  have hVpos : (0 : ℝ) < (V x S : ℝ) := by
    exact_mod_cast V_pos x S
  have hstep1 : (Pairs.card : ℝ) / (V x S : ℝ) ≤
      (∑ d ∈ Short, ((Fiber d).card : ℝ)) / (V x S : ℝ) :=
    div_le_div_of_nonneg_right hcard_bound (le_of_lt hVpos)
  have hsum_div : (∑ d ∈ Short, ((Fiber d).card : ℝ)) / (V x S : ℝ) =
      ∑ d ∈ Short, diffWeight x S d := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' : d ∈ shortDiffSet x S := by simpa [Short] using hd
    have hdbox : d ∈ coeffDiffBox x S := (Finset.mem_filter.mp hd').1
    have hnat : ∀ p : S, Int.natAbs (d p) ≤ H x (p : ℕ) := by
      intro p
      have hle := mem_coeffDiffBox_abs_le hdbox p
      have hle' : ((Int.natAbs (d p) : ℕ) : ℝ) ≤ (H x (p : ℕ) : ℝ) := by
        rw [show ((Int.natAbs (d p) : ℕ) : ℝ) = |(d p : ℝ)| from by
          rw [Nat.cast_natAbs]
          exact Int.cast_abs]
        exact hle
      exact_mod_cast hle'
    have hf := fiber_card_div_V (x := x) (S := S) (d := d) hnat
    simpa [Fiber, B, diffWeight] using hf
  have hsum_weight_le : (∑ d ∈ Short, diffWeight x S d) ≤
      ∏ p : J, ((H x (p : ℕ) : ℝ) + 1) := by
    let proj : (S → ℤ) → (J → ℤ) := fun d p => d ⟨p.1, hJ p.2⟩
    have hterm : ∀ d ∈ Short, diffWeight x S d ≤ diffWeight x J (proj d) := by
      intro d hd
      have hd' : d ∈ shortDiffSet x S := by simpa [Short] using hd
      have hdbox : d ∈ coeffDiffBox x S := (Finset.mem_filter.mp hd').1
      have h := diffWeight_le_subset (x := x) (S := S) (J := J) hJ hdbox
      simpa [diffWeight, proj] using h
    have hinj : ∀ d ∈ Short, ∀ d' ∈ Short, proj d = proj d' → d = d' := by
      intro d hd d' hd' heq
      have hds : d ∈ shortDiffSet x S := by simpa [Short] using hd
      have hds' : d' ∈ shortDiffSet x S := by simpa [Short] using hd'
      exact proj_injOn_short hJ hno hD2 hcardJ hds hds'
        (fun p => congrFun heq p)
    have hproj_subset : Short.image proj ⊆ coeffDiffBox x J := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      have hd' : d ∈ shortDiffSet x S := by simpa [Short] using hd
      have hdbox : d ∈ coeffDiffBox x S := (Finset.mem_filter.mp hd').1
      rw [coeffDiffBox, Fintype.mem_piFinset] at hdbox ⊢
      intro p
      have hmem := hdbox ⟨p.1, hJ p.2⟩
      simpa [proj] using hmem
    have hsum_img_eq : (∑ d ∈ Short, diffWeight x J (proj d)) =
        ∑ e ∈ Short.image proj, diffWeight x J e := by
      exact (Finset.sum_image (s := Short)
        (f := fun e => diffWeight x J e) (g := proj)
        (fun a ha b hb hab => hinj a ha b hb hab)).symm
    have hsum_le_all : (∑ e ∈ Short.image proj, diffWeight x J e) ≤
        ∑ e ∈ coeffDiffBox x J, diffWeight x J e := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hproj_subset
      intro e he henot
      exact diffWeight_nonneg he
    calc
      (∑ d ∈ Short, diffWeight x S d)
          ≤ ∑ d ∈ Short, diffWeight x J (proj d) := Finset.sum_le_sum hterm
      _ = ∑ e ∈ Short.image proj, diffWeight x J e := hsum_img_eq
      _ ≤ ∑ e ∈ coeffDiffBox x J, diffWeight x J e := hsum_le_all
      _ = ∏ p : J, ((H x (p : ℕ) : ℝ) + 1) := sum_coeffDiffBox_prod_weight
  have hprod_eq : (∏ p : J, ((H x (p : ℕ) : ℝ) + 1)) =
      ∏ p ∈ J, ((H x p : ℝ) + 1) :=
    Finset.prod_coe_sort J (fun p : ℕ => ((H x p : ℝ) + 1))
  calc
    WholeBoxRate x S ≤ (∑ d ∈ Short, ((Fiber d).card : ℝ)) / (V x S : ℝ) := by
      rw [hWhole]
      exact hstep1
    _ = ∑ d ∈ Short, diffWeight x S d := hsum_div
    _ ≤ ∏ p : J, ((H x (p : ℕ) : ℝ) + 1) := hsum_weight_le
    _ = ∏ p ∈ J, ((H x p : ℝ) + 1) := hprod_eq

end

end P312III
