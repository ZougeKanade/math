module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators

/-! Counting short integral combinations of sampled residue vectors (§5.1). -/

@[expose] public section

namespace P312

open Finset

/-- Integer combinations whose sampled coordinates stay strictly between
the two half-modulus endpoints. Repeated moduli are allowed. -/
def NoWrap {d : ℕ} {κ : Type} (p : κ → ℕ) (r : Fin d → κ → ℤ)
    (b : Fin d → ℤ) : Prop :=
  ∀ j, 2 * |∑ i, b i * r i j| < (p j : ℤ)

private theorem small_multiple {p : ℕ} {a : ℤ} (hd : (p : ℤ) ∣ a)
    (ha : |a| < (p : ℤ)) : a = 0 := by
  by_contra hn
  have h := Int.natAbs_le_of_dvd_ne_zero hd hn
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs] at h
  exact ha.not_ge ((le_abs_self _).trans h)

/-- A collision of integer labels forces equality of the coefficient tuples. -/
theorem nowrap_injective {d : ℕ} {κ : Type} {p : κ → ℕ}
    {r : Fin d → κ → ℤ} {t : Fin d → ℤ}
    (hr : ∀ i j, (p j : ℤ) ∣ t i - r i j)
    (hi : LinearIndependent ℝ (fun i j => (r i j : ℝ))) :
    Set.InjOn (fun b : Fin d → ℤ => ∑ i, b i * t i) {b | NoWrap p r b} := by
  intro b hb c hc he
  change NoWrap p r b at hb
  change NoWrap p r c at hc
  change ∑ i, b i * t i = ∑ i, c i * t i at he
  have hdiv (v : Fin d → ℤ) (j : κ) :
      (p j : ℤ) ∣ (∑ i, v i * t i) - ∑ i, v i * r i j := by
    rw [← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (hr i j) _
  have hcoord (j : κ) : ∑ i, b i * r i j = ∑ i, c i * r i j := by
    apply sub_eq_zero.mp
    apply small_multiple (p := p j)
    · have hd := dvd_sub (hdiv c j) (hdiv b j)
      rw [he, sub_sub_sub_cancel_left] at hd
      exact hd
    · linarith [hb j, hc j, abs_sub (∑ i, b i * r i j) (∑ i, c i * r i j)]
  have hv : (∑ i, (b i : ℝ) • (fun j => (r i j : ℝ))) =
      ∑ i, (c i : ℝ) • (fun j => (r i j : ℝ)) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_apply]
    change ∑ i, (b i : ℝ) * (r i j : ℝ) = ∑ i, (c i : ℝ) * (r i j : ℝ)
    exact_mod_cast hcoord j
  funext i
  exact_mod_cast hi.eq_coords_of_eq hv i

/-- Upper bound on the number of short combinations of independent sampled vectors. -/
theorem nowrap_card_le {d M T : ℕ} {κ : Type} {p : κ → ℕ}
    {r : Fin d → κ → ℤ} {t : Fin d → ℤ}
    (hr : ∀ i j, (p j : ℤ) ∣ t i - r i j)
    (ht : ∀ i, |t i| ≤ (T : ℤ))
    (hi : LinearIndependent ℝ (fun i j => (r i j : ℝ)))
    (B : Finset (Fin d → ℤ))
    (hb : ∀ b ∈ B, NoWrap p r b ∧ ∀ i, |b i| ≤ (M : ℤ)) :
    B.card ≤ 2 * (d * (M * T)) + 1 := by
  let D : ℤ := (d : ℤ) * (M * (T : ℤ))
  have hD : D = ((d * (M * T) : ℕ) : ℤ) := by simp [D]
  have hsub : Set.MapsTo (fun b : Fin d → ℤ => ∑ i, b i * t i)
      (B : Set _) (Icc (-D) D : Finset ℤ) := by
    intro b h
    apply mem_Icc.mpr
    apply abs_le.mp
    calc
      _ ≤ ∑ i, |b i * t i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (M : ℤ) * T := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul ((hb b h).2 i) (ht i) (abs_nonneg _) (Int.natCast_nonneg _)
      _ = D := by simp [D]
  have hc := card_le_card_of_injOn _ hsub
    ((nowrap_injective hr hi).mono (fun b h => (hb b h).1))
  rw [Int.card_Icc, hD] at hc
  omega

/-- Deterministic rank criterion. A separate counting estimate supplies the
many short combinations for every choice of d labels. -/
theorem sampled_dim_lt {α κ : Type} [Finite α] {d M T : ℕ}
    {p : κ → ℕ} {r : α → κ → ℤ} {t : α → ℤ}
    (hr : ∀ i j, (p j : ℤ) ∣ t i - r i j)
    (ht : ∀ i, |t i| ≤ (T : ℤ))
    (hmany : ∀ f : Fin d → α, ∃ B : Finset (Fin d → ℤ),
      2 * (d * (M * T)) + 1 < B.card ∧
      ∀ b ∈ B, NoWrap p (r ∘ f) b ∧ ∀ i, |b i| ≤ (M : ℤ)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i j => (r i j : ℝ)))) < d := by
  classical
  obtain ⟨β, g, hg, hspan, hi⟩ := exists_linearIndependent' ℝ (fun i j => (r i j : ℝ))
  let : Finite β := Finite.of_injective g hg
  let := Fintype.ofFinite β
  rw [← hspan, finrank_span_eq_card hi]
  apply lt_of_not_ge
  intro h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card β by simpa using h)
  obtain ⟨B, hB, hb⟩ := hmany (g ∘ e)
  exact hB.not_ge (nowrap_card_le (fun i => hr (g (e i))) (fun i => ht (g (e i)))
    (hi.comp e e.injective) B hb)

/-! A fourth-moment argument suffices in both parameter ranges. It uses the
symmetry of the integer coefficient box and requires no probability library. -/

private theorem moment_step {ι : Type} (B : Finset ι) (X Y : ι → ℝ)
    (flip : ι → ι) (hf : ∀ b ∈ B, flip b ∈ B)
    (hi : ∀ b ∈ B, flip (flip b) = b)
    (hx : ∀ b ∈ B, X (flip b) = X b)
    (hy : ∀ b ∈ B, Y (flip b) = -Y b)
    {C : ℝ} (hY : ∀ b ∈ B, |Y b| ≤ C) :
    (∑ b ∈ B, (Y b + X b)^2) ≤ (∑ b ∈ B, (X b)^2) + B.card * C^2 ∧
    (∑ b ∈ B, (Y b + X b)^4) ≤ (∑ b ∈ B, (X b)^4) +
      6 * C^2 * (∑ b ∈ B, (X b)^2) + B.card * C^4 := by
  have symm (n : ℕ) : (∑ b ∈ B, (Y b + X b)^n) = ∑ b ∈ B, (-Y b + X b)^n := by
    apply sum_nbij' flip flip hf hf hi hi
    intro b hb
    rw [hx b hb, hy b hb, neg_neg]
  have sq (b : ι) (hb : b ∈ B) : Y b ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hY b hb) _
  constructor
  · have h := sum_le_sum (s := B) (fun b hb =>
      show (Y b + X b)^2 + (-Y b + X b)^2 ≤ 2 * ((X b)^2 + C^2) by
        linarith only [sq b hb])
    rw [sum_add_distrib, ← symm, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at h
    linarith only [h]
  · have h := sum_le_sum (s := B) (fun b hb =>
      show (Y b + X b)^4 + (-Y b + X b)^4 ≤
        2 * ((X b)^4 + 6 * C^2 * (X b)^2 + C^4) by
        have h2 := mul_le_mul_of_nonneg_right (sq b hb) (sq_nonneg (X b))
        have h4 := pow_le_pow_left₀ (sq_nonneg _) (sq b hb) 2
        linarith only [h2, h4])
    rw [sum_add_distrib, ← symm, ← mul_sum, sum_add_distrib, sum_add_distrib,
      ← mul_sum, sum_const, nsmul_eq_mul] at h
    linarith only [h]

/-- All integral coefficient tuples in the symmetric box. -/
def coeffBox (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(M : ℤ)) (M : ℤ)

theorem coeffBox_mem {d M : ℕ} {b : Fin d → ℤ} :
    b ∈ coeffBox d M ↔ ∀ i, |b i| ≤ (M : ℤ) := by
  simp only [coeffBox, Fintype.mem_piFinset, mem_Icc, abs_le]

theorem coeffBox_card (d M : ℕ) : (coeffBox d M).card = (2 * M + 1)^d := by
  rw [coeffBox, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

/-- Second and fourth moments over the full coefficient box, for a partial
sum on any subset of the d indices. -/
theorem box_moments {d M : ℕ} (r : Fin d → ℝ) {H : ℝ}
    (hr : ∀ i, |r i| ≤ H) (s : Finset (Fin d)) :
    let B := coeffBox d M
    let C := (M : ℝ) * H
    (∑ b ∈ B, (∑ i ∈ s, (b i : ℝ) * r i)^2) ≤ B.card * (s.card : ℝ) * C^2 ∧
    (∑ b ∈ B, (∑ i ∈ s, (b i : ℝ) * r i)^4) ≤
      3 * B.card * (s.card : ℝ)^2 * C^4 := by
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let F : (Fin d → ℤ) → Fin d → ℤ := fun b j => if j = i then -b j else b j
    let X := fun b : Fin d → ℤ => ∑ j ∈ s, (b j : ℝ) * r j
    let Y := fun b : Fin d → ℤ => (b i : ℝ) * r i
    have hf : ∀ b ∈ coeffBox d M, F b ∈ coeffBox d M := by
      intro b hb
      apply coeffBox_mem.mpr
      intro j
      dsimp [F]
      split <;> simpa using coeffBox_mem.mp hb j
    have hinv : ∀ b ∈ coeffBox d M, F (F b) = b := by
      intro b _ 
      funext j
      by_cases h : j = i <;> simp [F, h]
    have hx : ∀ b ∈ coeffBox d M, X (F b) = X b := by
      intro b _
      apply sum_congr rfl
      intro j hj
      have h : j ≠ i := fun he => hi (he ▸ hj)
      simp [F, h]
    have hy : ∀ b ∈ coeffBox d M, Y (F b) = -Y b := by
      simp [F, Y]
    have hY : ∀ b ∈ coeffBox d M, |Y b| ≤ (M : ℝ) * H := by
      intro b hb
      rw [show Y b = (b i : ℝ) * r i from rfl, abs_mul]
      exact mul_le_mul (by exact_mod_cast coeffBox_mem.mp hb i) (hr i)
        (abs_nonneg _) (Nat.cast_nonneg _)
    obtain ⟨h2, h4⟩ := moment_step _ X Y F hf hinv hx hy hY
    dsimp [X, Y] at h2 h4
    simp only [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    refine ⟨h2.trans ?_, h4.trans ?_⟩
    · linarith only [ih.1]
    · have h := mul_le_mul_of_nonneg_left ih.1 (sq_nonneg ((M : ℝ) * H))
      have h' : 0 ≤ ((coeffBox d M).card : ℝ) * ((M : ℝ) * H)^4 := by positivity
      linarith only [ih.2, h, h']

/-- Under a fourth-moment inequality, fewer than half the tuples wrap at
any sampled coordinate. -/
theorem many_nowrap {d M : ℕ} {κ : Type} [Fintype κ] (p : κ → ℕ)
    (r : Fin d → κ → ℤ) {P H : ℝ} (hp : ∀ j, P ≤ (p j : ℝ))
    (hp0 : 0 < P) (hr : ∀ i j, |(r i j : ℝ)| ≤ H)
    (hsmall : 96 * Fintype.card κ * (d : ℝ)^2 * ((M : ℝ) * H)^4 < P^4) :
    ∃ B : Finset (Fin d → ℤ), (2 * M + 1)^d < 2 * B.card ∧
      ∀ b ∈ B, NoWrap p r b ∧ ∀ i, |b i| ≤ (M : ℤ) := by
  classical
  let A := coeffBox d M
  let W := A.filter fun b => ¬NoWrap p r b
  let X := fun (b : Fin d → ℤ) (j : κ) => ∑ i, (b i : ℝ) * (r i j : ℝ)
  have hw (b : Fin d → ℤ) (hb : b ∈ W) : P^4 ≤ ∑ j, 16 * X b j ^ 4 := by
    have hn := (mem_filter.mp hb).2
    unfold NoWrap at hn
    simp only [not_forall, not_lt] at hn
    obtain ⟨j, hj⟩ := hn
    have hle : P ≤ 2 * |X b j| := (hp j).trans (by unfold X; exact_mod_cast hj)
    refine le_trans ?_ (single_le_sum
      (f := fun j => 16 * X b j ^ 4) (fun _ _ => by positivity) (mem_univ j))
    have h := pow_le_pow_left₀ hp0.le hle 4
    rw [mul_pow, Even.pow_abs (by decide : Even 4)] at h
    norm_num at h
    exact h
  have hsum : (W.card : ℝ) * P^4 ≤
      (Fintype.card κ : ℝ) * (16 * (3 * A.card * (d : ℝ)^2 * ((M : ℝ) * H)^4)) := by
    calc
      _ = ∑ _b ∈ W, P^4 := by simp
      _ ≤ ∑ b ∈ W, ∑ j, 16 * X b j ^ 4 := sum_le_sum hw
      _ ≤ ∑ b ∈ A, ∑ j, 16 * X b j ^ 4 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = ∑ j, 16 * ∑ b ∈ A, X b j ^ 4 := by rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ _j : κ, 16 * (3 * A.card * (d : ℝ)^2 * ((M : ℝ) * H)^4) := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by norm_num)
        simpa only [X, A, card_univ, Fintype.card_fin] using
          (box_moments (M := M) (fun i => (r i j : ℝ)) (fun i => hr i j) univ).2
      _ = _ := by simp
  have ha : 0 < (A.card : ℝ) := by
    rw [show A = coeffBox d M from rfl, coeffBox_card]
    positivity
  have hlt : 2 * W.card < A.card := by
    have h : (2 : ℝ) * W.card < A.card := by
      apply lt_of_mul_lt_mul_right _ (pow_nonneg hp0.le 4)
      linarith only [hsum, mul_lt_mul_of_pos_left hsmall ha]
    exact_mod_cast h
  refine ⟨A.filter (NoWrap p r), ?_, ?_⟩
  · rw [← coeffBox_card]
    have hsplit := card_filter_add_card_filter_not (s := A) (NoWrap p r)
    change A.card < 2 * (A.filter (NoWrap p r)).card
    unfold W at hlt
    omega
  · intro b hb
    exact ⟨(mem_filter.mp hb).2, coeffBox_mem.mp (mem_filter.mp hb).1⟩

/-- Quantitative dimension estimate with only scalar inequalities as side
conditions. No probabilistic or independence hypothesis is required. -/
theorem residue_dimension {α κ : Type} [Finite α] [Fintype κ] {d M T : ℕ}
    {p : κ → ℕ} {r : α → κ → ℤ} {t : α → ℤ}
    (hr : ∀ i j, (p j : ℤ) ∣ t i - r i j)
    (ht : ∀ i, |t i| ≤ (T : ℤ))
    {P H : ℝ} (hp : ∀ j, P ≤ (p j : ℝ)) (hp0 : 0 < P)
    (hb : ∀ i j, |(r i j : ℝ)| ≤ H)
    (hsmall : 96 * Fintype.card κ * (d : ℝ)^2 * ((M : ℝ) * H)^4 < P^4)
    (hlarge : 2 * (2 * (d * (M * T)) + 1) ≤ (2 * M + 1)^d) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i j => (r i j : ℝ)))) < d := by
  apply sampled_dim_lt (M := M) hr ht
  intro f
  obtain ⟨B, hB, hb'⟩ := many_nowrap p (r ∘ f) hp hp0 (fun i => hb (f i)) hsmall
  exact ⟨B, by omega, hb'⟩

end P312
