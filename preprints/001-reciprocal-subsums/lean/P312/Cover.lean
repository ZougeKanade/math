module

public import P312.Interval
public import P312.FourierDef
public import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Ring

/-!
# One-scale covering from the Fourier criterion

We normalize a block at each chosen denominator. A frequency contributing
more than `exp (-4*x)` forces at least half the denominators to have multiples
in one short interval.
-/

@[expose] public section

namespace P312

open scoped Classical Real

/-- A pointwise consequence useful also when the block sizes vary. -/
theorem frequency_of_integral {x D : ℝ} (hx : 0 < x) (hD : 0 < D)
    (hDx : D ≤ Real.exp x) (f : ℝ → ℝ)
    (hf : 1 ≤ ∫ t in D..Real.exp (3*x), f t) :
    ∃ t : ℝ, D ≤ t ∧ t ≤ Real.exp (3*x) ∧ Real.exp (-4*x) < ‖f t‖ := by
  have hle : D ≤ Real.exp (3*x) := hDx.trans (Real.exp_le_exp.mpr (by linarith))
  by_contra! hn
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := D) (b := Real.exp (3*x)) (f := f) (C := Real.exp (-4*x)) (by
      intro t ht
      rw [Set.uIoc_of_le hle] at ht
      exact hn t ht.1.le ht.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hu
  have h := (hf.trans (le_abs_self _)).trans hu
  have he : Real.exp (-4*x) * Real.exp (3*x) < 1 := by
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  nlinarith [mul_pos (Real.exp_pos (-4*x)) hD]

private theorem reserve {s : Multiset ℕ} (E : Finset ℕ) (r : ℕ → ℕ)
    (h : ∀ n ∈ E, r n ≤ s.count n) :
    (∑ n ∈ E, Multiset.replicate (r n) n) ≤ s := by
  apply Multiset.le_iff_count.mpr
  intro p
  change Multiset.count p (E.val.map (fun n => Multiset.replicate (r n) n)).sum ≤ _
  rw [Multiset.count_sum]
  change (∑ n ∈ E, Multiset.count p (Multiset.replicate (r n) n)) ≤ _
  by_cases hp : p ∈ E
  · simpa [Multiset.count_replicate, hp] using h p hp
  · simp [Multiset.count_replicate, hp]

private theorem size_bounds {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 2*D ≤ (n : ℝ)) :
    (n : ℝ) ≤ 2*D*(⌊(n : ℝ)/D⌋₊ : ℝ) ∧
    1/(2*D) ≤ (⌊(n : ℝ)/D⌋₊ : ℝ) / n ∧ (⌊(n : ℝ)/D⌋₊ : ℝ) / n ≤ 1/D := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hlo := Nat.lt_floor_add_one ((n : ℝ)/D)
  have hup := Nat.floor_le (show 0 ≤ (n : ℝ)/D by positivity)
  have hlo' := (div_lt_iff₀ hD).mp hlo
  have hup' := (le_div_iff₀ hD).mp hup
  refine ⟨by linarith,(div_le_div_iff₀ (by positivity) hn0).mpr (by linarith),
    (div_le_div_iff₀ hn0 hD).mpr (by linarith)⟩

private theorem data_exists {s : Multiset ℕ} {E : Finset ℕ} {D : ℝ}
    (hD : 0 < D) (hT : 8*D ≤ (E.card : ℝ))
    (hn : ∀ n ∈ E, 2*D ≤ (n : ℝ) ∧ ⌊(n : ℝ)/D⌋₊ ≤ s.count n) :
    ∃ θ : ℝ, 2*D ≤ θ*(E.card : ℝ) ∧
      BlockData E id (fun n => ⌊(n : ℝ)/D⌋₊) (fun _ => θ) s D := by
  let v := fun n : ℕ => (⌊(n : ℝ)/D⌋₊ : ℝ) / n
  let S := ∑ n ∈ E, v n
  have hv : ∀ n ∈ E, 1/(2*D) ≤ v n ∧ v n ≤ 1/D :=
    fun n hm => (size_bounds hD (hn n hm).1).2
  have hlo : (E.card : ℝ) * (1/(2*D)) ≤ S := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun n hm => (hv n hm).1
  have hup : S ≤ (E.card : ℝ) * (1/D) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun n hm => (hv n hm).2
  have hS : 4 ≤ S := by
    refine le_trans ?_ hlo
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have hS0 : 0 < S := by linarith
  let θ := 2/S
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hθ1 : θ ≤ 1 := (div_le_iff₀ hS0).mpr (by linarith)
  have hmean : (∑ n ∈ E, θ*v n) = 2 := by
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hS0.ne'
  have hmass : 2*D ≤ θ*(E.card : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hup hθ
    rw [show θ*S = 2 from div_mul_cancel₀ _ hS0.ne', ← mul_assoc, ← mul_div_assoc,
      le_div_iff₀ hD] at h
    linarith
  refine ⟨θ,hmass,reserve E _ (fun n hm => (hn n hm).2),?_,fun _ _ => ⟨hθ,hθ1⟩,
    fun n hm => (hv n hm).2,hmean,?_⟩
  · intro n hm
    have h : (0 : ℝ) < n := by linarith [(hn n hm).1]
    change 0 < n
    exact_mod_cast h
  · change 1/(32*D) ≤ ∑ n ∈ E, θ * v n ^ 2
    calc
      _ ≤ (∑ n ∈ E, θ*v n) * (1/(2*D)) := by
        rw [hmean]
        field_simp
        linarith
      _ ≤ _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun n hm => ?_
        have h := (hv n hm).1
        have hv0 : 0 ≤ v n := le_trans (by positivity) h
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left h (mul_nonneg hθ hv0)

private theorem far_of_miss {s : Multiset ℕ} {n : ℕ} (hn : n ∈ s)
    {u δ : ℝ} (hu : 1 ≤ u-δ)
    (hm : n ∉ (intervalPart s (u-δ) (u+δ)).toFinset) :
    ∀ k : ℤ, δ ≤ |u - k*(n : ℝ)| := by
  intro k
  by_contra! h
  obtain ⟨hlo,hhi⟩ := abs_lt.mp h
  have hk : 0 ≤ k := by
    by_contra! hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
    linarith [mul_nonpos_of_nonpos_of_nonneg hk'.le (Nat.cast_nonneg (α := ℝ) n)]
  apply hm
  unfold intervalPart
  refine Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hn,k.toNat*n,?_,?_,dvd_mul_left _ _⟩)
  · rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hk]
    linarith
  · rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hk]
    linarith

private theorem cover_at {x D t δ θ : ℝ} {s : Multiset ℕ} {E : Finset ℕ}
    (hD : 0 < D) (hδ : 0 ≤ δ) (hδD : δ ≤ D) (hδ2 : δ^2 = 1024*x*D)
    (ha : 1 ≤ t / (2*π) - δ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hT : 2*D ≤ θ*(E.card : ℝ))
    (hn : ∀ n ∈ E, n ∈ s ∧ 2*D ≤ (n : ℝ))
    (hf : Real.exp (-4*x) <
      ‖∏ n ∈ E, blockChar θ ⌊(n : ℝ)/D⌋₊ (t/n)‖) :
    (E.card : ℝ) ≤
      2*((intervalPart s (t/(2*π)-δ) (t/(2*π)+δ)).toFinset.card : ℝ) := by
  let J := (intervalPart s (t/(2*π)-δ) (t/(2*π)+δ)).toFinset
  let F := E.filter (fun n => n ∉ J)
  let c := θ * (δ/D)^2 / 128
  have hprod :
      ‖∏ n ∈ E, blockChar θ ⌊(n : ℝ)/D⌋₊ (t/n)‖ ≤ Real.exp ((F.card : ℝ)*(-c)) := by
    rw [norm_prod]
    calc
      _ ≤ ∏ n ∈ E, Real.exp (if n ∉ J then -c else 0) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
        intro n hm
        obtain ⟨hns,hnD⟩ := hn n hm
        have hn0 : (0 : ℝ) < n := by linarith
        have hscale := (size_bounds hD hnD).1
        split
        next h =>
          have hdist := far_of_miss hns ha h
          have hl := blockChar_lattice hθ hθ1 hn0 hD hscale hδ hdist
          rw [min_eq_right ((div_le_one hD).mpr hδD)] at hl
          exact hl
        next =>
          have hl := blockChar_lattice (t := t) hθ hθ1 hn0 hD hscale le_rfl
            (fun _ => abs_nonneg _)
          simpa using hl
      _ = _ := by
        rw [← Real.exp_sum, ← Finset.sum_filter]
        simp [F]
  have hc := Real.exp_lt_exp.mp (hf.trans_le hprod)
  change (E.card : ℝ) ≤ 2*(J.card : ℝ)
  by_contra! h
  have hsmall : (E.filter (fun n => n ∈ J)).card ≤ J.card :=
    Finset.card_le_card (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hsplit := Finset.card_filter_add_card_filter_not (s := E) (fun n => n ∈ J)
  have hF : (E.card : ℝ) ≤ 2*(F.card : ℝ) := by
    have hs : ((E.filter (fun n => n ∈ J)).card : ℝ) + (F.card : ℝ) = E.card := by
      exact_mod_cast hsplit
    linarith [(Nat.cast_le (α := ℝ)).mpr hsmall]
  have hFD : D ≤ (F.card : ℝ)*θ := by
    linarith [mul_le_mul_of_nonneg_left hF hθ]
  have hbound : 4*x ≤ (F.card : ℝ)*c := by
    have hsq := mul_le_mul_of_nonneg_right hFD (sq_nonneg δ)
    have hxx : 0 ≤ x := by
      by_contra! hx
      nlinarith [mul_neg_of_neg_of_pos hx hD]
    unfold c
    field_simp
    nlinarith [mul_nonneg hxx (sq_nonneg D), congrArg (fun z : ℝ => D*z) hδ2]
  linarith

/-- Single-scale use of the common Fourier criterion. -/
theorem majority_of_fourier (H : FourierCriterion) : MajorityInterval := by
  obtain ⟨D₀,hD₀,hF⟩ := H
  refine ⟨1048576,65536,by norm_num,by norm_num,D₀,?_⟩
  intro x hx α hα _ s hb hs E hE hT
  let M := max x (1/α)
  let D := 1048576*M
  have hx1 : 1 ≤ x := hD₀.trans hx
  have hx0 : 0 < x := by linarith
  have hMx : x ≤ M := le_max_left _ _
  have hMα : 1/α ≤ M := le_max_right _ _
  have hDx : 1048576*x ≤ D := by unfold D; linarith
  have hD : 0 < D := by linarith
  have hDα : 1/D ≤ α/4 := by
    have h := (div_le_iff₀ hα).mp hMα
    apply (div_le_div_iff₀ hD (by norm_num : (0 : ℝ) < 4)).mpr
    unfold D
    linarith
  change 8*D ≤ (E.card : ℝ) at hT
  have hn : ∀ n ∈ E, n ∈ s ∧ 2*D ≤ (n : ℝ) := fun n hm =>
    ⟨(hE n hm).1,(hE n hm).2.1⟩
  have hDx' : D ≤ Real.exp x := by
    have hpos : 0 < E.card := by exact_mod_cast (show (0 : ℝ) < E.card by linarith)
    obtain ⟨n,hm⟩ := Finset.card_pos.mp hpos
    linarith [(hn n hm).2,(hs n (hn n hm).1).2.1]
  obtain ⟨θ,hθT,hd⟩ := data_exists (s := s) hD hT (by
    intro n hm
    have hnD := (hn n hm).2
    have hn0 : (0 : ℝ) < n := by linarith
    refine ⟨hnD,(Nat.cast_le (α := ℝ)).mp ?_⟩
    have h := ((size_bounds hD hnD).2.2.trans hDα).trans (hE n hm).2.2.le
    exact (div_le_div_iff_of_pos_right hn0).mp h)
  have hi := hF x D (by linarith) hDx' s hb ℕ E id _ _ hd
  obtain ⟨t,ht,ht',hf⟩ := frequency_of_integral hx0 hD hDx' _ hi
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hf
  let δ := 32 * Real.sqrt (x*D)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ2 : δ^2 = 1024*x*D := by
    unfold δ
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsmall : δ ≤ D/32 := by
    nlinarith [mul_le_mul_of_nonneg_right hDx hD.le]
  have hπ := Real.two_le_pi
  have hπ' := Real.pi_le_four
  have hp : 0 < 2*π := by linarith
  have ha : 1 ≤ t/(2*π)-δ := by
    have h : D/8 ≤ t/(2*π) := (le_div_iff₀ hp).mpr (by nlinarith)
    linarith
  have hu : t/(2*π)+δ ≤ Real.exp (3*x) := by
    have h : t/(2*π) ≤ t/4 := (div_le_iff₀ hp).mpr (by nlinarith)
    linarith
  have hw : t/(2*π)+δ-(t/(2*π)-δ) ≤ 65536 * Real.sqrt (x*M) := by
    have he : Real.sqrt (x*D) = 1024 * Real.sqrt (x*M) := by
      rw [show x*D = (1024 : ℝ)^2*(x*M) by unfold D; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    unfold δ
    rw [he]
    linarith
  obtain ⟨n,hm⟩ := Finset.card_pos.mp
    (show 0 < E.card by exact_mod_cast (show (0 : ℝ) < E.card by linarith))
  obtain ⟨hθ,hθ1⟩ := hd.prob n hm
  exact ⟨_,_,ha,by linarith,hu,hw,cover_at hD hδ (by linarith) hδ2 ha hθ hθ1 hθT hn hf⟩

theorem commonInterval_of_fourier (H : FourierCriterion) : CommonInterval :=
  commonInterval_of_majority (majority_of_fourier H)

end P312
