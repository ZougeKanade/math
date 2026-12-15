module

public import FixedLayers.CentralUpper
public import FixedLayers.Singular
public import FixedLayers.RowMaximum
public import FixedLayers.TransferWeak

/-! # Positive-density part of the quantitative obstruction

The inputs here are the loss counted in ordered prime pairs, and the
elementary upper sieve for the central count. There is no lower bound on
the number of prime partners at an individual target among these inputs.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace FixedLayers.Density

def PairLoss (K : ℕ) (θ C : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Y : ℝ in atTop,
    δ * Y^2 / Real.log Y^2 ≤ Weak.dropped Y (Weak.bad K θ C δ Y)

def PositiveLoss (K : ℕ) (θ C : ℝ) : Prop :=
  ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ᶠ Y : ℝ in atTop,
    ∃ E : Finset ℕ, E ⊆ targets Y ∧ ρ*Y ≤ (E.card:ℝ) ∧
      ∀ N ∈ E, ∀ w, Admissible K N C w →
        c * goldbachScale N < discrepancy N (level N θ) 1 w

theorem series_eq (N : ℕ) : singularSeries N = 2*Series.twin*factor N := by
  unfold singularSeries Series.twin Series.loss factor odds
  congr 1
  apply prod_congr rfl
  intro p hp
  have h : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
  have := sub_pos.mpr h
  field_simp
  <;> ring

theorem scale_upper {Y T : ℝ} {N : ℕ} (hy : 1 < Y)
    (hn : N ∈ targets Y) (h : factor N ≤ T) :
    goldbachScale N ≤ (4*Series.twin*T)*Y / Real.log Y^2 := by
  obtain ⟨_,_,hl,hu⟩ := mem_filter.mp hn
  have hx := Real.log_pos hy
  have ht := Series.positive
  have hf := factor_nonneg N
  have hy' : 0 < Y := by linarith
  have hp : 0 ≤ T := hf.trans h
  have hlog := Real.log_le_log hy' hl
  unfold goldbachScale
  rw [series_eq]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith)
  calc
    _ ≤ (2*Series.twin*T)*(2*Y) := mul_le_mul
      (mul_le_mul_of_nonneg_left h (by positivity)) hu.le (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

theorem cost_to_factor {A δ Y : ℝ} {E : Finset ℕ} (hy : 1 < Y)
    (h : ∀ N ∈ E, hits Y N ≤ A*factor N*Y/Real.log Y^2)
    (he : δ*Y^2 / Real.log Y^2 ≤ Weak.dropped Y E) :
    δ*Y ≤ A * ∑ N ∈ E, factor N := by
  have hx := Real.log_pos hy
  have hy' : 0 < Y := by linarith
  have hh := he.trans (show Weak.dropped Y E ≤ ∑ N ∈ E, A*factor N*Y/Real.log Y^2
    from sum_le_sum h)
  rw [← sum_div,← sum_mul,← mul_sum,sq Y,← mul_assoc] at hh
  exact le_of_mul_le_mul_right
    ((div_le_div_iff_of_pos_right (by positivity : 0 < Real.log Y^2)).mp hh) hy'

theorem positive_of_inputs {K : ℕ} {θ C : ℝ} (hs : SieveUpper) (h : PairLoss K θ C) :
    PositiveLoss K θ C := by
  obtain ⟨A,hA,ha⟩ := hits_of_sieve hs
  obtain ⟨δ,hd,hb⟩ := h
  let T := limitFactor A δ
  have ht : 0 < T := limit_pos hA hd
  have hs' := Series.positive
  refine ⟨δ/(4*Series.twin*T),δ/(2*A*T),by positivity,by positivity,?_⟩
  filter_upwards [ha,hb,eventually_gt_atTop (1:ℝ)] with Y hy hb hy1
  have he : Weak.bad K θ C δ Y ⊆ targets Y := filter_subset _ _
  have hm := cost_to_factor hy1 (fun N hn => hy N (he hn)) hb
  refine ⟨(Weak.bad K θ C δ Y).filter (fun N => factor N ≤ T),
    (filter_subset _ _).trans he,truncate hA hd hy1.le he hm,?_⟩
  intro N hn w hw
  obtain ⟨hb,hf⟩ := mem_filter.mp hn
  have hx : ¬ RowsAt N (level N θ) 1 w (δ*Y/Real.log Y^2) :=
    fun hr => (mem_filter.mp hb).2 ⟨w,hw,hr⟩
  refine lt_of_le_of_lt ?_ (failure_iff_strict.mp hx)
  refine (mul_le_mul_of_nonneg_left (scale_upper hy1 (he hb) hf) (by positivity)).trans_eq ?_
  have hn' := Real.log_pos hy1
  field_simp
  <;> ring

/-- This conclusion only needs the upper sieve beyond the elementary
moment argument and the prime number theorem used by the two windows. -/
theorem positive_of_sieve (hs : SieveUpper) {K : ℕ} {θ C : ℝ} (hk : 0 < K)
    (hθ : cutoff (Continuum K) < θ) (hu : θ < 1) (hc : 0 < C) :
    PositiveLoss K θ C :=
  positive_of_inputs hs (Weak.pair_obstruction hk hθ hu hc)

end FixedLayers.Density
