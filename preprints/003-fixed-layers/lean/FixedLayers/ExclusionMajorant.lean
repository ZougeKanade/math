module

public import FixedLayers.ExclusionMoments
public import FixedLayers.ExclusionReference

/-!
# From squarefree complements to ordered prime moments

No independence assumption is made on the factor coordinates.
We inject the full orderings of each squarefree integer into the tuples
in the product window. Dropping the coprimality restrictions only adds
nonnegative terms. On every retained layer all prime factors eventually
exceed any fixed bound.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Nat Classical Topology

namespace FixedLayers.Exclusion

variable {j n m K : ℕ} {Y η L : ℝ} {k : Counts j}

theorem full_product {a : Fin j → ℕ} (hs : Squarefree m) (hj : m.primeFactors.card = j)
    (ha : a ∈ marks m.primeFactors j) : (∏ i, a i) = m := by
  obtain ⟨hm,hi⟩ := mem_marks.mp ha
  have he : univ.image a = m.primeFactors := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hm i) ?_
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin, hj]
  calc
    _ = ∏ p ∈ univ.image a, p := (prod_image hi.injOn).symm
    _ = m := he ▸ Nat.prod_primeFactors_of_squarefree hs

theorem ordered_log_sum_le (k : Counts j) (M S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hm : ∀ m ∈ M, Squarefree m ∧ m.primeFactors.card = j ∧ inWindow Y m ∧
      m.primeFactors ⊆ S) :
    (∑ m ∈ M, ∑ a ∈ marks m.primeFactors j, logWeight k a) ≤ momentSum S k Y := by
  let A := M.sigma fun m => marks m.primeFactors j
  have he : ∀ x ∈ A, (∏ i, x.2 i) = x.1 := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sigma.mp hx
    exact full_product (hm _ h1).1 (hm _ h1).2.1 h2
  rw [sum_sigma', momentSum]
  refine sum_le_sum_of_injOn Sigma.snd ?_ ?_ ?_ ?_
  · intro x hx y hy h
    have h' : x.1 = y.1 := (he x hx).symm.trans (by rw [h,he y hy])
    exact Sigma.ext h' (heq_of_eq h)
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨h1,h2⟩ := mem_sigma.mp hx
    exact Fintype.mem_piFinset.mpr fun i => (hm _ h1).2.2.2 ((mem_marks.mp h2).1 i)
  · intro x hx
    have hw := (hm _ (mem_sigma.mp hx).1).2.2.1
    rw [he x hx, ite_eq_left hw]
  · intro v hv _
    split
    · exact logWeight_nonneg k v (fun i => hs _ (Fintype.mem_piFinset.mp hv i))
    · exact le_rfl

private theorem coordinate_bound {a : Fin j → ℕ} (hm : 1 < m)
    (ha : a ∈ marks m.primeFactors j) (hn : ∑ i, k i = n) (hY : 1 < Y)
    (hl : Real.log Y ≤ L * Real.log m) :
    Bernstein.bern k (coord m ∘ a) ≤
      ((n ! : ℝ) / ∏ i, ((k i)! : ℝ)) * (L / Real.log Y)^n * logWeight k a := by
  have hp := logWeight_nonneg k a (fun i =>
    Nat.prime_of_mem_primeFactors ((mem_marks.mp ha).1 i))
  have hm' := Real.log_pos (show 1 < (m : ℝ) by exact_mod_cast hm)
  have hy := Real.log_pos hY
  have ht : 1 / Real.log m ≤ L / Real.log Y := (div_le_div_iff₀ hm' hy).mpr (by simpa using hl)
  rw [Bernstein.bern_eq hn]
  simp only [Function.comp_apply,coord,div_pow,prod_div_distrib,prod_pow_eq_pow_sum,hn]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change logWeight k a / Real.log m ^ n ≤ _
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 / Real.log m) ht n) hp
  rwa [div_pow, one_pow, one_div, inv_mul_eq_div, div_pow] at hh

theorem symmetric_sum_le (o : Ordering) (hn : ∑ i, k i = n) (hY : 1 < Y)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (h : ∀ m ∈ complements K Y η, Real.log Y ≤ L * Real.log m ∧ m.primeFactors ⊆ S)
    (hL : 0 < L) :
    (∑ m ∈ complements K Y η, symmetricTest o k m) ≤
      (((n ! : ℝ) / ∏ i, ((k i)! : ℝ)) * (L / Real.log Y)^n / (j ! : ℝ)) *
        momentSum S k Y := by
  let M := (complements K Y η).filter (fun m => m.primeFactors.card = j)
  have he : (∑ m ∈ complements K Y η, symmetricTest o k m) =
      ∑ m ∈ M, symmetricTest o k m := by
    unfold M
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hj : m.primeFactors.card = j <;> simp [symmetricTest,hj]
  have hb := ordered_log_sum_le (Y := Y) k M S hs (by
    intro m hm
    obtain ⟨hm',hj⟩ := mem_filter.mp hm
    have hr := (mem_filter.mp hm').2
    exact ⟨hr.2.2.1,hj,hr.2.1,(h m hm').2⟩)
  have hy := Real.log_pos hY
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm',hj⟩ := mem_filter.mp hm
  rw [symmetricTest_eq_marks o k m hj,div_mul_eq_mul_div,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun a ha =>
    coordinate_bound (mem_filter.mp hm').2.1 ha hn hY (h m hm').1) (by positivity)

theorem eventual_window_log (hL : 1 < L) :
    ∀ᶠ Y : ℝ in atTop, ∀ m : ℕ, inWindow Y m → Real.log Y ≤ L * Real.log m := by
  have hd : 0 < L-1 := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (L*Real.log 2/(L-1))] with Y hy ht
  intro m hw
  have hh : Y/2 ≤ (m : ℝ) := by linarith [hw.1]
  have hlog := Real.log_le_log (by positivity : 0 < Y/2) hh
  rw [Real.log_div hy.ne' (by norm_num)] at hlog
  nlinarith [(div_le_iff₀ hd).mp ht]

theorem eventual_prime_cover (hη : 0 < η) (hL : 1 < L) (K : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∃ S : Finset ℕ, Controlled L S ∧
      ∀ m ∈ complements K Y η, Real.log Y ≤ L * Real.log m ∧ m.primeFactors ⊆ S := by
  obtain ⟨B,hB⟩ := eventually_controlled hL
  have hL0 := zero_lt_one.trans hL
  filter_upwards [eventual_window_log hL, Real.tendsto_log_atTop.eventually_ge_atTop
    (L*Real.log ((B:ℝ)+1)/η)] with Y hlog ht
  let S := (range ⌈2*Y⌉₊).filter fun p => p.Prime ∧ B ≤ p
  refine ⟨S,hB S (fun _ hp => (mem_filter.mp hp).2),?_⟩
  intro m hm
  obtain ⟨hr,hm'⟩ := mem_filter.mp hm
  have hl := hlog m hm'.2.1
  refine ⟨hl,?_⟩
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.le_of_mem_primeFactors hp
  have hc : η ≤ coord m p := by
    apply le_of_not_gt
    intro hc
    have he : p ∈ smallSet m (tiny η m) := mem_filter.mpr ⟨hp,hc⟩
    rw [hm'.2.2.2.2] at he
    exact notMem_empty _ he
  have hm1 := Real.log_pos (show 1 < (m : ℝ) by exact_mod_cast hm'.1)
  have hp1 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
  have hh : Real.log ((B:ℝ)+1) ≤ Real.log p := by
    apply le_of_mul_le_mul_left _ hL0
    have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hm1).mp hc) hL0.le
    have h2 := mul_le_mul_of_nonneg_right hl hη.le
    linarith [(div_le_iff₀ hη).mp ht]
  have hb' : (B:ℝ)+1 ≤ p := (Real.log_le_log_iff (by positivity) hp1).mp hh
  exact mem_filter.mpr ⟨mem_range.mpr (hpm.trans_lt (mem_range.mp hr)), hpr,
    by exact_mod_cast (show (B : ℝ) ≤ p by linarith)⟩

end FixedLayers.Exclusion
