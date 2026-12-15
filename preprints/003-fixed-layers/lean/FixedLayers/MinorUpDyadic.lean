/-
Licensed under the Apache License, Version 2.0.
See ../LICENSE.upstream and ../NOTICE.upstream for license and attribution.

Original material by OpenAI in openai/math, revision
3344da59991ed94f9ba711217b29c1d760badfa6, lean/OAI/NumberTheory/EgyptianFractions.
The selection and Lean 4.36 adaptation below are from SaladDay, goldbach-proofs
PR #3526 (CGandGameEngineLearner/goldbach-proofs), as in revision
7ff1f73a8d6b9089013ddb1ccc56f57ffdef4d96,
lean/Conjectures/Goldbach/VinogradovPolylogMinorSaving.lean, lines 7530–8095.
The original module names are preserved in the source comments.

Changes for this project: extracted a separate module, narrowed the imports,
and exposed the declarations through Lean's module system.
-/
module

public import FixedLayers.MinorUpSpacing
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanDyadicEstimate

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction
open Finset

namespace Problem337.Vaughan

lemma typeIIBlock_eq_bilinear (θ : ℝ) (N U V j : ℕ) :
    typeIIBlock N U V j (fun k => VaughanBilinear.phase (θ * k)) =
      ∑ m ∈ Icc (max (U + 1) (2 ^ j)) (min N (2 ^ (j + 1) - 1)),
        (typeIICoefficient U m : ℂ) *
          ∑ n ∈ Ioc V (N / 2 ^ j), (Λ n : ℂ) *
            HyperbolaCorrelation.column θ N n m := by
  unfold typeIIBlock VaughanDyadic.block
  rw [VaughanDyadic.shell_eq_Icc]
  apply sum_congr rfl
  intro m hm
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  unfold HyperbolaCorrelation.column
  by_cases h : m * n ≤ N
  · simp only [ite_eq_left h, HyperbolaCorrelation.phase_eq_vaughan]
    rw [mul_assoc]
    congr 2
    congr 1
    push_cast
    ring
  · simp [h]

lemma dyadic_row_length_le (N U j : ℕ) :
    min N (2 ^ (j + 1) - 1) + 1 - max (U + 1) (2 ^ j) ≤ 2 ^ j := by
  have htop : min N (2 ^ (j + 1) - 1) ≤ 2 ^ (j + 1) - 1 := min_le_right _ _
  have hlow : 2 ^ j ≤ max (U + 1) (2 ^ j) := le_max_right _ _
  have hp : 0 < 2 ^ j := by positivity
  rw [pow_succ] at htop
  omega

/-- The elementary bounded-weight column energy, used only as a normalization
inside the actual Type II block estimate. -/
lemma mangoldt_column_energy_le (V T : ℕ) :
    (∑ n ∈ Ioc V T, ‖(Λ n : ℂ)‖ ^ 2) ≤ (T : ℝ) * (Real.log T) ^ 2 := by
  calc
    _ ≤ ∑ n ∈ Ioc V T, (Real.log T) ^ 2 := by
      apply sum_le_sum
      intro n hn
      have h := mem_Ioc.mp hn
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le V) h.1
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast h.2))
    _ = ((T - V : ℕ) : ℝ) * (Real.log T) ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T V) (sq_nonneg _)

/-- A genuine rational-approximation estimate for one actual Vaughan block.
All coefficient energies and correlations have been evaluated explicitly. -/
theorem typeIIBlock_sq_le_raw
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (N U V j : ℕ) :
    ‖typeIIBlock N U V j (fun k => VaughanBilinear.phase (θ * k))‖ ^ 2 ≤
      ((2 ^ (j + 1) : ℕ) * (1 + Real.log (2 ^ (j + 1) : ℕ)) ^ 3) *
        ((2 * ((N / 2 ^ j : ℕ) : ℝ) / q + 1) *
          (2 * ((2 ^ j : ℕ) : ℝ) + 4 * (q : ℝ) * (1 + Real.log (2 * (q : ℝ))))) *
            (((N / 2 ^ j : ℕ) : ℝ) * (Real.log (N / 2 ^ j : ℕ)) ^ 2) := by
  have hlog : 0 ≤ 1 + Real.log (2 * (q : ℝ)) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h := Real.log_nonneg (show (1 : ℝ) ≤ 2 * q by linarith)
    linarith
  have h := VaughanBilinear.near_rational_hyperbolic_bilinear_sq_le θ a q hq hcop happrox
    N (max (U + 1) (2 ^ j)) (min N (2 ^ (j + 1) - 1)) (V + 1) (N / 2 ^ j)
    (Ioc V (N / 2 ^ j)) (by
      intro n hn
      have hn' := mem_Ioc.mp hn
      exact mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun n hn => lt_of_le_of_lt (Nat.zero_le V) (mem_Ioc.mp hn).1)
    (fun m => (typeIICoefficient U m : ℂ)) (fun n => (Λ n : ℂ))
  rw [← typeIIBlock_eq_bilinear, ← VaughanDyadic.shell_eq_Icc] at h
  refine h.trans ?_
  have hA := typeII_shell_energy_le N U j
  have hB := mangoldt_column_energy_le V (N / 2 ^ j)
  have hlength : ((min N (2 ^ (j + 1) - 1) + 1 - max (U + 1) (2 ^ j) : ℕ) : ℝ) ≤
      ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast dyadic_row_length_le N U j
  gcongr

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.TypeIIBlockScalar

namespace OAI
namespace Problem337.TypeIIBlockScalar

/-- The scalar aggregation for one dyadic Vaughan Type-II block. All analytic
information is explicit in the three elementary size bounds. -/
theorem block_bound (X M T Q U V H : ℝ)
    (hX : 0 ≤ X) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hQ : 0 < Q) (hU : 0 < U) (hV : 0 < V) (hH : 1 ≤ H)
    (hMT : M * T ≤ X) (hTU : T ≤ 2 * X / U) (hMV : M ≤ X / V) :
    (2 * M * H ^ 3) * ((2 * T / Q + 1) * (2 * M + 4 * Q * H)) *
        (T * H ^ 2) ≤
      32 * X * H ^ 6 * (X / Q + X / U + X / V + Q) := by
  have hH0 : 0 ≤ H := by linarith
  have hXQ : 0 ≤ X / Q := div_nonneg hX hQ.le
  have hXU : 0 ≤ X / U := div_nonneg hX hU.le
  have hXV : 0 ≤ X / V := div_nonneg hX hV.le
  have hMTQ : M * T / Q ≤ X / Q := div_le_div_of_nonneg_right hMT hQ.le
  have hTH : T * H ≤ (2 * X / U) * H := mul_le_mul_of_nonneg_right hTU hH0
  have hQH : X / Q ≤ H * (X / Q) := by nlinarith [mul_le_mul_of_nonneg_right hH hXQ]
  have hVH : X / V ≤ H * (X / V) := by nlinarith [mul_le_mul_of_nonneg_right hH hXV]
  have hinner : (2 * T / Q + 1) * (2 * M + 4 * Q * H) ≤
      16 * H * (X / Q + X / U + X / V + Q) := by
    have heq : (2 * T / Q + 1) * (2 * M + 4 * Q * H) =
        4 * (M * T / Q) + 8 * T * H + 2 * M + 4 * Q * H := by
      field_simp
      ring
    rw [heq]
    have hTH' : T * H ≤ 2 * (X / U) * H := by convert hTH using 1; ring
    nlinarith [mul_nonneg hH0 hXQ, mul_nonneg hH0 hXV, mul_nonneg hH0 hQ.le]
  have hfactor : 2 * (M * T) * H ^ 5 ≤ 2 * X * H ^ 5 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMT (by norm_num)) (by positivity)
  have hinner0 : 0 ≤ (2 * T / Q + 1) * (2 * M + 4 * Q * H) := by positivity
  calc
    _ = (2 * (M * T) * H ^ 5) * ((2 * T / Q + 1) * (2 * M + 4 * Q * H)) := by ring
    _ ≤ (2 * X * H ^ 5) * (16 * H * (X / Q + X / U + X / V + Q)) :=
      mul_le_mul hfactor hinner hinner0 (by positivity)
    _ = _ := by ring

end Problem337.TypeIIBlockScalar

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.HyperbolaDyadicBridge

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.VaughanDyadic

/-- Empty high shells contribute nothing to the long--long hyperbola. -/
theorem block_eq_zero_of_large_base {E : Type*} [AddCommMonoid E]
    (N U V j : ℕ) (F : ℕ → ℕ → E) (hN : N < 2 ^ j * (V + 1)) :
    block N U V j F = 0 := by
  unfold block
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n hn
  have hm2 := (mem_shell.mp hm).2.2.1
  have hnV : V + 1 ≤ n := (Finset.mem_Ioc.mp hn).1
  have hmn : N < m * n := hN.trans_le (Nat.mul_le_mul hm2 hnV)
  simp [not_le.mpr hmn]

/-- Every nonzero block has row scale at most the hyperbolic long-column cap. -/
theorem base_le_div_of_block_ne_zero {E : Type*} [AddCommMonoid E]
    (N U V j : ℕ) (F : ℕ → ℕ → E) (hblock : block N U V j F ≠ 0) :
    2 ^ j ≤ N / (V + 1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos V)).mpr
  by_contra h
  exact hblock (block_eq_zero_of_large_base N U V j F (Nat.lt_of_not_ge h))

end Problem337.VaughanDyadic

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanDyadicUniform

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction
open Finset

namespace Problem337.Vaughan

def typeIILogScale (N : ℕ) : ℝ := 1 + Real.log (2 * (N : ℝ))

lemma one_le_typeIILogScale (N : ℕ) : 1 ≤ typeIILogScale N := by
  have h := Real.log_natCast_nonneg (2 * N)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  unfold typeIILogScale
  linarith

lemma log_nat_le_typeIILogScale (N T : ℕ) (hT : T ≤ N) :
    Real.log T ≤ typeIILogScale N := by
  by_cases h0 : T = 0
  · simp only [h0, Nat.cast_zero, Real.log_zero]
    exact zero_le_one.trans (one_le_typeIILogScale N)
  have ht : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero h0
  have htn : (T : ℝ) ≤ 2 * (N : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hT
    nlinarith [Nat.cast_nonneg N (α := ℝ)]
  have hlog := Real.log_le_log ht htn
  unfold typeIILogScale
  linarith

/-- Uniform logarithmic normalization of the coefficient block estimate. -/
theorem typeIIBlock_sq_le_normalized
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (N U V j : ℕ) (hqN : q ≤ N) (hM : 2 ^ j ≤ N) :
    ‖typeIIBlock N U V j (fun k => VaughanBilinear.phase (θ * k))‖ ^ 2 ≤
      (2 * ((2 ^ j : ℕ) : ℝ) * (typeIILogScale N) ^ 3) *
        ((2 * ((N / 2 ^ j : ℕ) : ℝ) / q + 1) *
          (2 * ((2 ^ j : ℕ) : ℝ) + 4 * (q : ℝ) * typeIILogScale N)) *
            (((N / 2 ^ j : ℕ) : ℝ) * (typeIILogScale N) ^ 2) := by
  have hH0 : 0 ≤ typeIILogScale N := zero_le_one.trans (one_le_typeIILogScale N)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hMR : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have hqlog : 1 + Real.log (2 * (q : ℝ)) ≤ typeIILogScale N := by
    unfold typeIILogScale
    apply add_le_add le_rfl
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hqN)
  have hMlog : 1 + Real.log (2 ^ (j + 1) : ℕ) ≤ typeIILogScale N := by
    unfold typeIILogScale
    apply add_le_add le_rfl
    apply Real.log_le_log (by positivity)
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hMRN : ((2 ^ j : ℕ) : ℝ) ≤ N := by exact_mod_cast hM
    nlinarith
  have hTlog := log_nat_le_typeIILogScale N (N / 2 ^ j) (Nat.div_le_self _ _)
  have hraw := typeIIBlock_sq_le_raw θ a q hq hcop happrox N U V j
  refine hraw.trans ?_
  have hqlog0 : 0 ≤ 1 + Real.log (2 * (q : ℝ)) := by
    have h := Real.log_natCast_nonneg (2 * q)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have hMlog0 : 0 ≤ 1 + Real.log (2 ^ (j + 1) : ℕ) := by
    linarith [Real.log_natCast_nonneg (2 ^ (j + 1))]
  have hTlog0 := Real.log_natCast_nonneg (N / 2 ^ j)
  have he : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [he] at hMlog hMlog0 ⊢
  gcongr

/-- Uniform actual Type II block bound, with no cancellation or energy premise. -/
theorem typeIIBlock_sq_le_uniform
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (N U V j : ℕ) (hqN : q ≤ N) (hU : 0 < U) (hV : 0 < V) :
    ‖typeIIBlock N U V j (fun k => VaughanBilinear.phase (θ * k))‖ ^ 2 ≤
      32 * (N : ℝ) * (typeIILogScale N) ^ 6 *
        ((N : ℝ) / q + (N : ℝ) / U + (N : ℝ) / V + q) := by
  have hH : 0 ≤ typeIILogScale N := zero_le_one.trans (one_le_typeIILogScale N)
  by_cases hb : typeIIBlock N U V j (fun k => VaughanBilinear.phase (θ * k)) = 0
  · rw [hb, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hs : (VaughanDyadic.shell U N j).Nonempty := by
    by_contra he
    have he' : VaughanDyadic.shell U N j = ∅ := not_nonempty_iff_eq_empty.mp he
    apply hb
    simp [typeIIBlock, VaughanDyadic.block, he']
  obtain ⟨m, hm⟩ := hs
  have hm' := VaughanDyadic.mem_shell.mp hm
  have hM : 2 ^ j ≤ N := hm'.2.2.1.trans hm'.2.1
  have hbase := VaughanDyadic.base_le_div_of_block_ne_zero N U V j
    (fun m n => (typeIICoefficient U m : ℂ) * (Λ n : ℂ) *
      VaughanBilinear.phase (θ * (m * n : ℕ))) hb
  have hMT : (((2 ^ j : ℕ) : ℝ) * ((N / 2 ^ j : ℕ) : ℝ)) ≤ N := by
    exact_mod_cast Nat.mul_div_le N (2 ^ j)
  have hU2M : (U : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
    have hnat : U ≤ 2 * 2 ^ j := by
      have hu := hm'.1
      have hmhi := hm'.2.2.2
      rw [pow_succ] at hmhi
      omega
    exact_mod_cast hnat
  have hTU : ((N / 2 ^ j : ℕ) : ℝ) ≤ 2 * (N : ℝ) / U := by
    apply (le_div_iff₀ (by exact_mod_cast hU : (0 : ℝ) < U)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hU2M
      (Nat.cast_nonneg (N / 2 ^ j) : (0 : ℝ) ≤ (N / 2 ^ j : ℕ))]
  have hMV : ((2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) / V := by
    apply (le_div_iff₀ (by exact_mod_cast hV : (0 : ℝ) < V)).mpr
    have hn : 2 ^ j * V ≤ N :=
      (Nat.mul_le_mul_left (2 ^ j) (Nat.le_succ V)).trans
        ((Nat.le_div_iff_mul_le (Nat.succ_pos V)).mp hbase)
    exact_mod_cast hn
  exact (typeIIBlock_sq_le_normalized θ a q hq hcop happrox N U V j hqN hM).trans
    (TypeIIBlockScalar.block_bound N (2 ^ j : ℕ) (N / 2 ^ j : ℕ) q U V (typeIILogScale N)
      (Nat.cast_nonneg N) (by positivity) (Nat.cast_nonneg _)
      (by exact_mod_cast hq) (by exact_mod_cast hU) (by exact_mod_cast hV)
      (one_le_typeIILogScale N) hMT hTU hMV)

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanCutoff

namespace OAI
noncomputable section
open Filter

namespace Problem337.Vaughan

/-- The conventional balanced natural cutoff for Vaughan's identity. -/
def optimizedCutoff (X : ℝ) : ℕ := ⌊X ^ (2 / 5 : ℝ)⌋₊

theorem optimizedCutoff_le (X : ℝ) (hX : 0 ≤ X) :
    (optimizedCutoff X : ℝ) ≤ X ^ (2 / 5 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg hX _)

theorem optimizedCutoff_lower (X : ℝ) (hX : 2 ≤ X ^ (2 / 5 : ℝ)) :
    X ^ (2 / 5 : ℝ) / 2 ≤ (optimizedCutoff X : ℝ) := by
  have hfloor := Nat.lt_floor_add_one (X ^ (2 / 5 : ℝ))
  unfold optimizedCutoff
  linarith

theorem optimizedCutoff_pos (X : ℝ) (hX : 2 ≤ X ^ (2 / 5 : ℝ)) :
    0 < optimizedCutoff X := by
  have h : 2 ≤ optimizedCutoff X := Nat.le_floor hX
  omega

theorem optimizedCutoff_sq_le (X : ℝ) (hX : 0 ≤ X) :
    (optimizedCutoff X : ℝ) ^ 2 ≤ X ^ (4 / 5 : ℝ) := by
  have hpow : (X ^ (2 / 5 : ℝ)) ^ 2 = X ^ (4 / 5 : ℝ) := by
    have h := Real.rpow_mul hX (2 / 5 : ℝ) (2 : ℝ)
    norm_num at h
    exact h.symm
  rw [← hpow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (optimizedCutoff_le X hX) 2

theorem optimizedCutoff_le_four_fifths (X : ℝ) (hX : 1 ≤ X) :
    (optimizedCutoff X : ℝ) ≤ X ^ (4 / 5 : ℝ) :=
  (optimizedCutoff_le X (by linarith)).trans
    (Real.rpow_le_rpow_of_exponent_le hX (by norm_num))

/-- The reciprocal square-root loss from a long-variable cutoff has precisely
the required four-fifths power, with a harmless explicit constant. -/
theorem div_sqrt_optimizedCutoff_le (X : ℝ) (hX : 0 < X)
    (hpow : 2 ≤ X ^ (2 / 5 : ℝ)) :
    X / Real.sqrt (optimizedCutoff X : ℝ) ≤ 2 * X ^ (4 / 5 : ℝ) := by
  have hsq : (X ^ (1 / 5 : ℝ)) ^ 2 = X ^ (2 / 5 : ℝ) := by
    have h := Real.rpow_mul hX.le (1 / 5 : ℝ) (2 : ℝ)
    norm_num at h
    exact h.symm
  have hcut := optimizedCutoff_lower X hpow
  have hs : X ^ (1 / 5 : ℝ) / 2 ≤ Real.sqrt (optimizedCutoff X : ℝ) := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    nlinarith [sq_nonneg (X ^ (1 / 5 : ℝ))]
  have hpos : 0 < Real.sqrt (optimizedCutoff X : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast optimizedCutoff_pos X hpow)
  apply (div_le_iff₀ hpos).mpr
  have hprod : X ^ (4 / 5 : ℝ) * X ^ (1 / 5 : ℝ) = X := by
    rw [← Real.rpow_add hX]
    norm_num
  calc
    X = X ^ (4 / 5 : ℝ) * X ^ (1 / 5 : ℝ) := hprod.symm
    _ = (2 * X ^ (4 / 5 : ℝ)) * (X ^ (1 / 5 : ℝ) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- A concrete scalar optimization of the cutoff-dependent error terms. -/
theorem optimizedCutoff_error_le (X : ℝ) (hX : 1 ≤ X)
    (hpow : 2 ≤ X ^ (2 / 5 : ℝ)) :
    (optimizedCutoff X : ℝ) + (optimizedCutoff X : ℝ) ^ 2 +
        X / Real.sqrt (optimizedCutoff X : ℝ) ≤ 4 * X ^ (4 / 5 : ℝ) := by
  have h1 := optimizedCutoff_le_four_fifths X hX
  have h2 := optimizedCutoff_sq_le X (by linarith)
  have h3 := div_sqrt_optimizedCutoff_le X (by linarith) hpow
  linarith

/-- The short initial segment is also absorbed by the four-fifths budget. -/
theorem optimizedCutoff_log_le (X : ℝ) (hX : 1 ≤ X)
    (hpow : 2 ≤ X ^ (2 / 5 : ℝ)) :
    (optimizedCutoff X : ℝ) * Real.log (optimizedCutoff X : ℝ) ≤
      X ^ (4 / 5 : ℝ) * Real.log X := by
  have hUX : (optimizedCutoff X : ℝ) ≤ X := by
    calc
      _ ≤ X ^ (2 / 5 : ℝ) := optimizedCutoff_le X (by linarith)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      _ = X := Real.rpow_one X
  have hlog : Real.log (optimizedCutoff X : ℝ) ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast optimizedCutoff_pos X hpow) hUX
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (optimizedCutoff_le_four_fifths X hX) hlogX)

/-- Scalar normalization to the usual three-term Vaughan envelope. The
Diophantine denominator only needs the ordinary range `1 ≤ q ≤ X`. -/
theorem optimizedCutoff_standard_envelope (X q : ℝ) (hX : 1 ≤ X)
    (hq : 1 ≤ q) (hqX : q ≤ X) (hpow : 2 ≤ X ^ (2 / 5 : ℝ)) :
    X / q + ((optimizedCutoff X : ℝ) + (optimizedCutoff X : ℝ) ^ 2 +
        X / Real.sqrt (optimizedCutoff X : ℝ)) + q ≤
      4 * (X / Real.sqrt q + X ^ (4 / 5 : ℝ) + Real.sqrt (X * q)) := by
  have hX0 : 0 ≤ X := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hsqpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have hsqq : Real.sqrt q ≤ q := Real.sqrt_le_self_iff.mpr (Or.inr hq)
  have hdiv : X / q ≤ X / Real.sqrt q :=
    div_le_div_of_nonneg_left hX0 hsqpos hsqq
  have hqsqrt : q ≤ Real.sqrt (X * q) := by
    apply (Real.le_sqrt hq0 (mul_nonneg hX0 hq0)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hqX hq0]
  have herr := optimizedCutoff_error_le X hX hpow
  have hnonneg : 0 ≤ X / Real.sqrt q := div_nonneg hX0 hsqpos.le
  nlinarith [Real.sqrt_nonneg (X * q)]

/-- Optimization of the square-root expression arising from a Type II block.
Both long-variable cutoffs are the same balanced natural cutoff. -/
theorem sqrt_optimizedCutoff_envelope_le (X q : ℝ) (hX : 1 ≤ X)
    (hq : 0 < q) (hpow : 2 ≤ X ^ (2 / 5 : ℝ)) :
    Real.sqrt (X * (X / q + X / (optimizedCutoff X : ℝ) +
        X / (optimizedCutoff X : ℝ) + q)) ≤
      3 * (X / Real.sqrt q + X ^ (4 / 5 : ℝ) + Real.sqrt (X * q)) := by
  have hX0 : 0 ≤ X := by linarith
  have hU0 : 0 < (optimizedCutoff X : ℝ) := by
    exact_mod_cast optimizedCutoff_pos X hpow
  have hA : 0 ≤ X / Real.sqrt q := by positivity
  have hB : 0 ≤ X ^ (4 / 5 : ℝ) := by positivity
  have hC : 0 ≤ Real.sqrt (X * q) := Real.sqrt_nonneg _
  have hqeq : X * (X / q) = (X / Real.sqrt q) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hq.le]
    ring
  have hUeq : X * (X / (optimizedCutoff X : ℝ)) =
      (X / Real.sqrt (optimizedCutoff X : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hU0.le]
    ring
  have hUbound := pow_le_pow_left₀ (show 0 ≤ X / Real.sqrt (optimizedCutoff X : ℝ) by
    positivity) (div_sqrt_optimizedCutoff_le X (by linarith) hpow) 2
  have hCeq := Real.sq_sqrt (mul_nonneg hX0 hq.le)
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [mul_add, mul_add, mul_add, hqeq, hUeq]
  nlinarith [mul_nonneg hA hB, mul_nonneg hA hC, mul_nonneg hB hC,
    sq_nonneg (X / Real.sqrt q), sq_nonneg (X ^ (4 / 5 : ℝ)),
    sq_nonneg (Real.sqrt (X * q))]

/-- The precise squared Type II block budget transfers to the standard
Vaughan envelope after choosing both cutoffs as `optimizedCutoff X`. -/
theorem optimizedCutoff_squared_budget (X q C R : ℝ) (hX : 1 ≤ X)
    (hq : 0 < q) (hC : 0 ≤ C) (hpow : 2 ≤ X ^ (2 / 5 : ℝ))
    (hbound : R ^ 2 ≤ C * X * (1 + Real.log (2 * X)) ^ 6 *
      (X / q + X / (optimizedCutoff X : ℝ) + X / (optimizedCutoff X : ℝ) + q)) :
    R ≤ 3 * Real.sqrt C * (1 + Real.log (2 * X)) ^ 3 *
      (X / Real.sqrt q + X ^ (4 / 5 : ℝ) + Real.sqrt (X * q)) := by
  let L : ℝ := 1 + Real.log (2 * X)
  let E : ℝ := X / Real.sqrt q + X ^ (4 / 5 : ℝ) + Real.sqrt (X * q)
  have hX0 : 0 ≤ X := by linarith
  have hL : 0 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)
    dsimp [L]
    linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hD : X * (X / q + X / (optimizedCutoff X : ℝ) +
      X / (optimizedCutoff X : ℝ) + q) ≤ (3 * E) ^ 2 :=
    (Real.sqrt_le_left (by positivity)).mp (sqrt_optimizedCutoff_envelope_le X q hX hq hpow)
  change R ≤ 3 * Real.sqrt C * L ^ 3 * E
  apply le_of_sq_le_sq _ (by positivity)
  calc
    R ^ 2 ≤ C * X * L ^ 6 *
        (X / q + X / (optimizedCutoff X : ℝ) + X / (optimizedCutoff X : ℝ) + q) := hbound
    _ = (C * L ^ 6) * (X *
        (X / q + X / (optimizedCutoff X : ℝ) + X / (optimizedCutoff X : ℝ) + q)) := by ring
    _ ≤ (C * L ^ 6) * (3 * E) ^ 2 := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = (3 * Real.sqrt C * L ^ 3 * E) ^ 2 := by
      have hs := Real.sq_sqrt hC
      calc
        _ = (3 * E) ^ 2 * L ^ 6 * (Real.sqrt C) ^ 2 := by rw [hs]; ring
        _ = _ := by ring

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanOptimized

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction

namespace Problem337.Vaughan

/-- The standard three-term envelope for a reduced rational approximation. -/
def approximationEnvelope (X q : ℝ) : ℝ :=
  X / Real.sqrt q + X ^ (4 / 5 : ℝ) + Real.sqrt (X * q)

lemma approximationEnvelope_nonneg (X q : ℝ) (hX : 0 ≤ X) :
    0 ≤ approximationEnvelope X q := by
  unfold approximationEnvelope
  positivity

lemma dyadic_log_le_three_scale (N : ℕ) :
    1 + Real.log N / Real.log 2 ≤ 3 * typeIILogScale N := by
  have hlog := Real.log_natCast_nonneg N
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiv : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith [mul_le_mul_of_nonneg_right htwo hlog]
  have hN := log_nat_le_typeIILogScale N N le_rfl
  have hH := one_le_typeIILogScale N
  linarith

/-- Balanced cutoffs turn each actual Type II block into the standard envelope. -/
theorem optimized_typeIIBlock_bound
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (N j : ℕ) (hqN : q ≤ N)
    (hpow : 2 ≤ (N : ℝ) ^ (2 / 5 : ℝ)) :
    ‖typeIIBlock N (optimizedCutoff N) (optimizedCutoff N) j
      (fun k => VaughanBilinear.phase (θ * k))‖ ≤
      18 * (typeIILogScale N) ^ 3 * approximationEnvelope N q := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hq.trans_le hqN
  have hU := optimizedCutoff_pos N hpow
  have hs := typeIIBlock_sq_le_uniform θ a q hq hcop happrox N
    (optimizedCutoff N) (optimizedCutoff N) j hqN hU hU
  have hb := optimizedCutoff_squared_budget N q 32
    ‖typeIIBlock N (optimizedCutoff N) (optimizedCutoff N) j
      (fun k => VaughanBilinear.phase (θ * k))‖
    hN (by exact_mod_cast hq) (by norm_num) hpow hs
  have hsqrt : Real.sqrt (32 : ℝ) ≤ 6 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  change _ ≤ 3 * Real.sqrt 32 * (typeIILogScale N) ^ 3 * approximationEnvelope N q at hb
  refine hb.trans ?_
  have hH : 0 ≤ typeIILogScale N := zero_le_one.trans (one_le_typeIILogScale N)
  have hE := approximationEnvelope_nonneg N q (Nat.cast_nonneg N)
  gcongr
  norm_num at *
  linarith

/-- Summing the genuine dyadic blocks costs one further logarithm, not a
power of the summation length. All cancellation hypotheses are discharged. -/
theorem optimized_typeII_bound
    (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ))
    (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (N : ℕ) (hqN : q ≤ N)
    (hpow : 2 ≤ (N : ℝ) ^ (2 / 5 : ℝ)) :
    ‖weightedSum (Finset.Ioc 0 N) (fun k => VaughanBilinear.phase (θ * k))
      (typeIICoefficient (optimizedCutoff N) * longPart (optimizedCutoff N) Λ)‖ ≤
      54 * (typeIILogScale N) ^ 4 * approximationEnvelope N q := by
  have hH : 0 ≤ typeIILogScale N := zero_le_one.trans (one_le_typeIILogScale N)
  have hE := approximationEnvelope_nonneg N q (Nat.cast_nonneg N)
  have hb := norm_typeII_le_dyadic_log_budget N (optimizedCutoff N) (optimizedCutoff N)
    (fun k => VaughanBilinear.phase (θ * k))
    (18 * (typeIILogScale N) ^ 3 * approximationEnvelope N q) (by positivity)
    (fun j _ => optimized_typeIIBlock_bound θ a q hq hcop happrox N j hqN hpow)
  refine hb.trans ?_
  calc
    _ ≤ (3 * typeIILogScale N) *
        (18 * (typeIILogScale N) ^ 3 * approximationEnvelope N q) :=
      mul_le_mul_of_nonneg_right (dyadic_log_le_three_scale N) (by positivity)
    _ = _ := by ring

end Problem337.Vaughan

end

end OAI
