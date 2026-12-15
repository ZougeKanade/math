/-
Apache License 2.0. See ../LICENSE.upstream and ../NOTICE.upstream.
Based on OpenAI, openai/math, PrimeGaps, f5702854040e97fa7675c21ba37a9608f5f92dd3,
and DFQDZZ, goldbach-proofs PR #316, e4ab24712555ae8c2c926adf19d368a9fb392c35.
Selected from SaladDay, CGandGameEngineLearner/goldbach-proofs PR #3526,
revision 7ff1f73a8d6b9089013ddb1ccc56f57ffdef4d96,
lean/Conjectures/Goldbach/VinogradovPolylogMinorSaving.lean, lines 36–40 and 58–62.
The fixed-layer project split the proof into modules, narrowed imports,
exposed declarations and adapted elaboration and the final interface.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic

@[expose] public section
open scoped Classical
namespace OAI.LargePrimeGaps

noncomputable def primeCharacterPrefix (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊, χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)

noncomputable def primeCharacterError (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  primeCharacterPrefix x χ-if χ=1 then (x:ℂ) else 0

def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(Real.log x)^(-A)

end OAI.LargePrimeGaps
