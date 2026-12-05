module

public import P312.Rough
public import Mathlib.Data.Nat.Factors

@[expose] public section

namespace P312

/-- Large-Y group covered by one fixed interval, with the notation
Y, β, λ, s, h retained as parameters for convenient rewriting. -/
structure DivisorGroup (D x : ℝ) (P u : ℕ) (Y β L s h a b : ℝ) (F : Finset ℕ) : Prop where
  ppos : 0 < P
  upos : 0 < u
  y_eq : Y = Real.log (2 * (P : ℝ))
  beta_eq : β = Real.exp 8 * x / Y
  log_eq : L = Real.log β
  s_eq : s = Y / (1000 * L)
  h_eq : h = 2 * (u : ℝ) / P
  large : 10^6 * Real.log x < Y
  small : Y ≤ x + Real.log 2
  square : (u : ℝ)^2 < 2 * P
  threshold : β / L^2 < u
  right : b ≤ Real.exp (3*x)
  width : b-a ≤ D * Real.sqrt (x/h)
  members : ∀ n ∈ F, P ≤ n ∧ n < 2*P ∧ Rough u n ∧
    ∃ q : ℕ, 0 < q ∧ a ≤ q ∧ (q : ℝ) ≤ b ∧ n ∣ q

def DivisorEstimate : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X ≤ x →
    ∀ (P u : ℕ) (Y β L s h a b : ℝ) (F : Finset ℕ),
      DivisorGroup D x P u Y β L s h a b F →
      ((∀ n ∈ F, (n.primeFactorsList.length : ℝ) ≤ s) →
        h * F.card ≤ C * Real.sqrt x * Real.exp (-3*Y/16)) ∧
      ((∀ n ∈ F, s < (n.primeFactorsList.length : ℝ)) →
        h * F.card ≤ 4 * u * ((10^6 * β) / u)^⌊s/3⌋₊)

end P312
