import P312III.Defs
import P312III.Elementary

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- `Z_x = x^{1-δ} / (log x)^{3/2}` used in (7.2) and (7.4). -/
def Z (x : ℝ) : ℝ := x ^ (1 - delta) / (L x) ^ ((3 : ℝ) / 2)

/-- `λ = L^{-2}` used in (7.4). -/
def lam0 (x : ℝ) : ℝ := (L x) ^ (-(2 : ℝ))

/-- The unproved hypothesis (7.6), deliberately kept as a hypothesis. -/
def Hyp76 : Prop :=
  ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ, Config x E →
    x - Z x ≤
      Real.log ((occCount (eta x) (Vset x E (lam0 x)) : ℕ) : ℝ)

/-- The upper bound (7.4) for `V_λ(E)` uniformly over all real translates.
This is the corrected form: (7.4) is stated with an arbitrary `v`. -/
def VUpper (c x : ℝ) (E : Finset ℕ) : Prop :=
  ∀ v : ℝ, (occCount (eta x) (translate v (Vset x E (lam0 x))) : ℝ) ≤
    Real.exp (x - c * Z x * Real.log (L x))

/-- The optional upper bound (7.4) for the larger set `W_λ(E)`, uniformly over
all real translates. -/
def WUpper (c x : ℝ) (E : Finset ℕ) : Prop :=
  ∀ v : ℝ, (occCount (eta x) (translate v (Wset x E (lam0 x))) : ℝ) ≤
    Real.exp (x - c * Z x * Real.log (L x))

/-- The geometric part (7.2)+(7.3) of Proposition 7.1, with absolute constants
extracted.  This is the unproved geometry-of-numbers input. -/
def Geom73 : Prop :=
  ∃ Clo Chi Crho C73 : ℝ,
    0 < Clo ∧ 0 < Chi ∧ 0 < Crho ∧ 0 < C73 ∧
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ, Config x E →
      ∀ b : ℕ → ℕ,
        (∀ p ∈ E, alpha x ≤ (b p : ℝ) / (p : ℝ)) → Avoids x E b →
        ∃ r : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
          Clo * Z x ≤ (r : ℝ) ∧
          (r : ℝ) ≤ Chi * x / L x ∧
          ρ ≤ Crho * (L x) ^ ((3 : ℝ) / 2) ∧
          ∀ l : ℝ, x ^ (-(4 / 5 : ℝ)) ≤ l → l ≤ 1 / 10 → ∀ v : ℝ,
            (occCount (eta x) (translate v (Vset x E l)) : ℝ) ≤
              C73 * (Real.exp x / l) * (28 * l * ρ) ^ r

/-- Proposition 7.1 in its corrected form: the `V` and `W` bounds (7.4) are
uniform over all translates `v`, and the optional `W` bound depends on a fixed
`C1` with a sufficiently large starting point chosen after `C1`. -/
def Prop71 : Prop :=
  ∃ Clo Chi Crho C73 c10 : ℝ,
    0 < Clo ∧ 0 < Chi ∧ 0 < Crho ∧ 0 < C73 ∧ 0 < c10 ∧
    ∃ x0 : ℝ,
      (∀ x : ℝ, x0 ≤ x → ∀ E : Finset ℕ, Config x E →
        ∀ b : ℕ → ℕ,
          (∀ p ∈ E, alpha x ≤ (b p : ℝ) / (p : ℝ)) → Avoids x E b →
          ∃ r : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
            Clo * Z x ≤ (r : ℝ) ∧
            (r : ℝ) ≤ Chi * x / L x ∧
            ρ ≤ Crho * (L x) ^ ((3 : ℝ) / 2) ∧
            (∀ l : ℝ, x ^ (-(4 / 5 : ℝ)) ≤ l → l ≤ 1 / 10 → ∀ v : ℝ,
              (occCount (eta x) (translate v (Vset x E l)) : ℝ) ≤
                C73 * (Real.exp x / l) * (28 * l * ρ) ^ r) ∧
            VUpper c10 x E) ∧
      (∀ C1 : ℝ, 0 < C1 →
        ∃ cW : ℝ, 0 < cW ∧ ∃ x1 : ℝ,
          ∀ x : ℝ, max x0 x1 ≤ x → ∀ E : Finset ℕ, Config x E →
            ∀ b : ℕ → ℕ,
              (∀ p ∈ E, alpha x ≤ (b p : ℝ) / (p : ℝ)) → Avoids x E b →
              (∀ p ∈ E, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2) →
              WUpper cW x E)

/-- The conditional consequence of (7.6) for general multisets, stated only as
a conditional proposition (the hypothesis (7.6) is an explicit premise). -/
def ConditionalSharpConsequence : Prop :=
  Hyp76 →
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ s : Multiset ℕ,
      (∀ n ∈ s, 0 < n) → K < P312.mass s →
      ∃ t ≤ s, P312.mass t ≤ 1 ∧
        0 ≤ 1 - P312.mass t ∧
        1 - P312.mass t < Real.exp (-(c * K ^ (1 / (2 - delta)))) ∧
        P312.Good (c * K ^ (1 / (2 - delta))) s

/-- If `N` is an occupied-cell count with a positive lower bound under (7.6)
and an upper bound (7.4), then `c log log x > 1` is impossible. -/
lemma no_exclusion_when_c_logL_gt_one {c Zx N : ℝ} {x : ℝ}
    (hZ : 0 < Zx) (hc : 0 < c) (hclog : 1 < c * Real.log (L x))
    (hNpos : 0 < N)
    (hlo : x - Zx ≤ Real.log N)
    (hhi : N ≤ Real.exp (x - c * Zx * Real.log (L x))) : False := by
  have hle : Real.log N ≤ x - c * Zx * Real.log (L x) := by
    have := (Real.log_le_iff_le_exp hNpos).mpr hhi
    simpa using this
  have hineq : c * Zx * Real.log (L x) ≤ Zx := by linarith
  have hineq2 : c * Real.log (L x) ≤ 1 := by
    have hineq' : (c * Real.log (L x)) * Zx ≤ 1 * Zx := by
      calc
        (c * Real.log (L x)) * Zx = c * Zx * Real.log (L x) := by ring
        _ ≤ Zx := hineq
        _ = 1 * Zx := by ring
    exact le_of_mul_le_mul_right hineq' hZ
  linarith

/-- Under (7.6), `V`-upper bound (7.4), and
`log occ ≥ x - Z_x`, large `x` gives a contradiction. -/
lemma exclusions_of_log_bounds {c Zx N x : ℝ} (hZ : 0 < Zx) (hc : 0 < c)
    (hclog : 1 < c * Real.log (L x)) (hNpos : 0 < N)
    (hlo : x - Zx ≤ Real.log N)
    (hhi : N ≤ Real.exp (x - c * Zx * Real.log (L x))) : False :=
  no_exclusion_when_c_logL_gt_one hZ hc hclog hNpos hlo hhi

end

end P312III
