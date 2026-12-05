module

public import P312.LargeMany
import Mathlib.Tactic.Ring

/-! A nonnegative majorant for every large-row cell. -/

@[expose] public section
namespace P312.Composite

open Finset
noncomputable section

def few (C x y : ℝ) := C * Real.sqrt x * Real.exp (-3*y/16)
def threshold (x y : ℝ) := beta x y / (lam x y)^2
def zeta (x y : ℝ) := 10^6*beta x y

def directCost (x y u : ℝ) := if u ≤ threshold x y then 4*u else 0
def middleCost (x y u : ℝ) := if u ≤ 2*zeta x y then 256000*rho x y*u else 0
def tailCost (x y u : ℝ) := if 2*zeta x y < u then 96000*rho x y*(zeta x y)^2*u⁻¹ else 0

def rowCost (C x : ℝ) (i j : ℕ) :=
  directCost x (Y i) (2^j) + few C x (Y i) +
    middleCost x (Y i) (2^j) + tailCost x (Y i) (2^j)

private theorem direct_bound {D x : ℝ} {P u : ℕ} {F : Finset ℕ} (g : Group D x P u F) :
    ratio P u * F.card ≤ 4*(u:ℝ) := by
  have hsub : F ⊆ range (2*P) := fun n hn => mem_range.mpr (g.members n hn).2.1
  have hcard : (F.card : ℝ) ≤ 2*(P:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
  have hp : (0:ℝ) < P := by exact_mod_cast g.pp
  rw [ratio]
  refine (mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 2*(u:ℝ)/P)).trans_eq ?_
  field_simp
  ring

def DivisorAt (D C x : ℝ) : Prop :=
  ∀ (P u : ℕ) (y b l s h a w : ℝ) (F : Finset ℕ),
    DivisorGroup D x P u y b l s h a w F →
    ((∀ n ∈ F, (n.primeFactorsList.length : ℝ) ≤ s) →
      h * F.card ≤ C * Real.sqrt x * Real.exp (-3*y/16)) ∧
    ((∀ n ∈ F, s < (n.primeFactorsList.length : ℝ)) →
      h * F.card ≤ 4 * u * ((10^6 * b) / u)^⌊s/3⌋₊)

theorem LargeRow.cell {D C x : ℝ} {i : ℕ} (r : LargeRow x i)
    (hC : 0 < C) (hv : DivisorAt D C x) (j : ℕ) :
    0 ≤ rowCost C x i j ∧ ∀ F : Finset ℕ, Group D x (2^i) (2^j) F →
      ratio (2^i) (2^j) * F.card ≤ rowCost C x i j := by
  let u := (2:ℕ)^j
  let P := (2:ℕ)^i
  have hu : (u : ℝ) = 2^j := by simp [u]
  have hu0 : 0 < (u : ℝ) := by rw [hu]; positivity
  have hr : 0 ≤ rho x (Y i) := Real.sqrt_nonneg _
  have hd : 0 ≤ directCost x (Y i) u := by unfold directCost; split <;> positivity
  have hm : 0 ≤ middleCost x (Y i) u := by unfold middleCost; split <;> positivity
  have ht : 0 ≤ tailCost x (Y i) u := by unfold tailCost; split <;> positivity
  have hf : 0 ≤ few C x (Y i) := by unfold few; positivity
  rw [rowCost,← hu]
  refine ⟨by linarith,?_⟩
  intro F g
  by_cases h : (u : ℝ) ≤ threshold x (Y i)
  · have he : directCost x (Y i) u = 4*(u:ℝ) := ite_eq_left h
    have hg : ratio P u * (F.card : ℝ) ≤ 4*(u:ℝ) := direct_bound g
    change ratio P u * (F.card : ℝ) ≤ _
    linarith
  have hu' : beta x (Y i)/(lam x (Y i))^2 < u := lt_of_not_ge h
  obtain ⟨a,b,hb,hw,hcov⟩ := g.covered (r.needs_cover g.square)
  have hgroup (S : Finset ℕ) (hs : S ⊆ F) :
      DivisorGroup D x P u (Y i) (beta x (Y i)) (lam x (Y i)) (cut x (Y i))
        (ratio P u) a b S := by
    refine ⟨g.pp,g.up,rfl,rfl,rfl,rfl,rfl,r.large,r.small,g.square,hu',hb,hw,?_⟩
    intro n hn
    obtain ⟨hn1,hn2,hn3,_⟩ := g.members n (hs hn)
    exact ⟨hn1,hn2,hn3,hcov n (hs hn)⟩
  let q := fun n : ℕ => (n.primeFactorsList.length : ℝ) ≤ cut x (Y i)
  let S := F.filter q
  let T := F.filter (fun n => ¬q n)
  have hS : ratio P u * (S.card : ℝ) ≤ few C x (Y i) :=
    (hv _ _ _ _ _ _ _ _ _ _ (hgroup S (filter_subset _ _))).1
      (fun n hn => (mem_filter.mp hn).2)
  have hT : ratio P u * (T.card : ℝ) ≤ middleCost x (Y i) u + tailCost x (Y i) u := by
    by_cases ht' : (u : ℝ) ≤ 2*zeta x (Y i)
    · rw [middleCost,ite_eq_left ht']
      refine le_trans (r.many_direct hu' T ?_) (le_add_of_nonneg_right ht)
      intro n hn
      obtain ⟨hn,hq⟩ := mem_filter.mp hn
      obtain ⟨_,hn2,hn3,_⟩ := g.members n hn
      exact ⟨hn3,hn2.le,(lt_of_not_ge hq).le⟩
    · rw [tailCost,ite_eq_left (lt_of_not_ge ht')]
      have hmany := (hv _ _ _ _ _ _ _ _ _ _ (hgroup T (filter_subset _ _))).2
        (fun n hn => lt_of_not_ge (mem_filter.mp hn).2)
      exact (hmany.trans (r.many_geometric (lt_of_not_ge ht'))).trans (le_add_of_nonneg_left hm)
  change ratio P u * (F.card : ℝ) ≤ _
  have he : (F.card : ℝ) = S.card + (T.card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := F) q).symm
  rw [he,mul_add]
  linarith

end
end P312.Composite
