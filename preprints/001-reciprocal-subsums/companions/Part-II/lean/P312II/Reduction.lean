module

public import P312II.Defs
public import P312II.Growth
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators Classical
open Filter

@[expose] public section

namespace P312II

noncomputable section

/-- The condition on a prime denominator in the tail above `y`. -/
def tailPred (y : ℝ) (p : ℕ) : Prop := p.Prime ∧ y ≤ Real.log p

lemma tailMass_eq_mass_filter (A : Multiset ℕ) (y : ℝ) :
    tailMass A y = P312.mass (A.filter (tailPred y)) := by
  classical
  rw [tailMass, P312.mass_eq_count_sum, Multiset.toFinset_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro p hp
  by_cases h : p.Prime ∧ y ≤ Real.log (p : ℝ)
  · have ht : tailPred y p := h
    rw [ite_eq_left h, ite_eq_left ht]
    simp only [weight, Multiset.count_filter_of_pos ht]
  · have ht : ¬ tailPred y p := h
    rw [ite_eq_right h, ite_eq_right ht]

lemma mass_filter_split (A : Multiset ℕ) (y : ℝ) :
    P312.mass (A.filter (tailPred y)) +
        P312.mass (A.filter (fun p => ¬ tailPred y p)) = P312.mass A := by
  classical
  rw [P312.mass_eq_count_sum, P312.mass_eq_count_sum, P312.mass_eq_count_sum]
  rw [Multiset.toFinset_filter, Multiset.toFinset_filter]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  by_cases h : tailPred y p
  · rw [ite_eq_left h, ite_eq_right (fun hn => hn h)]
    have hc : Multiset.count p (A.filter (tailPred y)) = A.count p :=
      Multiset.count_filter_of_pos (p := tailPred y) (s := A) (a := p) h
    simp only [hc, add_zero]
  · rw [ite_eq_right h, ite_eq_left h]
    have hc : Multiset.count p (A.filter (fun q => ¬ tailPred y q)) = A.count p :=
      Multiset.count_filter_of_pos (p := fun q => ¬ tailPred y q) (s := A) (a := p) h
    simp only [hc, zero_add]

lemma eventually_inRange_restricted :
    ∀ᶠ x : ℝ in atTop, ∀ A : Multiset ℕ,
      InRange x A → P312.Restricted x A := by
  filter_upwards [eventually_Y_le_sqrt] with x hY
  intro A hA p hp
  obtain ⟨hprime, hlo, hhi, hlow, hhigh⟩ := hA p hp
  exact ⟨hprime, hlo, lt_of_lt_of_le hhi (Real.exp_le_exp.mpr hY), hlow, hhigh⟩

theorem sharpReduction_of_exponential (hE : P312.Exponential) : SharpReduction := by
  obtain ⟨c, hc, hcE⟩ := hE
  refine ⟨1 / c, max 1 (c + 1), by positivity,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx A hbad hrange
  by_contra hle
  have hgt : (1 / c) * x < P312.mass A := lt_of_not_ge hle
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxge : c + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hcpos : 0 < c := hc
  have hK : 1 < (1 / c) * x := by
    have hcalc : (1 / c) * (c + 1) = 1 + 1 / c := by
      field_simp [hc.ne']
    have hc1 : 0 < 1 / c := one_div_pos.mpr hcpos
    nlinarith [le_trans hcalc.ge (mul_le_mul_of_nonneg_left hxge hc1.le)]
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => (hrange n hn).1.pos
  have hEapp := hcE ((1 / c) * x) hK A hpos hgt
  have hcK : c * ((1 / c) * x) = x := by field_simp [hc.ne']
  apply hbad
  apply (P312.deficit_iff (s := A) (x := x)).mp
  have hlt := hEapp.2
  rw [hcK] at hlt
  exact ⟨hEapp.1, hlt⟩

theorem primeEstimate_of_sharpReduction_tail (hS : SharpReduction)
    (hT : TailEstimate) : P312.PrimeEstimate := by
  classical
  obtain ⟨CS, XS, hCS, hXS, hS⟩ := hS
  obtain ⟨CT, XT, hCT, hXT, hT⟩ := hT
  refine ⟨CS + CT, max XS XT, by positivity,
    lt_of_lt_of_le hXS (le_max_left _ _), ?_⟩
  intro x hx A hbad hres
  have hxS : XS ≤ x := le_trans (le_max_left _ _) hx
  have hxT : XT ≤ x := le_trans (le_max_right _ _) hx
  have hpos : ∀ n ∈ A, 0 < n := fun n hn => (hres n hn).1.pos
  let A0 := A.filter (fun p => ¬ tailPred (Y x) p)
  have hA0le : A0 ≤ A :=
    Multiset.filter_le (p := fun p : ℕ => ¬ tailPred (Y x) p) A
  have hbad0 : P312.Bad x A0 := P312.Bad.sub hbad hA0le
  have hIn0 : InRange x A0 := by
    intro p hp
    rcases Multiset.mem_filter.mp hp with ⟨hpA, hpnot⟩
    obtain ⟨hprime, hlo, -, hlow, hhigh⟩ := hres p hpA
    have hloglt : Real.log (p : ℝ) < Y x :=
      lt_of_not_ge (fun hge => hpnot ⟨hprime, hge⟩)
    have hhi : (p : ℝ) < Real.exp (Y x) := Real.lt_exp_of_log_lt hloglt
    have hcount : A0.count p = A.count p := by
      exact Multiset.count_filter_of_pos (s := A) hpnot
    refine ⟨hprime, hlo, hhi, ?_, ?_⟩
    · have hw : weight A0 p = weight A p := by simp [weight, hcount]
      rwa [hw]
    · have hw : weight A0 p = weight A p := by simp [weight, hcount]
      rwa [hw]
  have hSapp : P312.mass A0 ≤ CS * x := hS x hxS A0 hbad0 hIn0
  have hTail : P312.mass (A.filter (tailPred (Y x))) ≤ CT * x := by
    rw [← tailMass_eq_mass_filter]
    exact hT x hxT A hpos hbad
  have hsplit := mass_filter_split A (Y x)
  have hsum : P312.mass A0 + P312.mass (A.filter (tailPred (Y x))) = P312.mass A := by
    simpa [A0, add_comm] using hsplit
  nlinarith [hSapp, hTail, hsum]

theorem exponential_iff_sharpReduction (hT : TailEstimate) :
    P312.Exponential ↔ SharpReduction := by
  constructor
  · exact sharpReduction_of_exponential
  · intro hS
    exact P312.theoremB.mpr (primeEstimate_of_sharpReduction_tail hS hT)

theorem not_sharpReduction_iff_sharpEscaping :
    ¬ SharpReduction ↔ SharpEscaping := by
  classical
  constructor
  · intro h
    have one (j : ℕ) : ∃ x : ℝ, ∃ A : Multiset ℕ,
        (j : ℝ) + 1 ≤ x ∧ (j : ℝ) + 1 < P312.mass A / x ∧
          P312.Bad x A ∧ InRange x A := by
      by_contra hn
      apply h
      refine ⟨(j : ℝ) + 1, (j : ℝ) + 1, by positivity, by positivity, ?_⟩
      intro x hx A hb hr
      have hx' : 0 < x := lt_of_lt_of_le (by positivity : 0 < (j : ℝ) + 1) hx
      exact le_of_not_gt (fun ht => hn ⟨x, A, hx, (lt_div_iff₀ hx').mpr ht, hb, hr⟩)
    choose x A hx using one
    have grow (f : ℕ → ℝ) (hf : ∀ j : ℕ, (j : ℝ) + 1 ≤ f j) :
        Tendsto f atTop atTop := by
      apply tendsto_atTop.2
      intro b
      obtain ⟨n, hn⟩ := exists_nat_gt b
      filter_upwards [eventually_ge_atTop n] with j hj
      have hnj : (n : ℝ) ≤ j := by exact_mod_cast hj
      linarith [hf j]
    refine ⟨x, A, grow x (fun j => (hx j).1),
      grow (fun j => P312.mass (A j) / x j) (fun j => (hx j).2.1.le), ?_⟩
    intro j
    exact ⟨lt_of_lt_of_le (by positivity : 0 < (j : ℝ) + 1) (hx j).1,
      (hx j).2.2⟩
  · rintro ⟨x, A, hx, hm, hs⟩ hS
    obtain ⟨CS, XS, hCS, hXS, hS⟩ := hS
    obtain ⟨j, hj, hj'⟩ := ((hx.eventually (eventually_ge_atTop XS)).and
      (hm.eventually (eventually_gt_atTop CS))).exists
    exact (not_lt_of_ge (hS (x j) hj (A j) (hs j).2.1 (hs j).2.2))
      ((lt_div_iff₀ (hs j).1).mp hj')

end

end P312II