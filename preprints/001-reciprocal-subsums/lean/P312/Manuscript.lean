module

public import P312.Results

/-! Statements in the notation of the manuscript. The best deficit is
taken over all feasible submultisets, including the empty one. -/

@[expose] public section
namespace P312
open Filter
noncomputable section

theorem best_exists (s : Multiset ℕ) :
    ∃ t ≤ s, mass t ≤ 1 ∧ ∀ u ≤ s, mass u ≤ 1 → mass u ≤ mass t := by
  classical
  let F := s.powerset.toFinset.filter (fun u => mass u ≤ 1)
  have hF (u) : u ∈ F ↔ u ≤ s ∧ mass u ≤ 1 := by simp [F]
  have h0 : F.Nonempty := ⟨0,(hF 0).mpr ⟨Multiset.zero_le _,by simp [mass]⟩⟩
  obtain ⟨t,ht,hm⟩ := F.exists_max_image mass h0
  exact ⟨t,((hF t).mp ht).1,((hF t).mp ht).2,fun u hu hu' => hm u ((hF u).mpr ⟨hu,hu'⟩)⟩

def deficit (s : Multiset ℕ) : ℝ := 1 - mass (Classical.choose (best_exists s))

theorem deficit_spec (s : Multiset ℕ) :
    (∃ t ≤ s, mass t ≤ 1 ∧ deficit s = 1 - mass t) ∧
    ∀ u ≤ s, mass u ≤ 1 → deficit s ≤ 1 - mass u := by
  have h := Classical.choose_spec (best_exists s)
  exact ⟨⟨_,h.1,h.2.1,rfl⟩,fun u hu hu' => sub_le_sub_left (h.2.2 u hu hu') 1⟩

theorem deficit_iff {s : Multiset ℕ} {x : ℝ} :
    (0 ≤ deficit s ∧ deficit s < Real.exp (-x)) ↔ Good x s := by
  obtain ⟨⟨t,ht,ht',he⟩,hm⟩ := deficit_spec s
  constructor
  · intro h
    exact ⟨t,ht,by linarith [h.2],ht'⟩
  · rintro ⟨u,hu,h₁,h₂⟩
    constructor <;> linarith [hm u hu h₂]

/-- Theorem A, with the strict deficit inequality at every real K > 1. -/
theorem theoremA :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ s : Multiset ℕ,
      (∀ n ∈ s, 0 < n) → K < mass s →
      0 ≤ deficit s ∧ deficit s < Real.exp (-(c * Real.sqrt K * Real.log K)) := by
  obtain ⟨c,hc,h⟩ := general_positive
  exact ⟨c,hc,fun K hk s hs hm => deficit_iff.mpr (h K hk s hs hm)⟩

def Exponential : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ s : Multiset ℕ,
    (∀ n ∈ s, 0 < n) → K < mass s →
    0 ≤ deficit s ∧ deficit s < Real.exp (-(c*K))

def PrimeEstimate : Prop :=
  ∃ C X : ℝ, 0 < C ∧ 0 < X ∧ ∀ x : ℝ, X ≤ x → ∀ s : Multiset ℕ,
    Bad x s → Restricted x s → mass s ≤ C*x

theorem exponential_iff : Exponential ↔ PositiveLinear := by
  simp only [Exponential,PositiveLinear,deficit_iff]

theorem prime_estimate_iff : PrimeEstimate ↔ LinearBound Restricted := by
  constructor
  · rintro ⟨C,X,hc,_,h⟩
    exact ⟨C,hc,X,h⟩
  · rintro ⟨C,hc,X,h⟩
    exact ⟨C,max X 1,hc,lt_of_lt_of_le one_pos (le_max_right _ _),
      fun x hx => h x ((le_max_left _ _).trans hx)⟩

/-- Theorem B is an equivalence. Neither side is asserted separately. -/
theorem theoremB : Exponential ↔ PrimeEstimate :=
  exponential_iff.trans (reduction_positive.trans prime_estimate_iff.symm)

def Escaping : Prop :=
  ∃ (x : ℕ → ℝ) (s : ℕ → Multiset ℕ),
    Tendsto x atTop atTop ∧ Tendsto (fun j => mass (s j) / x j) atTop atTop ∧
    ∀ j, 0 < x j ∧ Bad (x j) (s j) ∧ Restricted (x j) (s j)

theorem escaping_iff : ¬ PrimeEstimate ↔ Escaping := by
  classical
  constructor
  · intro h
    have one (j : ℕ) : ∃ x : ℝ, ∃ s, (j:ℝ)+1 ≤ x ∧
        (j:ℝ)+1 < mass s / x ∧ Bad x s ∧ Restricted x s := by
      by_contra hn
      apply h
      refine ⟨(j:ℝ)+1,(j:ℝ)+1,by positivity,by positivity,?_⟩
      intro x hx s hb hr
      have hx' : 0 < x := lt_of_lt_of_le (by positivity : 0 < (j:ℝ)+1) hx
      exact le_of_not_gt (fun ht => hn ⟨x,s,hx,(lt_div_iff₀ hx').mpr ht,hb,hr⟩)
    choose x s hs using one
    have grow (f : ℕ → ℝ) (hf : ∀ j : ℕ, (j:ℝ)+1 ≤ f j) : Tendsto f atTop atTop := by
      apply tendsto_atTop.2
      intro b
      obtain ⟨n,hn⟩ := exists_nat_gt b
      filter_upwards [eventually_ge_atTop n] with j hj
      have hnj : (n:ℝ) ≤ j := by exact_mod_cast hj
      linarith [hf j]
    exact ⟨x,s,grow _ (fun j => (hs j).1),grow _ (fun j => (hs j).2.1.le),
      fun j => ⟨lt_of_lt_of_le (by positivity : 0 < (j:ℝ)+1) (hs j).1,(hs j).2.2⟩⟩
  · rintro ⟨x,s,hx,hm,hs⟩ ⟨C,X,_,_,h⟩
    obtain ⟨j,hj,hj'⟩ := ((hx.eventually (eventually_ge_atTop X)).and
      (hm.eventually (eventually_gt_atTop C))).exists
    exact (not_lt_of_ge (h _ hj _ (hs j).2.1 (hs j).2.2)) ((lt_div_iff₀ (hs j).1).mp hj')

theorem theoremB_failure : ¬ Exponential ↔ Escaping :=
  theoremB.not.trans escaping_iff

theorem frozen_failure : ¬ Frozen ↔ Escaping :=
  (reduction.trans prime_estimate_iff.symm).not.trans escaping_iff

end
end P312
