module

public import P312.Basic
public import Mathlib.Data.Multiset.Filter

/-!
# Positive denominators and the length threshold

Zero denominators can be discarded at no cost. Positive padding does have
a cost. We first increase K slightly, keeping it below the given total mass.
The resulting strict improvement in the target absorbs all padding.
-/

@[expose] public section

namespace P312

open Multiset

def PositiveGeneral : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ s : Multiset ℕ,
    (∀ n ∈ s, 0 < n) → K < mass s → Good (c * Real.sqrt K * Real.log K) s

def PositiveLinear : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ s : Multiset ℕ,
    (∀ n ∈ s, 0 < n) → K < mass s → Good (c * K) s

def PositiveLength : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∃ N : ℕ, ∀ s : Multiset ℕ,
    N ≤ s.card → (∀ n ∈ s, 0 < n) → K < mass s → Good (c * K) s

private theorem positive_filter_mass (s : Multiset ℕ) :
    mass (s.filter (fun n => 0 < n)) = mass s := by
  unfold mass
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    by_cases hn : 0 < n
    · simp [hn, ih]
    · have he : n = 0 := by omega
      simp [he, ih]

private theorem discard_zero {K x : ℝ}
    (h : ∀ s : Multiset ℕ, (∀ n ∈ s, 0 < n) → K < mass s → Good x s)
    (s : Multiset ℕ) (hs : K < mass s) : Good x s := by
  obtain ⟨t, ht, hlo, hhi⟩ := h (s.filter (fun n => 0 < n))
    (fun _ hn => (mem_filter.mp hn).2) (by rwa [positive_filter_mass])
  exact ⟨t, ht.trans (filter_le _ _), hlo, hhi⟩

theorem positive_general_iff : PositiveGeneral ↔ GeneralGood := by
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun K hK => discard_zero (h K hK)⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun K hK s _ => h K hK s⟩

theorem positive_linear_iff : PositiveLinear ↔ LinearGood := by
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun K hK => discard_zero (h K hK)⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun K hK s _ => h K hK s⟩

private theorem positive_mass_add (s t : Multiset ℕ) : mass (s + t) = mass s + mass t := by
  simp [mass]

private theorem positive_mass_nonneg (s : Multiset ℕ) : 0 ≤ mass s := by
  induction s using Multiset.induction_on with
  | empty => simp [mass]
  | cons n s ih =>
    have he : mass (n ::ₘ s) = (n : ℝ)⁻¹ + mass s := by simp [mass]
    rw [he]
    exact add_nonneg (by positivity) ih

private theorem positive_mass_mono {s t : Multiset ℕ} (h : s ≤ t) : mass s ≤ mass t := by
  obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [positive_mass_add]
  exact le_add_of_nonneg_right (positive_mass_nonneg r)

/-- Exactly N positive denominators can have arbitrarily small total mass. -/
theorem positive_padding (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Multiset ℕ, p.card = N ∧ (∀ n ∈ p, 0 < n) ∧ mass p < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((N : ℝ) / ε)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  refine ⟨replicate N m, card_replicate _ _, ?_, ?_⟩
  · intro n hn
    rw [eq_of_mem_replicate hn]
    exact_mod_cast hm0
  · rw [mass, map_replicate, sum_replicate, nsmul_eq_mul, ← div_eq_mul_inv,
      div_lt_iff₀ hm0, mul_comm]
    exact (div_lt_iff₀ hε).mp hm

/-- Removing all available copies of the padding from a witness reduces its
mass by at most the padding mass, even if an original denominator is repeated. -/
private theorem strip_padding {x y : ℝ} {s p : Multiset ℕ}
    (hp : mass p < Real.exp (-x) - Real.exp (-y)) (h : Good y (s + p)) :
    Good x s := by
  obtain ⟨t, ht, hlo, hhi⟩ := h
  have hm : mass t ≤ mass (t - p) + mass p := by
    rw [← positive_mass_add]
    exact positive_mass_mono Multiset.le_sub_add
  exact ⟨t - p, Multiset.sub_le_iff_le_add.mpr ht, by linarith,
    (positive_mass_mono (Multiset.sub_le_self _ _)).trans hhi⟩

theorem positive_length_iff : PositiveLength ↔ PositiveLinear := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    intro K hK s hs hm
    obtain ⟨K', hKK', hK'⟩ := exists_between hm
    obtain ⟨N,hN⟩ := h K' (hK.trans hKK')
    have hgap : 0 < Real.exp (-(c*K)) - Real.exp (-(c*K')) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hKK' hc)))
    obtain ⟨p,hcard,hpos,hp⟩ := positive_padding N hgap
    apply strip_padding hp
    apply hN
    · rw [card_add, hcard]
      omega
    · intro n hn
      exact (mem_add.mp hn).elim (hs n) (hpos n)
    · exact hK'.trans_le (positive_mass_mono (Multiset.le_add_right s p))
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun K hK => ⟨0,fun s _ => h K hK s⟩⟩

end P312
