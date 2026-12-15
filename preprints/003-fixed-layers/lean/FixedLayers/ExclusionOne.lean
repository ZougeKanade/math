module

public import FixedLayers.ExclusionReference
public import FixedLayers.ExclusionPrime

/-! # The exact contribution of the prime layer -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace FixedLayers.Exclusion

variable {K : ℕ} {η : ℝ}

theorem prime_complements (hK : 1 ≤ K) (hη : η ≤ 1) (Y : ℝ) :
    (complements K Y η).filter Nat.Prime = sources Y := by
  ext m
  simp only [complements, sources, mem_filter]
  constructor
  · rintro ⟨⟨hr, hm⟩, hp⟩
    exact ⟨hr, hp, hm.2.1⟩
  · rintro ⟨hr, hp, hw⟩
    refine ⟨⟨hr, hp.one_lt, hw, hp.squarefree, by simpa [hp.primeFactors] using hK, ?_⟩, hp⟩
    have hl := Real.log_pos (show 1 < (m : ℝ) by exact_mod_cast hp.one_lt)
    simp [smallSet, hp.primeFactors, tiny, coord, div_self hl.ne', hη]

theorem prime_sum_eq (hK : 1 ≤ K) (hη : η ≤ 1) (Y : ℝ) (n : ℕ) (order : Ordering) :
    (∑ m ∈ complements K Y η, symmetricTest order (fun _ : Fin 1 => n) m) =
      ((sources Y).card : ℝ) := by
  calc
    _ = ∑ m ∈ complements K Y η, if m.Prime then (1 : ℝ) else 0 :=
      sum_congr rfl fun m hm => symmetricTest_one order n (mem_filter.mp hm).2
    _ = _ := by rw [← sum_filter, prime_complements hK hη, sum_const, nsmul_eq_mul, mul_one]

theorem reference_one (hK : 1 ≤ K) (hη : η ≤ 1) (n : ℕ) (order : Ordering) :
    Tendsto (fun Y : ℝ => (Real.log Y ^ 2 / Y^2) * ((sources Y).card : ℝ) *
      (∑ m ∈ complements K Y η, symmetricTest order (fun _ : Fin 1 => n) m))
      atTop (𝓝 (1/100)) := by
  have h := tendsto_sources.pow 2
  rw [show (1/10 : ℝ)^2 = 1/100 by norm_num] at h
  refine h.congr fun Y => ?_
  rw [prime_sum_eq hK hη, div_pow]
  ring

end FixedLayers.Exclusion
