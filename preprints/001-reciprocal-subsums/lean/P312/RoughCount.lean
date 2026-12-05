module

public import P312.Rough
public import P312.Counting

/-! For the low logarithmic range of the composite estimate only
log Z = O(log u) is needed. A Chebyshev bound on the prime removed from
each n and the injective harmonic estimate suffice. -/

@[expose] public section
namespace P312
open Finset

private def cofactor (n : ℕ) := n / n.minFac

private theorem fac_mul (n : ℕ) : n.minFac * cofactor n = n :=
  Nat.mul_div_cancel' (Nat.minFac_dvd n)

theorem rough_count :
    ∃ U : ℝ, ∀ u Z : ℕ, U ≤ u → 1 < u → 0 < Z → ∀ S : Finset ℕ,
      (∀ n ∈ S, Rough u n ∧ n ≠ 1 ∧ n ≤ Z) →
      (S.card : ℝ) ≤ (3 * Z / Real.log u) *
        ((1 + Real.log Z + Real.log u) / Real.log u) := by
  obtain ⟨U,piB⟩ := prime_set_bound
  refine ⟨U, ?_⟩
  intro u Z hu hu1 hZ S hs
  have hu' : (1:ℝ) < u := by exact_mod_cast hu1
  have hlog := Real.log_pos hu'
  let T := S.image cofactor
  have ht : ∀ d ∈ T, Rough u d ∧ d ≤ Z := by
    intro d hd
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
    obtain ⟨hr,_,hz⟩ := hs n hn
    have hdiv : cofactor n ∣ n := ⟨n.minFac, by rw [mul_comm,fac_mul]⟩
    exact ⟨hr.dvd hdiv,(Nat.le_of_dvd hr.1 hdiv).trans hz⟩
  have fiber (d : ℕ) (hd : d ∈ T) :
      ((S.filter (fun n => cofactor n = d)).card : ℝ) ≤
         (3 * Z / Real.log u) * (d:ℝ)⁻¹ := by
    let F := S.filter (fun n => cofactor n = d)
    have hd0 : (0:ℝ) < d := by exact_mod_cast (ht d hd).1.1
    have eq (n) (hn : n ∈ F) : n.minFac * d = n := by
      rw [← (mem_filter.mp hn).2,fac_mul]
    have hinj : Set.InjOn Nat.minFac F := by
      intro n hn m hm h
      exact (eq n hn).symm.trans ((congrArg (· * d) h).trans (eq m hm))
    have bd (n) (hn : n ∈ F) : n.minFac.Prime ∧ (u:ℝ) < n.minFac ∧
        (n.minFac:ℝ) ≤ (Z:ℝ) / d := by
      obtain ⟨hr,hn1,hz⟩ := hs n (mem_filter.mp hn).1
      have hp := Nat.minFac_prime hn1
      refine ⟨hp, by exact_mod_cast hr.2 _ hp (Nat.minFac_dvd n), (le_div_iff₀ hd0).mpr ?_⟩
      exact_mod_cast (eq n hn).le.trans hz
    have huZ : (u:ℝ) ≤ (Z:ℝ) / d := by
      obtain ⟨n,hn,e⟩ := mem_image.mp hd
      obtain ⟨_,h₁,h₂⟩ := bd n (mem_filter.mpr ⟨hn,e⟩)
      exact h₁.le.trans h₂
    have hl := Real.log_le_log (by linarith : (0:ℝ) < u) huZ
    change (F.card : ℝ) ≤ _
    rw [← card_image_of_injOn hinj]
    apply (piB _ (hu.trans huZ) _ ?_).trans
    · apply (div_le_div_of_nonneg_left (by positivity) hlog hl).trans_eq
      ring
    · intro p hp
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
      exact ⟨(bd n hn).1,(bd n hn).2.2⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (rough_harm hu1 hZ T ht) (by positivity))
  rw [mul_sum,card_eq_sum_card_image cofactor S,Nat.cast_sum]
  exact sum_le_sum fiber

end P312
