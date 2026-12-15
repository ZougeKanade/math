module

public import FixedLayers.RealModel
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith

/-! # Normalization of the prime-pair scale

The argument uses the logarithmic product method also used in Chen.Scale.
Indexing by the actual odd primes makes the comparison with the arithmetic
statement direct. The injection p ↦ p − 1 gives an ordinary p-series.
-/

@[expose] public section
noncomputable section
open Filter Finset
namespace FixedLayers.Series

abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}

def loss (p : OddPrime) := 1 / ((p.val : ℝ) - 1)^2
def twin : ℝ := ∏' p : OddPrime, (1 - loss p)

theorem summable_loss : Summable loss := by
  let f (p : OddPrime) := p.val - 1
  have hi : Function.Injective f := by
    intro p q h
    have hp := p.property.2
    have hq := q.property.2
    unfold f at h
    exact Subtype.ext (by omega)
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective hi
  refine h.congr fun p => ?_
  have hp := p.property.2
  simp [Function.comp,f,loss,Nat.cast_sub (by omega : 1 ≤ p.val)]

theorem positive_factor (p : OddPrime) : 0 < 1 - loss p := by
  have hp : 2 < (p.val : ℝ) := by exact_mod_cast p.property.2
  have hs : 1 < ((p.val : ℝ)-1)^2 := by nlinarith
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hs)

theorem summable_logs : Summable (fun p : OddPrime => Real.log (1 - loss p)) := by
  simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable summable_loss.neg

theorem converges : HasProd (fun p : OddPrime => 1 - loss p) twin :=
  (Real.multipliable_of_summable_log positive_factor summable_logs).hasProd

theorem positive : 0 < twin := by
  unfold twin
  rw [← Real.rexp_tsum_eq_tprod positive_factor summable_logs]
  exact Real.exp_pos _

theorem over_all_primes :
    (∏' p : Nat.Primes, if 2 < p.val then 1 - 1 / ((p.val:ℝ) - 1)^2 else 1) = twin := by
  let f (p : Nat.Primes) := if 2 < p.val then 1 - 1 / ((p.val:ℝ) - 1)^2 else 1
  let g (p : OddPrime) : Nat.Primes := ⟨p.val,p.property.1⟩
  have hi : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    simpa [g] using congrArg Subtype.val h
  have hs : Function.mulSupport f ⊆ Set.range g := by
    intro p hp
    by_cases h : 2 < p.val
    · exact ⟨⟨p.val,p.property,h⟩,rfl⟩
    · exact False.elim (hp (by simp [f,h]))
  rw [← hi.tprod_eq hs]
  exact tprod_congr fun p => by simp [f,g,loss,p.property.2]

theorem singular_lower (N : ℕ) : 2*twin ≤ singularSeries N := by
  have h : 1 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2) := by
    apply one_le_prod₀
    intro p hp
    have hl : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  exact le_mul_of_one_le_right (mul_nonneg (by norm_num) positive.le) h

theorem scale_lower : ∀ᶠ Y : ℝ in atTop, ∀ N ∈ targets Y,
    (twin / 2) * Y / Real.log Y ^ 2 ≤ goldbachScale N := by
  filter_upwards [eventually_ge_atTop (2:ℝ)] with Y hy
  intro N hn
  obtain ⟨_,_,hl,hu⟩ := mem_filter.mp hn
  have hy' : 0 < Y := by linarith
  have hn' : 1 < (N:ℝ) := by linarith
  have hx := Real.log_pos (show 1 < Y by linarith)
  have hnlog := Real.log_pos hn'
  have hb : Real.log N ≤ 2 * Real.log Y := by
    have := Real.log_le_log (by linarith : 0 < (N:ℝ)) hu.le
    rw [Real.log_mul (by norm_num) hy'.ne'] at this
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hy]
  have ht := positive
  calc
    _ = 2*twin*Y / (2*Real.log Y)^2 := by ring
    _ ≤ 2*twin*Y / (Real.log N)^2 := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ hnlog.le hb _)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (singular_lower N) hl hy'.le ((mul_pos (by norm_num) ht).le.trans
        (singular_lower N))) (sq_nonneg _)

end FixedLayers.Series
