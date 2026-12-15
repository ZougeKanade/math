module

public import FixedLayers.PositiveMoment
public import FixedLayers.ExclusionBridge

/-! # Applying a central upper sieve to the two prime windows

The sole external input in this module is the exact statement of
Conjectures.Goldbach.CentralSieveUpper. The bound needed from it is an
upper bound on ordinary ordered prime pairs, with the singular factor
allowed to vary with the target.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace FixedLayers.Density
open Exclusion

def primeLog (p : ℕ) : ℝ := if p.Prime then Real.log p else 0

def middle (N : ℕ) : ℝ :=
  ∑ p ∈ (range (N+1)).filter (fun p => N ≤ 3*p ∧ 3*p ≤ 2*N),
    primeLog p * primeLog (N-p)

def SieveUpper : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ X : ℕ, ∀ n ≥ X, Even n →
    middle n ≤ K * n * factor n

def hits (Y : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ sources Y, if p < N ∧ (N-p).Prime ∧ inWindow Y (N-p) then (1:ℝ) else 0

theorem primeLog_nonneg (p : ℕ) : 0 ≤ primeLog p := by
  unfold primeLog
  split
  · rename_i h
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from h.pos))
  · exact le_rfl

theorem log_lower {p : ℕ} {Y : ℝ} (hY : 4 ≤ Y) (hp : p.Prime)
    (h : inWindow Y p) : Real.log Y ≤ 2*primeLog p := by
  have hy : 0 < Y := by linarith
  have hh : Y/2 ≤ (p:ℝ) := by linarith [h.1]
  have hs : Y ≤ (p:ℝ)^2 := by
    nlinarith [sq_nonneg ((p:ℝ)-Y/2),mul_nonneg hy.le (sub_nonneg.mpr hh)]
  have hu := Real.log_le_log hy hs
  rw [Real.log_pow] at hu
  simpa [primeLog,hp] using hu

theorem hit_bound {Y : ℝ} (hY : 4 ≤ Y) (N : ℕ) :
    hits Y N * Real.log Y ^ 2 ≤ 4 * middle N := by
  let S := (sources Y).filter fun p => p < N ∧ (N-p).Prime ∧ inWindow Y (N-p)
  have hs : S ⊆ (range (N+1)).filter (fun p => N ≤ 3*p ∧ 3*p ≤ 2*N) := by
    intro p hp
    obtain ⟨hp,hl,_,hm⟩ := mem_filter.mp hp
    have hw := (mem_filter.mp hp).2.2
    have he : (N:ℝ) = (p:ℝ) + ((N-p:ℕ):ℝ) := by
      rw [Nat.cast_sub hl.le]
      ring
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    exact_mod_cast (show (N:ℝ) ≤ 3*p ∧ 3*(p:ℝ) ≤ 2*N by
      constructor <;> linarith [hw.1,hw.2,hm.1,hm.2])
  unfold hits middle
  rw [← sum_filter,sum_mul,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    mul_nonneg (by norm_num) (mul_nonneg (primeLog_nonneg p) (primeLog_nonneg _))))
  apply sum_le_sum
  intro p hp
  obtain ⟨hp,_,hm,hwm⟩ := mem_filter.mp hp
  obtain ⟨_,hp',hwp⟩ := mem_filter.mp hp
  have hx : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have ha := log_lower hY hp' hwp
  have hb := log_lower hY hm hwm
  nlinarith only [mul_le_mul ha hb hx (hx.trans ha)]

theorem hits_of_sieve (h : SieveUpper) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop, ∀ N ∈ targets Y,
      hits Y N ≤ A * factor N * Y / Real.log Y ^ 2 := by
  obtain ⟨K,hK,X,h⟩ := h
  refine ⟨8*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (X:ℝ)] with Y hy hx
  intro N hn
  obtain ⟨_,he,hl,hu⟩ := mem_filter.mp hn
  have hN : X ≤ N := by exact_mod_cast hx.trans hl
  have hp := Real.log_pos (show 1 < Y by linarith)
  rw [le_div_iff₀ (by positivity : 0 < Real.log Y ^ 2)]
  have hmul := mul_le_mul_of_nonneg_left hu.le (mul_nonneg hK.le (factor_nonneg N))
  nlinarith only [hit_bound hy N,h N hN he,hmul]

end FixedLayers.Density
