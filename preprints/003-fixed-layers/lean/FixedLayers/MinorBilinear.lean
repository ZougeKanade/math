module

public import FixedLayers.MinorInput

/-! # Bilinear cancellation with a separate interval in each column -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace FixedLayers.Transfer.Minor

variable {ι : Type*} {M N : ℕ} {ξ : ℝ} {a : ℤ} {q : ℕ}

/-- Cauchy only in the row variable. The columns need no common support. -/
theorem energy (s : Finset ℕ) (t : Finset ι) (A : ℕ → ℂ) (z : ℕ → ι → ℂ) :
    ‖∑ m ∈ s, A m * ∑ k ∈ t, z m k‖ ^ 2 ≤
      (∑ m ∈ s, ‖A m‖^2) *
        ∑ k ∈ t, ∑ l ∈ t, ‖∑ m ∈ s, z m k * (starRingEnd ℂ) (z m l)‖ := by
  have he : ((∑ m ∈ s, ‖∑ k ∈ t, z m k‖^2 : ℝ) : ℂ) =
      ∑ k ∈ t, ∑ l ∈ t, ∑ m ∈ s, z m k * (starRingEnd ℂ) (z m l) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hc : ‖∑ m ∈ s, A m * ∑ k ∈ t, z m k‖ ≤
      ∑ m ∈ s, ‖A m‖ * ‖∑ k ∈ t, z m k‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun m => A m * ∑ k ∈ t, z m k)
  refine (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans
    ((sum_mul_sq_le_sq_mul_sq s _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have hp := sum_nonneg (s := s) fun m _ => sq_nonneg ‖∑ k ∈ t, z m k‖
  rw [← abs_of_nonneg hp, ← Real.norm_eq_abs, ← Complex.norm_real, he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

/-- Push a nonnegative cost through a map with bounded fibers. -/
theorem with_multiplicity (t : Finset ι) (v : ι → ℕ) {B : ℝ}
    (hv : ∀ i ∈ t, v i ∈ Ioc 0 N)
    (hm : ∀ u ∈ Ioc 0 N, ((t.filter fun i => v i = u).card : ℝ) ≤ B)
    (g : ℕ → ℝ) (hg : ∀ u, 0 ≤ g u) :
    (∑ i ∈ t, g (v i)) ≤ B * ∑ u ∈ Ioc 0 N, g u := by
  rw [← sum_fiberwise_of_maps_to hv, mul_sum]
  refine sum_le_sum fun u hu => ?_
  calc
    _ = ∑ _i ∈ t with v _i = u, g u := sum_congr rfl fun i hi =>
      congrArg g (mem_filter.mp hi).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hm u hu) (hg u)

/-- A column vanishes outside its own interval. -/
def entry (ξ : ℝ) (v : ι → ℕ) (W : ι → Finset ℕ) (c : ι → ℂ) (m : ℕ) (i : ι) :=
  if m ∈ W i then c i * exponential ξ (m * v i) else 0

theorem column_pair (v : ι → ℕ) (W : ι → Finset ℕ) (c : ι → ℂ) (i k : ι)
    (hi : Segment M (W i)) (hk : Segment M (W k)) :
    ‖∑ m ∈ Ioc 0 M, entry ξ v W c m i * (starRingEnd ℂ) (entry ξ v W c m k)‖ ≤
      ‖c i‖ * ‖c k‖ * geometric M (ξ * ((v i : ℝ) - v k)) := by
  have he : (∑ m ∈ Ioc 0 M, entry ξ v W c m i * (starRingEnd ℂ) (entry ξ v W c m k)) =
      c i * (starRingEnd ℂ) (c k) *
        ∑ m ∈ W i ∩ W k, phase (ξ * ((v i : ℝ) - v k) * m) := by
    rw [← sum_subset (hi.inter hk).subset (f := fun m =>
      entry ξ v W c m i * (starRingEnd ℂ) (entry ξ v W c m k)) ?_, mul_sum]
    · refine sum_congr rfl fun m hm => ?_
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hm
      rw [entry, entry, ite_eq_left h₁, ite_eq_left h₂, map_mul, exp_phase, exp_phase,
        show ξ * ((v i : ℝ) - v k) * m =
          ξ * ((m * v i : ℕ) : ℝ) - ξ * ((m * v k : ℕ) : ℝ) by push_cast; ring, ← phase_diff]
      ring
    · intro m _ hm
      by_cases h : m ∈ W i
      · have h' : m ∉ W k := fun h' => hm (mem_inter.mpr ⟨h,h'⟩)
        simp [entry,h']
      · simp [entry,h]
  rw [he, norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left ((hi.inter hk).geometric _) (by positivity)

/-- The energy bound with ordered, possibly repeated products. -/
theorem bilinear_sq (spacing : SpacingInput) (h : Near ξ a q)
    (t : Finset ι) (v : ι → ℕ) (W : ι → Finset ℕ)
    (A : ℕ → ℂ) (c : ι → ℂ) {H : ℝ} (hH : 0 ≤ H)
    (hA : ∀ m ∈ Ioc 0 M, ‖A m‖ ≤ H) (hc : ∀ i ∈ t, ‖c i‖ ≤ H)
    (hw : ∀ i ∈ t, Segment M (W i)) (hv : ∀ i ∈ t, v i ∈ Ioc 0 N)
    (hm : ∀ u ∈ Ioc 0 N, ((t.filter fun i => v i = u).card : ℝ) ≤ H) :
    ‖∑ m ∈ Ioc 0 M, A m * ∑ i ∈ t, entry ξ v W c m i‖ ^ 2 ≤
      (M : ℝ) * H^2 * (H * N * (H^2 * (H *
        ((2 * (N : ℝ) / q + 1) * (2 * (M : ℝ) + 4 * q * (1 + Real.log (2 * (q : ℝ)))))))) := by
  let B := (2 * (N : ℝ) / q + 1) * (2 * (M : ℝ) + 4 * q * (1 + Real.log (2 * (q : ℝ))))
  have hb : 0 ≤ B := by
    have hp := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*q by have := h.pos; omega) :
      1 ≤ 2*(q : ℝ))
    unfold B
    positivity
  have hcount : (t.card : ℝ) ≤ H * N := by
    simpa using with_multiplicity t v hv hm (fun _ => 1) (fun _ => zero_le_one)
  refine (energy _ _ _ _).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact (sum_le_sum (fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hA m hm) 2)).trans
      (by simp)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hcount
      (by positivity : 0 ≤ H^2 * (H * B)))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    have hs := with_multiplicity t v hv hm (fun u => geometric M (ξ * ((v i : ℝ) - u)))
      (fun _ => geometric_nonneg _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.trans
      (mul_le_mul_of_nonneg_left (spacing ξ a q h M N (v i)) hH)) (sq_nonneg H))
    rw [mul_sum]
    refine sum_le_sum fun k hk => (column_pair v W c i k (hw i hi) (hw k hk)).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hc i hi) (hc k hk) (norm_nonneg _) hH) (geometric_nonneg _ _)

/-- The loss of powers of H is intentional. Later there are at most H^8 bins. -/
theorem bilinear_budget {H X M N q L : ℝ}
    (hH : 20000 ≤ H) (hX : 0 ≤ X) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hq : H^64 ≤ q) (hu : q ≤ X/H^64) (hL : 0 ≤ L) (hl : L ≤ H)
    (hm : M ≤ 4*X/H^64) (hn : N ≤ 4*X/H^64) (hp : M*N ≤ 4*X) :
    M * H^2 * (H * N * (H^2 * (H * ((2*N/q+1)*(2*M+4*q*L))))) ≤ (X/H^16)^2 := by
  have h : 1 ≤ H := by linarith
  have hh : 0 < H := by linarith
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hmn : M*N/q ≤ 4*X/H^64 := div_le_div₀ (by positivity) hp (by positivity) hq
  have hnl := mul_le_mul hn hl hL (by positivity)
  have hql := mul_le_mul hu hl hL (by positivity)
  have hbig : 4*X/H^64 ≤ 4*X/H^64*H := le_mul_of_one_le_right (by positivity) h
  have h₁ : (2*N/q+1)*(2*M+4*q*L) ≤ 64*X/H^64*H := by
    rw [show (2*N/q+1)*(2*M+4*q*L) = 4*(M*N/q) + 8*N*L + 2*M + 4*q*L by field_simp; ring]
    simp only [div_eq_mul_inv] at hmn hnl hql hbig hm ⊢
    linarith only [hmn, hnl, hql, hbig, hm, show 0 ≤ X * (H^64)⁻¹ * H by positivity]
  calc
    _ = M*N * H^6 * ((2*N/q+1)*(2*M+4*q*L)) := by ring
    _ ≤ 4*X * H^6 * (64*X/H^64*H) := by gcongr
    _ ≤ _ := by
      have he : (256 : ℝ) ≤ H^25 := by
        exact le_trans (by linarith : (256 : ℝ) ≤ H) (le_self_pow₀ h (by decide))
      have ht := mul_le_mul_of_nonneg_right he (sq_nonneg X)
      field_simp
      nlinarith

end FixedLayers.Transfer.Minor
