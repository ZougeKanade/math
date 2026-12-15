module

public import FixedLayers.TypicalTests
public import FixedLayers.Singular

/-! # Removing the short end of the prime-pair interval -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace FixedLayers.Calibration

def FullLower : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ J : ℝ, 0 < J →
    Typically J (fun _ N => goldbachScale N ≤ A * pairs N Set.univ)

def cut (Y : ℝ) := ⌊Y ^ (1/2:ℝ)⌋₊ + 1
def squareCut (Y : ℝ) := ⌊Real.log Y ^ 4⌋₊ + 1

theorem lost_pairs (N q : ℕ) :
    pairs N Set.univ ≤ pairs N (Set.Ici q) + q := by
  let s := window N Set.univ
  let f (p : ℕ) : ℝ := if (N-p).Prime then 1 else 0
  have he : s.filter (fun p => q ≤ N-p) = window N (Set.Ici q) := by
    ext p
    simp [s,window,and_assoc]
  let t := s.filter (fun p => ¬q ≤ N-p)
  have hp (p : ℕ) (h : p ∈ t) : p < N ∧ N-p < q := by
    have h1 : p ∈ s := (mem_filter.mp h).1
    have hu : ¬q ≤ N-p := (mem_filter.mp h).2
    have h2 : p < N := by
      have h3 := h1
      simp only [s,window,mem_filter,mem_range] at h3
      exact h3.1
    exact ⟨h2,lt_of_not_ge hu⟩
  have hc : t.card ≤ (range q).card :=
    card_le_card_of_injOn (fun p => N-p) (fun p h => mem_range.mpr (hp p h).2)
      (fun p h r g he => by
        have hpn := (hp p h).1
        have hrn := (hp r g).1
        have he' : N-p = N-r := he
        omega)
  have hle : ∑ p ∈ t, f p ≤ (q:ℝ) :=
    calc
      _ ≤ ∑ _p ∈ t, (1:ℝ) := sum_le_sum fun _ _ => by unfold f; split <;> norm_num
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast (by simpa using hc : t.card ≤ q)
  have h := sum_filter_add_sum_filter_not s (fun p => q ≤ N-p) f
  rw [he] at h
  exact h.ge.trans (add_le_add le_rfl hle)

theorem cut_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop, (cut Y : ℝ) ≤ c * Y / Real.log Y ^ 2 ∧ (cut Y : ℝ) ≤ Y := by
  filter_upwards [Transfer.eventually_twice_log (by norm_num : (1/2:ℝ) < 1) 3,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (1/c))),
    eventually_ge_atTop (1:ℝ)] with Y h hx hy
  obtain ⟨hx,hc'⟩ := max_le_iff.mp hx
  have hp : 0 < Real.log Y := by linarith
  have hq : (cut Y : ℝ) ≤ 2 * Y^(1/2:ℝ) := by
    have hl := Real.one_le_rpow hy (by norm_num : (0:ℝ) ≤ 1/2)
    have hf := Nat.floor_le (show 0 ≤ Y^(1/2:ℝ) by positivity)
    simp only [cut,Nat.cast_add,Nat.cast_one]
    linarith
  norm_num at h
  have h' := hq.trans h
  refine ⟨h'.trans ?_, h'.trans (div_le_self (by linarith) (one_le_pow₀ hx))⟩
  have hu := (div_le_iff₀ hc).mp hc'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ Y * Real.log Y ^ 2)
  nlinarith

theorem square_cut_fits {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop, ∀ m ∈ tailSet cut Y, 1 < m →
      (squareCut Y : ℝ) < (m : ℝ)^η := by
  have ho := (isLittleO_log_rpow_rpow_atTop 4 (show 0 < (1/2:ℝ)*η by positivity)).bound
    (by norm_num : (0:ℝ)<1/2)
  filter_upwards [ho,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with Y h hx hy
  intro m hm _
  have hm' : Y^(1/2:ℝ) < (m:ℝ) := by
    have he : cut Y ≤ m := hm
    apply (Nat.lt_floor_add_one (Y^(1/2:ℝ))).trans_le
    exact_mod_cast he
  apply lt_of_le_of_lt _ (Real.rpow_lt_rpow (by positivity) hm' hη)
  rw [← Real.rpow_mul hy.le]
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h
  norm_num at h
  simp only [squareCut,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (by positivity : 0 ≤ Real.log Y ^ 4), one_le_pow₀ (n:=4) hx]

theorem repeats_small {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop, ∀ N ∈ targets Y,
      (N : ℝ) / squareCut Y ≤ t * (c * Y / Real.log Y ^ 2) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (2/(t*c)))),
    eventually_gt_atTop (0:ℝ)] with Y hx hy
  intro N hn
  obtain ⟨hx,hl⟩ := max_le_iff.mp hx
  have hp : 0 < Real.log Y := by linarith
  have hu := (mem_filter.mp hn).2.2.2
  have hb : Real.log Y ^ 4 ≤ (squareCut Y : ℝ) := by
    simp only [squareCut,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  refine (div_le_div₀ (by positivity) hu.le (by positivity) hb).trans ?_
  have hi := (div_le_iff₀ (by positivity : 0 < t*c)).mp
    (hl.trans (by nlinarith : Real.log Y ≤ Real.log Y ^ 2))
  field_simp
  <;> nlinarith

theorem lower_reference (h : FullLower) : LowerReference := by
  obtain ⟨A,hA,h⟩ := h
  let c := Series.twin/(4*A)
  have hc : 0 < c := div_pos Series.positive (by positivity)
  refine ⟨cut,2*A,c,by positivity,hc,?_⟩
  intro η t J hη _ ht hJ
  apply (h J hJ).weaken
  filter_upwards [Series.scale_lower,cut_small hc,square_cut_fits hη,repeats_small ht hc,
    eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
    with Y hy hcut hb hr hy₀ hx
  intro N hn hp
  have hfit : cut Y ≤ N := by exact_mod_cast hcut.2.trans (mem_filter.mp hn).2.2.1
  have hl := lost_pairs N (cut Y)
  change pairs N Set.univ ≤ tailPairs cut Y N + (cut Y:ℝ) at hl
  have he : 2*A*(c*Y/Real.log Y^2) ≤ goldbachScale N := by
    refine le_trans (le_of_eq ?_) (hy N hn)
    unfold c
    field_simp
    <;> ring
  have ha : 2*(c*Y/Real.log Y^2) ≤ pairs N Set.univ :=
    le_of_mul_le_mul_left (by linarith only [he,hp]) hA
  have hu : c*Y/Real.log Y^2 ≤ tailPairs cut Y N := by linarith [hcut.1]
  refine ⟨hfit,lt_of_lt_of_le (by positivity) hu,hp.trans ?_,hu,
    squareCut Y,Nat.succ_pos _,hb,(hr N hn).trans (mul_le_mul_of_nonneg_left hu ht.le)⟩
  rw [mul_comm 2 A,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [hcut.1]) hA.le

end FixedLayers.Calibration
