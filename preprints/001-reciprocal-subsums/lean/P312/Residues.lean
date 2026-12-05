module

public import P312.Counting
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.BigOperators

/-! Centered residues, separation, and sampling with replacement (§5.1). -/

@[expose] public section

namespace P312

open Finset

/-- The tie at half a modulus is resolved toward the positive representative. -/
def centered (p : ℕ) (t : ℤ) : ℤ :=
  let a := t % (p : ℤ)
  if 2 * a ≤ (p : ℤ) then a else a - p

theorem centered_dvd (p : ℕ) (t : ℤ) : (p : ℤ) ∣ t - centered p t := by
  have h : (p : ℤ) ∣ t - t % (p : ℤ) := by
    refine ⟨t / (p : ℤ), ?_⟩
    have := Int.emod_add_mul_ediv t (p : ℤ)
    omega
  unfold centered
  dsimp only
  split
  · exact h
  · rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact dvd_add h (dvd_refl _)

theorem centered_range {p : ℕ} (hp : 0 < p) (t : ℤ) :
    -(p : ℤ) < 2 * centered p t ∧ 2 * centered p t ≤ (p : ℤ) := by
  have hp' : (0 : ℤ) < p := by omega
  have := Int.emod_nonneg t hp'.ne'
  have := Int.emod_lt_of_pos t hp'
  unfold centered
  dsimp only
  split <;> omega

private theorem modulus_le {p : ℤ} {q : ℤ} (hd : p ∣ q) (hn : q ≠ 0) : p ≤ |q| := by
  have h := Int.natAbs_le_of_dvd_ne_zero hd hn
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs] at h
  exact (le_abs_self _).trans h

theorem centered_min {p : ℕ} (hp : 0 < p) (t a : ℤ) (ha : (p : ℤ) ∣ t - a) :
    |centered p t| ≤ |a| := by
  by_cases he : a = centered p t
  · rw [he]
  have hd := dvd_sub (centered_dvd p t) ha
  rw [sub_sub_sub_cancel_left] at hd
  have h := modulus_le hd (sub_ne_zero.mpr he)
  obtain ⟨hl, hu⟩ := centered_range hp t
  have hc : 2 * |centered p t| ≤ (p : ℤ) := by
    rcases le_total 0 (centered p t) with h' | h'
    · rw [abs_of_nonneg h']
      omega
    · rw [abs_of_nonpos h']
      omega
  linarith [abs_sub a (centered p t)]

/-- The common congruence class keeps zero out of the entire difference interval. -/
theorem separated_difference {s : ℝ} {t v : ℤ} (hne : t ≠ v)
    (hc : t % ((⌊s⌋₊ : ℤ) + 1) = v % ((⌊s⌋₊ : ℤ) + 1)) :
    s < |(t : ℝ) - v| := by
  have hd : ((⌊s⌋₊ : ℤ) + 1) ∣ t - v := Int.modEq_iff_dvd.mp hc.symm
  have h := modulus_le hd (sub_ne_zero.mpr hne)
  exact (Nat.lt_floor_add_one s).trans_le (by exact_mod_cast h)

/-- A fixed pair has few close coordinates. This works for any choices of
integer representatives, without assuming they are centered. -/
theorem close_coordinates {s u y : ℝ} (hs : 0 ≤ s) (hy : 0 < y)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime ∧ Real.exp y ≤ (p : ℝ))
    {t v : ℤ} (hne : t ≠ v)
    (hc : t % ((⌊s⌋₊ : ℤ) + 1) = v % ((⌊s⌋₊ : ℤ) + 1))
    (hu : |(t : ℝ) - v| + s ≤ Real.exp u)
    (r : ℕ → ℤ → ℤ) (hr : ∀ (p : ℕ) (a : ℤ), (p : ℤ) ∣ a - r p a) :
    ((E.filter fun p => |(r p t : ℝ) - r p v| ≤ s).card : ℝ) ≤
      (2 * s + 1) * (u / y) := by
  let D := Icc (-(⌊s⌋₊ : ℤ)) (⌊s⌋₊ : ℤ)
  let F := fun a : ℤ => E.filter fun p : ℕ => (p : ℤ) ∣ t - v - a
  have hsep := separated_difference hne hc
  have hsub : (E.filter fun p => |(r p t : ℝ) - r p v| ≤ s) ⊆ D.biUnion F := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    have hnat : (r p t - r p v).natAbs ≤ ⌊s⌋₊ := by
      apply Nat.le_floor
      simpa [Nat.cast_natAbs] using hd
    have ha : |r p t - r p v| ≤ (⌊s⌋₊ : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hnat
    refine mem_biUnion.mpr ⟨_, mem_Icc.mpr (abs_le.mp ha), mem_filter.mpr ⟨hp, ?_⟩⟩
    rw [sub_sub_sub_comm]
    exact dvd_sub (hr p t) (hr p v)
  have hF (a : ℤ) (ha : a ∈ D) : ((F a).card : ℝ) ≤ u / y := by
    have ha' : |(a : ℝ)| ≤ s := by
      refine le_trans ?_ (Nat.floor_le hs)
      exact_mod_cast abs_le.mpr (mem_Icc.mp ha)
    have hn : t - v - a ≠ 0 := by
      intro he
      have he' : (t : ℝ) - v = a := by exact_mod_cast sub_eq_zero.mp he
      rw [he'] at hsep
      exact hsep.not_ge ha'
    have hb : ((t - v - a).natAbs : ℝ) ≤ Real.exp u := by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_sub]
      exact (abs_sub _ _).trans ((add_le_add le_rfl ha').trans hu)
    apply large_prime_divisors (by omega : 0 < (t - v - a).natAbs) hb hy
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact ⟨(hE p hp).1, Int.natCast_dvd.mp hd, (hE p hp).2⟩
  have hcD : (D.card : ℝ) ≤ 2 * s + 1 := by
    have he : D.card = 2 * ⌊s⌋₊ + 1 := by
      unfold D
      rw [Int.card_Icc]
      omega
    rw [he]
    push_cast
    linarith [Nat.floor_le hs]
  have hu0 : 0 ≤ u := by
    by_contra! h
    have hF0 := hF 0 (by simp [D])
    exact (Nat.cast_nonneg _).not_gt (hF0.trans_lt (div_neg_of_neg_of_pos h hy))
  calc
    _ ≤ ((D.biUnion F).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ∑ a ∈ D, ((F a).card : ℝ) := by exact_mod_cast card_biUnion_le (s := D) (t := F)
    _ ≤ ∑ _a ∈ D, u / y := sum_le_sum hF
    _ = (D.card : ℝ) * (u / y) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcD (div_nonneg hu0 hy.le)

/-- Sampling with replacement gives the exact k-th power for every coordinate
test. The predicate can encode survival alone or survival together with closeness. -/
theorem sample_count (E : Finset ℕ) (k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    [DecidablePred (fun f : Fin k → ℕ => ∀ i, P (f i))] :
    ((Fintype.piFinset fun _ : Fin k => E).filter (fun f => ∀ i, P (f i))).card =
      (E.filter P).card ^ k := by
  rw [← Fintype.card_piFinset_const]
  congr 1
  ext f
  simp only [mem_filter, Fintype.mem_piFinset, forall_and]

end P312
