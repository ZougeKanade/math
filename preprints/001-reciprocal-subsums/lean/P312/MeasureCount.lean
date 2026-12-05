module

public import P312.MeasureCountParams
public import P312.Dimension
public import P312.Sampling
public import P312.Packing

/-! A finite cover for the frequencies in §5.1, uniform in both prime ranges.
The centers are integer floors, so no nearest-integer tie convention is needed. -/

@[expose] public section

namespace P312

open Finset
open scoped Real Classical

private def eligible (E : Finset ℕ) (H : ℝ) (a : ℕ) : Prop :=
  E.card ≤ 2 * (E.filter fun p => |(centered p a : ℝ)| ≤ H+1).card

private theorem round_eligible {E : Finset ℕ} (hp : ∀ p ∈ E, p.Prime)
    {H t : ℝ} (ht : 0 ≤ t) (hc : E.card ≤ 2 * (closePrimes E t H).card) :
    eligible E H ⌊t/(2*π)⌋₊ ∧ |t/(2*π) - (⌊t/(2*π)⌋₊ : ℝ)| ≤ 1 := by
  let a := ⌊t/(2*π)⌋₊
  have hlo : (a : ℝ) ≤ t/(2*π) := Nat.floor_le (by positivity)
  have hhi : t/(2*π) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨hc.trans (Nat.mul_le_mul_left _ (card_le_card ?_)), abs_le.mpr ⟨by linarith, by linarith⟩⟩
  intro p h
  obtain ⟨h, k, hk⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨h, ?_⟩
  have hm := centered_min (hp p h).pos a ((a : ℤ) - k*p) (by
    rw [sub_sub_cancel]
    exact dvd_mul_left _ _)
  have hm' : |(centered p a : ℝ)| ≤ |(a : ℝ) - k*p| := by exact_mod_cast hm
  apply hm'.trans
  obtain ⟨hl, hu⟩ := abs_le.mp hk
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem class_count {Q : Finset ℕ} {n m : ℕ} (hn : 0 < n)
    (h : ∀ i ∈ range n, (Q.filter fun a => a % n = i).card < m) :
    Q.card ≤ n*m := by
  let F := fun i => Q.filter fun a => a % n = i
  have hs : Q ⊆ (range n).biUnion F := by
    intro a ha
    exact mem_biUnion.mpr ⟨a % n, mem_range.mpr (Nat.mod_lt _ hn), mem_filter.mpr ⟨ha,rfl⟩⟩
  have hb := card_biUnion_le_card_mul (range n) F m (fun i hi => (h i hi).le)
  simpa using (card_le_card hs).trans hb

private theorem pack_sample {k d M T : ℕ} {P H s : ℝ} (f : Fin k → ℕ)
    (hp : ∀ j, P ≤ (f j : ℝ)) (hp0 : 0 < P) (hH : 0 ≤ H) (hs : 0 < s)
    (hsmall : 96 * (k : ℝ) * (d : ℝ)^2 * ((M : ℝ) * (H+1))^4 < P^4)
    (hlarge : 2 * (2 * (d * (M * T)) + 1) ≤ (2 * M + 1)^d)
    (U : Finset ℕ) (hu : ∀ a ∈ U, a ≤ T)
    (hok : ∀ a ∈ U, ∀ j, |(centered (f j) a : ℝ)| ≤ H+1)
    (hsep : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      ¬∀ j, |(centered (f j) a : ℝ) - centered (f j) b| ≤ s) :
    (U.card : ℝ) ≤ (1+2*(H+1)/s)^d := by
  let v := fun (a : ℕ) (j : Fin k) => (centered (f j) a : ℝ)
  refine sampled_packing U v (by linarith) hs hok ?_ ?_
  · intro a ha b hb hne
    simpa only [v, not_forall, not_le] using hsep a ha b hb hne
  · have he : v '' (U : Set ℕ) = Set.range (fun a : U => v a) := by
      ext w
      simp
    rw [he]
    apply le_of_lt
    apply residue_dimension (M := M) (T := T) (t := fun a : U => (a.val : ℤ))
      (r := fun a j => centered (f j) a.val) (p := f) (H := H+1)
      (fun a j => centered_dvd _ _) _ hp hp0 (fun a => hok a a.property) _ hlarge
    · intro a
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast hu a a.property
    · simpa only [Fintype.card_fin] using hsmall

/-- Uniform finite cover, with no unproved analytic or combinatorial inputs. -/
theorem frequency_cover : FrequencyCover := by
  intro B hB
  refine ⟨1048576*B, ?_⟩
  intro A hA
  obtain ⟨X, hx⟩ := prime_range_large A
  obtain ⟨Y, hy⟩ := dimension_small_eventually B hB
  refine ⟨max 1000 (max X Y), ?_⟩
  intro x hx' h P hr E hcard hE H hlo hhi
  obtain ⟨hx1000, hx'⟩ := max_le_iff.mp hx'
  obtain ⟨hxX, hxY⟩ := max_le_iff.mp hx'
  obtain ⟨hx1, _, hh, hxh, hah, _, hp⟩ := hx x hxX h P hr
  have hA1 : 1 ≤ A := by linarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  have hhx : h ≤ x := by nlinarith
  have hH : 0 ≤ H := le_trans (by positivity) hlo
  have hp0 := (Real.exp_pos _).trans_le hp
  have hEc : A*h^2 ≤ (E.card : ℝ) := by rw [hcard]; exact Nat.le_ceil _
  have hE0 : 0 < E.card := by
    exact_mod_cast (show (0 : ℝ) < E.card from lt_of_lt_of_le (by positivity) hEc)
  let z := H/(A*h/128)
  let s := (A*h/128)/(16*z)
  let k := ⌈200*h⌉₊
  let d := ⌈24*h⌉₊
  let M := ⌊Real.exp (x/(6*h))⌋₊
  let T := ⌊Real.exp (3*x)⌋₊
  obtain ⟨hz, hs, hsu, hsize, hratio, hnear⟩ :=
    separation_parameters hB hA hh hx1 hhx hxh hlo hhi
  change 1 ≤ z at hz
  change 1 ≤ s at hs
  have hs0 : 0 < s := by linarith
  have hz0 : 0 < z := by linarith
  obtain ⟨m, hbig, hsmall, htotal⟩ := sample_threshold hh1 hz hs0.le hsu
  let Q := (range (T+1)).filter (eligible E H)
  have hQT (a) (ha : a ∈ Q) : a ≤ T :=
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1)
  have hQx (a) (ha : a ∈ Q) : (a : ℝ) ≤ Real.exp (3*x) :=
    (Nat.cast_le.mpr (hQT a ha)).trans (Nat.floor_le (Real.exp_pos _).le)
  refine ⟨Q, ?_, ?_⟩
  · suffices Q.card ≤ (⌊s⌋₊+1)*m by
      exact le_trans (by exact_mod_cast this) htotal
    apply class_count (Nat.succ_pos _)
    intro i _
    let S := Q.filter fun a => a % (⌊s⌋₊+1) = i
    let ok := fun (a p : ℕ) => |(centered p a : ℝ)| ≤ H+1
    let near := fun (a b p : ℕ) => |(centered p a : ℝ) - centered p b| ≤ s
    have hSQ : S ⊆ Q := filter_subset _ _
    refine sample_class_bound S E k m ok near (D := 128*z) (P := (128*z^2)^d)
      (by positivity) hE0 (fun a ha => (mem_filter.mp (hSQ ha)).2) ?_ ?_ hbig hsmall
    · intro a ha b hb hne
      have hc : a % (⌊s⌋₊+1) = b % (⌊s⌋₊+1) :=
        (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      have hsize' : |((a : ℤ) : ℝ) - ((b : ℤ) : ℝ)| + s ≤ Real.exp (4*x) := by
        push_cast
        refine (add_le_add ?_ le_rfl).trans hsize
        exact abs_le.mpr ⟨by linarith [hQx b (hSQ hb), Nat.cast_nonneg (α := ℝ) a],
          by linarith [hQx a (hSQ ha), Nat.cast_nonneg (α := ℝ) b]⟩
      have hc' : (a : ℤ) % ((⌊s⌋₊ : ℤ)+1) = (b : ℤ) % ((⌊s⌋₊ : ℤ)+1) := by
        exact_mod_cast hc
      have hbnd := close_coordinates hs0.le (div_pos hx0 hh0) E
        (fun p hpe => ⟨(hE p hpe).1, hp.trans (hE p hpe).2⟩)
        (by exact_mod_cast hne) hc' hsize' centered centered_dvd
      exact hbnd.trans (hnear.trans (div_le_div_of_nonneg_right hEc (by positivity)))
    · intro f hf U hu hok hsep
      have hpf := fun j => (hE (f j) (Fintype.mem_piFinset.mp hf j)).2
      have hpack := pack_sample (k := k) (d := d) (M := M) (T := T)
        f hpf hp0 hH hs0 (hy x hxY h P hr H hH hhi) (dimension_large hx1000 hh1 hhx)
        U (fun a ha => hQT a (hSQ (hu ha))) hok hsep
      exact hpack.trans (pow_le_pow_left₀ (by positivity) hratio _)
  · intro t ht htx hc
    obtain ⟨he, ha⟩ := round_eligible (fun p hp => (hE p hp).1) ht hc
    refine ⟨_, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ?_), he⟩, ha⟩
    apply Nat.floor_mono
    exact (div_le_self ht (by linarith [Real.two_le_pi] : 1 ≤ 2*π)).trans htx

end P312
