module

public import FixedLayers.ExclusionReference
public import FixedLayers.ExclusionTests
public import FixedLayers.BernsteinGrid
public import FixedLayers.Repair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sampling an arbitrary change on the reflected source -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology Classical
namespace FixedLayers.Empirical
open Exclusion Sampling

variable {K m n r : ℕ} {Y η h α β a : ℝ} {f : Vec r → ℝ}

def polyLift (n : ℕ) (α : ℝ) (f : Vec r → ℝ) (y : Vec r) : ℝ :=
  ∑ k ∈ allCounts (r+1) n, visibleBern α k y * f (point n k ∘ Fin.succEmb r)

theorem polyLift_eq {x : Vec m} (hx : x ∈ simplex m) (e : Fin r ↪ Fin m)
    (hf : TestAt β f) :
    polyLift n α f (x ∘ e) = lifted n α f (x ∘ e) := by
  have hu := expected_le_one hx e hf (n := n)
  rw [expected_marked hx] at hu
  obtain ⟨hl,hh⟩ := abs_le.mp hu
  unfold lifted
  split
  · rename_i hlt
    rw [min_eq_right hh, max_eq_right hl]
    simp only [polyLift, visibleBern, ite_eq_left hlt, expected, Bernstein.bern]
  · rename_i hge
    simp only [polyLift, visibleBern, ite_eq_right hge, zero_mul, sum_const_zero]

def fullAverage {m : ℕ} (x : Vec m) (k : Counts m) : ℝ :=
  projects (Bernstein.bern k) x / (m.factorial : ℝ)

theorem average_error (hn : 0 < n) {x : Vec m} (hx : x ∈ simplex m)
    (hs : ∀ i, η ≤ x i) (hh : 0 ≤ h) (ha : 0 < a) (hgap : h + 2*a ≤ η)
    (hβ : 0 ≤ β) (hsep : β + 2*a ≤ α) (hf : TestAt β f) :
    |(∑ k ∈ kept m n h, fullAverage x k * projects f (point n k)) -
      projects (polyLift n α f) x| ≤ rowFactor m r * Real.exp (-(a^2)*n) := by
  let L := rowFactor m r * Real.exp (-(a^2)*n)
  let v := projects (polyLift n α f) x
  let t (e : Fin m ↪ Fin m) :=
    ∑ k ∈ kept m n h, Bernstein.bern k (x ∘ e) * projects f (point n k)
  have hv : v = projects (lifted n α f) x :=
    sum_congr rfl (fun e _ => polyLift_eq hx e hf)
  have he (e : Fin m ↪ Fin m) : |t e - v| ≤ L := by
    let σ := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective,rfl⟩)
    have hx' : x ∘ σ ∈ simplex m := ⟨fun i => hx.1 _, (σ.sum_comp x).trans hx.2⟩
    rw [hv, ← perm_projects σ]
    exact projected_error hn hx' (fun i => hs _) hh ha hgap hβ hsep hf
  have hcard : (Fintype.card (Fin m ↪ Fin m) : ℝ) = m.factorial := by
    simp [Fintype.card_embedding_eq, Nat.descFactorial_self]
  have hpos : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have heq : (∑ k ∈ kept m n h, fullAverage x k * projects f (point n k)) =
      (∑ e, t e) / (m.factorial : ℝ) := by
    simp only [fullAverage, projects, div_mul_eq_mul_div, sum_mul, ← sum_div, t]
    rw [sum_comm]
  change |(∑ k ∈ kept m n h, fullAverage x k * projects f (point n k)) - v| ≤ L
  rw [heq, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hh' := (abs_sum_le_sum_abs (s := univ) (f := fun e => t e - v)).trans
    (sum_le_sum fun e _ => he e)
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, mul_comm] using hh'

def sampleTest (o : Exclusion.Ordering) (K n : ℕ) (h : ℝ) (f : Vec r → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range K, ∑ k ∈ kept (j+1) n h, symmetricTest o k m * projects f (point n k)

theorem sample_eq (o : Exclusion.Ordering) (hm : 0 < m.primeFactors.card) (hu : m.primeFactors.card ≤ K) :
    sampleTest o K n h f m =
      ∑ k ∈ kept m.primeFactors.card n h,
        fullAverage (orderedCoord m (o m)) k * projects f (point n k) := by
  unfold sampleTest
  rw [sum_eq_single_of_mem (m.primeFactors.card-1) (mem_range.mpr (by omega))]
  · have H (l : ℕ) (hl : m.primeFactors.card = l) :
        (∑ k ∈ kept l n h, symmetricTest o k m * projects f (point n k)) =
          ∑ k ∈ kept m.primeFactors.card n h,
            fullAverage (orderedCoord m (o m)) k * projects f (point n k) := by
      subst l
      simp only [symmetricTest, ite_true, fullAverage]
    exact H _ (by omega)
  · intro j _ hj
    have hne : m.primeFactors.card ≠ j+1 := by omega
    simp [symmetricTest, hne]

def cost (K r : ℕ) : ℝ := ∑ j ∈ range (K+1), rowFactor j r

theorem cost_nonneg (K r : ℕ) : 0 ≤ cost K r :=
  sum_nonneg fun _ _ => by unfold rowFactor; positivity

theorem sample_error (o : Exclusion.Ordering) (hn : 0 < n) {I : Set ℕ} (hm : retained K m I η)
    (hh : 0 ≤ h) (ha : 0 < a) (hgap : h + 2*a ≤ η)
    (hβ : 0 ≤ β) (hsep : β + 2*a ≤ α) (hf : TestAt β f) :
    |sampleTest o K n h f m - projects (polyLift n α f) (orderedCoord m (o m))| ≤
      cost K r * Real.exp (-(a^2)*n) := by
  obtain ⟨hm,_,hsq,hK,hs⟩ := hm
  have hx := orderedCoord_mem_simplex hm hsq (o m)
  have hp : 0 < m.primeFactors.card := by
    by_contra! h
    have he := hx.2
    let _ : IsEmpty (Fin m.primeFactors.card) := ⟨fun i => (Nat.not_lt_of_ge (Nat.zero_le i.val)) (i.isLt.trans_le h)⟩
    simp at he
  rw [sample_eq o hp hK]
  refine (average_error hn hx ((rough_iff_min_coord _ _ _).mp hs) hh ha hgap hβ hsep hf).trans ?_
  exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => rowFactor j r)
    (fun _ _ => by unfold rowFactor; positivity) (mem_range.mpr (Nat.lt_succ_of_le hK)))
    (Real.exp_pos _).le

def scale (Y : ℝ) := 100 * (Real.log Y ^ 2 / Y^2)

def rawGrid (o : Exclusion.Ordering) (K n : ℕ) (Y η h : ℝ) (E : Finset ℕ)
    (w : ℕ → ℕ → ℝ) : GridWeights := fun j k =>
  if k ∈ kept j n h then
    scale Y * signedMass K Y η E w (symmetricTest o k)
  else 0

theorem raw_row_eq (o : Exclusion.Ordering) (hh : 0 < h) (E : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    gridRow K n (rawGrid o K n Y η h E w) f =
      scale Y * signedMass K Y η E w (sampleTest o K n h f) := by
  have hx (j : ℕ) :
      (∑ k ∈ gridPoints j n, rawGrid o K n Y η h E w j k * projects f (point n k)) =
        ∑ k ∈ kept j n h, scale Y * signedMass K Y η E w (symmetricTest o k) *
          projects f (point n k) := by
    rw [← sum_subset (kept_subset_grid (m := j) (n := n) hh)
      (f := fun k => rawGrid o K n Y η h E w j k * projects f (point n k))
      (fun k _ hk => by simp [rawGrid,hk])]
    exact sum_congr rfl fun k hk => by simp [rawGrid,hk]
  simp only [gridRow, hx, sampleTest, signedMass, mul_sum, sum_mul]
  conv_rhs =>
    arg 2
    ext N
    rw [sum_comm]
  rw [sum_comm (s := targets Y \ E)]
  apply sum_congr rfl
  intro j _
  conv_rhs =>
    arg 2
    ext N
    rw [sum_comm]
  rw [sum_comm (s := targets Y \ E)]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro N _
  apply sum_congr rfl
  intro p _
  ring

end FixedLayers.Empirical
namespace FixedLayers.Empirical
open Exclusion Sampling

variable {K m n r : ℕ} {Y η h α β a C : ℝ} {f : Vec r → ℝ}

theorem signed_error (hY : 4 ≤ Y) (hs : ∀ m, inWindow Y m → 2 < (m : ℝ)^η)
    (hC : 0 ≤ C) {E : Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hw : ∀ N ∈ targets Y \ E, Admissible K N C (w N))
    {F G : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (he : ∀ m I, retained K m I η → |F m - G m| ≤ D) :
    |signedMass K Y η E w F - signedMass K Y η E w G| ≤
      ((sources Y).card : ℝ) * ((complements K Y η).card : ℝ) * ((C+1)*D) := by
  have hc : ∑ N ∈ targets Y, ∑ _p ∈ atTarget K Y η N, ((C+1)*D) =
      ((sources Y).card : ℝ) * ((complements K Y η).card : ℝ) * ((C+1)*D) := by
    simpa [mul_assoc] using full_reference (K := K) hY hs (fun _ => (C+1)*D)
  rw [← hc, signedMass, signedMass, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ =>
      sum_nonneg fun _ _ => mul_nonneg (by linarith) hD)))
  intro N hN
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p hp
  obtain ⟨hp,hpr,hm⟩ := mem_filter.mp hp
  obtain ⟨hl,hu,_⟩ := hw N hN p (mem_range.mp hp) hpr
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (he _ _ hm)
    (abs_nonneg _) (by linarith)

def moment (o : Exclusion.Ordering) (K : ℕ) (Y η α : ℝ) (E : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (k : Counts (r+1)) : ℝ :=
  scale Y * signedMass K Y η E w (fun m =>
    projects (visibleBern α k) (orderedCoord m (o m)))

theorem poly_row (o : Exclusion.Ordering) (E : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    scale Y * signedMass K Y η E w (fun m =>
      projects (polyLift n α f) (orderedCoord m (o m))) =
      ∑ k ∈ allCounts (r+1) n, moment o K Y η α E w k * f (point n k ∘ Fin.succEmb r) := by
  simp only [moment, polyLift, signedMass, projects, mul_sum, sum_mul]
  conv_lhs =>
    arg 2
    ext N
    arg 2
    ext p
    rw [sum_comm]
  conv_lhs =>
    arg 2
    ext N
    rw [sum_comm]
  rw [sum_comm (s := targets Y \ E)]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro N _
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro e _
  ring

theorem raw_bound (o : Exclusion.Ordering) (hn : 0 < n) (hY : 4 ≤ Y)
    (hs : ∀ m, inWindow Y m → 2 < (m : ℝ)^η) (hC : 0 ≤ C)
    {E : Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hw : ∀ N ∈ targets Y \ E, Admissible K N C (w N))
    (hh : 0 < h) (ha : 0 < a) (hgap : h + 2*a ≤ η)
    (hβ : 0 ≤ β) (hsep : β + 2*a ≤ α) (hf : TestAt β f) :
    |gridRow K n (rawGrid o K n Y η h E w) f| ≤
      scale Y * ((sources Y).card : ℝ) * ((complements K Y η).card : ℝ) *
        ((C+1)*cost K r*Real.exp (-(a^2)*n)) +
      ∑ k ∈ allCounts (r+1) n, |moment o K Y η α E w k| := by
  let F := sampleTest o K n h f
  let G := fun m => projects (polyLift n α f) (orderedCoord m (o m))
  let S := signedMass K Y η E w
  have hp : 0 ≤ scale Y := by unfold scale; positivity
  have hd := signed_error (K := K) hY hs hC hw
    (mul_nonneg (cost_nonneg K r) (Real.exp_pos (-(a^2)*(n:ℝ))).le)
    (F := F) (G := G) (fun _ _ hm => sample_error o hn hm hh.le ha hgap hβ hsep hf)
  have hg : |scale Y * S G| ≤ ∑ k ∈ allCounts (r+1) n, |moment o K Y η α E w k| := by
    change |scale Y * signedMass K Y η E w (fun m =>
      projects (polyLift n α f) (orderedCoord m (o m)))| ≤ _
    rw [poly_row]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro k _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf.1 _)
  rw [raw_row_eq o hh]
  change |scale Y * S F| ≤ _
  rw [show scale Y * S F = scale Y * (S F - S G) + scale Y * S G by ring]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ hg
  rw [abs_mul, abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left hd hp).trans (le_of_eq (by ring))

/-- A finite family of moments suffices at each fixed denominator. -/
def MomentLimits (o : Exclusion.Ordering) (K : ℕ) (η α : ℝ) (E : ℝ → Finset ℕ)
    (w : ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ r (k : Counts (r+1)), Tendsto (fun Y => moment o K Y η α (E Y) (w Y) k)
    atTop (𝓝 0)

theorem moment_limits {θ : ℝ} (ha : Arithmetic K θ) (hη : 0 < η) (hgap : α + K*η ≤ θ)
    (o : Exclusion.Ordering) :
    ∃ C c b : ℝ, 0 < C ∧ 0 < c ∧ 0 < b ∧
      ∃ (E : ℝ → Finset ℕ) (w : ℝ → ℕ → ℕ → ℝ),
        (∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y)) ∧
        MomentLimits o K η α E w := by
  obtain ⟨C,c,b,hC,hc,hb,E,w,hw,ht⟩ := arithmetic_visibleBern ha hη hgap
  refine ⟨C,c,b,hC,hc,hb,E,w,hw,?_⟩
  intro r k
  simpa only [moment, scale, mul_assoc, mul_zero] using (ht o r k).const_mul (100 : ℝ)

theorem eventually_rows (o : Exclusion.Ordering) {θ c b M : ℝ} (hη : 0 < η)
    (hC : 0 ≤ C) (hh : 0 < h) (ha : 0 < a) (hgap : h + 2*a ≤ η)
    (hβ : 0 ≤ β) (hsep : β + 2*a ≤ α)
    {E : ℝ → Finset ℕ} {w : ℝ → ℕ → ℕ → ℝ}
    (hw : ∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y))
    (hm : MomentLimits o K η α E w)
    (hmass : ∀ᶠ Y : ℝ in atTop, (Real.log Y ^ 2 / Y^2) *
      ((sources Y).card : ℝ) * ((complements K Y η).card : ℝ) ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ Y : ℝ in atTop,
      ∀ r < K, ∀ f : Vec r → ℝ, TestAt β f →
        |gridRow K n (rawGrid o K n Y η h (E Y) (w Y)) f| ≤ 1/(2*n) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ r ∈ range K,
      400*M*(C+1)*cost K r*Real.exp (-(a^2)*n) ≤ 1/(n : ℝ) := by
    apply (eventually_all_finset _).mpr
    intro r _
    filter_upwards [eventually_absorb (400*M*(C+1)*cost K r) ha,
      eventually_inverse (show 0 < a^2/2 by positivity)] with n h₁ h₂
    exact h₁.trans h₂
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hn hp
  have hn' : 0 < (n : ℝ) := by positivity
  have ht : ∀ᶠ Y in atTop, ∀ r ∈ range K,
      (∑ k ∈ allCounts (r+1) n, |moment o K Y η α (E Y) (w Y) k|) ≤ 1/(4*n) := by
    apply (eventually_all_finset _).mpr
    intro r _
    have hl : Tendsto (fun Y => ∑ k ∈ allCounts (r+1) n,
        |moment o K Y η α (E Y) (w Y) k|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (allCounts (r+1) n) (fun k _ => (hm r k).abs)
    exact hl.eventually_le_const (by positivity)
  filter_upwards [hw, hmass, ht, eventually_ge_atTop (4 : ℝ), eventually_pair_size hη]
    with Y hy hM ht hY hs
  intro r hr f hf
  have hd := raw_bound o hp hY hs hC
    (E := E Y) (w := w Y)
    (fun N hN => (hy.2 N (mem_sdiff.mp hN).1 (mem_sdiff.mp hN).2).1)
    hh ha hgap hβ hsep hf
  have hs' : scale Y * ((sources Y).card : ℝ) * ((complements K Y η).card : ℝ) ≤ 100*M := by
    unfold scale
    linarith
  have hu := mul_le_mul_of_nonneg_right hs'
    (mul_nonneg (mul_nonneg (by linarith : 0 ≤ C+1) (cost_nonneg K r))
      (Real.exp_pos (-(a^2)*(n:ℝ))).le)
  refine hd.trans ((add_le_add hu (ht r (mem_range.mpr hr))).trans ?_)
  have he := hn r (mem_range.mpr hr)
  rw [show 1/(4*(n:ℝ)) = (1/(n:ℝ))/4 by field_simp,
      show 1/(2*(n:ℝ)) = (1/(n:ℝ))/2 by field_simp]
  linarith

end FixedLayers.Empirical
