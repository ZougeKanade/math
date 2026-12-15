module

public import FixedLayers.ExclusionBridge
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Threshold lifting for projected multinomial tests

On a finite signed sample, a uniform interval discrepancy estimate controls
the same tests multiplied by bounded monotone factors. A decreasing factor
of the sum of the coordinates is handled by lowering the visibility cutoff.
The argument is finite and does not use weak convergence or a bound for the
total variation of the underlying sample.
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical Topology

namespace FixedLayers.Exclusion

variable {α : Type*} {s : Finset α} {f g : α → ℝ} {R : ℝ}

/-- A finite layer-cake estimate. No sign condition is imposed on f. -/
theorem threshold_lift (hR : 0 ≤ R) (hg : ∀ a ∈ s, g a ∈ Set.Icc (0 : ℝ) 1)
    (ht : ∀ t : ℝ, |∑ a ∈ s, if t < g a then f a else 0| ≤ R) :
    |∑ a ∈ s, f a * g a| ≤ R := by
  let A := fun t : ℝ => s.filter (fun a => t < g a)
  let F := fun t : ℝ => ∑ a ∈ s, f a * max (g a-t) 0
  have step : ∀ n : ℕ, ∀ t ≤ 1, (A t).card ≤ n → |F t| ≤ (1-t)*R := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t ht1 hn
      by_cases hne : (A t).Nonempty
      · obtain ⟨b, hb, hmin⟩ := exists_min_image (A t) g hne
        obtain ⟨hbs, hbt⟩ := mem_filter.mp hb
        have hss : A (g b) ⊂ A t := by
          refine ⟨?_, fun h => ?_⟩
          · intro a ha
            obtain ⟨has, hba⟩ := mem_filter.mp ha
            exact mem_filter.mpr ⟨has, hbt.trans hba⟩
          · exact (lt_irrefl _) (mem_filter.mp (h hb)).2
        have hi := ih _ ((card_lt_card hss).trans_le hn) (g b) (hg b hbs).2 le_rfl
        have he : F t = (g b-t) * (∑ a ∈ s, if t < g a then f a else 0) + F (g b) := by
          unfold F
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun a ha => ?_
          by_cases h : t < g a
          · have hb' := hmin a (mem_filter.mpr ⟨ha,h⟩)
            rw [ite_eq_left h, max_eq_left (sub_nonneg.mpr h.le), max_eq_left (sub_nonneg.mpr hb')]
            ring
          · have hat := le_of_not_gt h
            rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr hat),
              max_eq_right (sub_nonpos.mpr (hat.trans hbt.le))]
            ring
        rw [he]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hbt.le)]
        have hb' := mul_le_mul_of_nonneg_left (ht t) (sub_nonneg.mpr hbt.le)
        linarith
      · have hz : F t = 0 := by
          apply sum_eq_zero
          intro a ha
          have h : g a ≤ t := le_of_not_gt fun h =>
            hne ⟨a, mem_filter.mpr ⟨ha,h⟩⟩
          rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
        rw [hz, abs_zero]
        exact mul_nonneg (sub_nonneg.mpr ht1) hR
  have he : F 0 = ∑ a ∈ s, f a * g a := by
    refine sum_congr rfl fun a ha => ?_
    rw [sub_zero, max_eq_left (hg a ha).1]
  simpa only [he, sub_zero, one_mul] using step (A 0).card 0 zero_le_one le_rfl

/-- A decreasing test of the coordinate sum can only lower the cutoff.
A finite sample lets us write the new region with a strict inequality
even if the test has jumps. -/
private theorem tighten (s : Finset α) (y : α → ℝ) (F : ℝ → ℝ) (hF : Antitone F)
    (β t : ℝ) :
    ∃ γ ≤ β, ∀ a ∈ s, y a < γ ↔ y a < β ∧ t < F (y a) := by
  let bad := s.filter fun a => F (y a) ≤ t
  by_cases h : bad.Nonempty
  · obtain ⟨b, hb, hmin⟩ := exists_min_image bad y h
    refine ⟨min β (y b), min_le_left _ _, ?_⟩
    intro a ha
    rw [lt_min_iff]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro hab
      exact lt_of_not_ge fun hle => hab.not_ge (hmin a (mem_filter.mpr ⟨ha,hle⟩))
    · intro ht
      exact lt_of_not_ge fun hba => ht.not_ge ((hF hba).trans (mem_filter.mp hb).2)
  · refine ⟨β, le_rfl, fun a ha => ?_⟩
    have ht : t < F (y a) := lt_of_not_ge fun hle => h ⟨a, mem_filter.mpr ⟨ha,hle⟩⟩
    simp [ht]

variable {r : ℕ} {x : α → Vec r} {β : ℝ}

def BoxBound (s : Finset α) (f : α → ℝ) (x : α → Vec r) (β R : ℝ) : Prop :=
  ∀ γ ≤ β, ∀ W : Fin r → Set ℝ, (∀ i, (W i).OrdConnected) →
    |∑ a ∈ s, f a * boxIndicator W γ (x a)| ≤ R

private theorem boxBound_mul_coord (hR : 0 ≤ R) (h : BoxBound s f x β R)
    (i : Fin r) (F : ℝ → ℝ) (hF : Monotone F)
    (hunit : ∀ a ∈ s, F (x a i) ∈ Set.Icc (0 : ℝ) 1) :
    BoxBound s (fun a => f a * F (x a i)) x β R := by
  intro γ hγ W hW
  have htest : ∀ t : ℝ,
      |∑ a ∈ s, if t < F (x a i) then f a * boxIndicator W γ (x a) else 0| ≤ R := by
    intro t
    let V := fun j => {y : ℝ | y ∈ W j ∧ (j = i → t < F y)}
    have hv : ∀ j, (V j).OrdConnected := by
      intro j
      constructor
      intro u hu v hv z hz
      exact ⟨(hW j).out hu.1 hv.1 hz, fun he => (hu.2 he).trans_le (hF hz.1)⟩
    have he : ∀ y : Vec r, (∀ j, y j ∈ V j) ↔ (∀ j, y j ∈ W j) ∧ t < F (y i) := by
      intro y
      exact ⟨fun hm => ⟨fun j => (hm j).1, (hm i).2 rfl⟩,
        fun hm j => ⟨hm.1 j, fun hj => hj.symm ▸ hm.2⟩⟩
    apply le_trans _ (h γ hγ V hv)
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun a _ => ?_
    by_cases ht : t < F (x a i) <;> simp [boxIndicator, he, ht]
  apply le_trans _ (threshold_lift hR hunit htest)
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem boxBound_mul_sum (hR : 0 ≤ R) (h : BoxBound s f x β R)
    (F : ℝ → ℝ) (hF : Antitone F)
    (hunit : ∀ a ∈ s, F (∑ i, x a i) ∈ Set.Icc (0 : ℝ) 1) :
    BoxBound s (fun a => f a * F (∑ i, x a i)) x β R := by
  intro γ hγ W hW
  have htest : ∀ t : ℝ,
      |∑ a ∈ s, if t < F (∑ i, x a i) then f a * boxIndicator W γ (x a) else 0| ≤ R := by
    intro t
    obtain ⟨δ, hd, he⟩ := tighten s (fun a => ∑ i, x a i) F hF γ t
    apply le_trans _ (h δ (hd.trans hγ) W hW)
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun a ha => ?_
    by_cases ht : t < F (∑ i, x a i) <;> simp [boxIndicator, he a ha, ht]
  apply le_trans _ (threshold_lift hR hunit htest)
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem pow_unit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    x^k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩

/-- A visible monomial including the coordinate for the unmarked mass.
The estimate does not grow with the exponents. -/
def visibleMono (β : ℝ) (k : Counts r) (l : ℕ) (y : Vec r) : ℝ :=
  if (∑ i, y i) < β then (∏ i, y i ^ k i) * (1 - ∑ i, y i)^l else 0

theorem abs_visibleMono_le (hR : 0 ≤ R) (h : BoxBound s f x β R)
    (hx : ∀ a ∈ s, (∀ i, 0 ≤ x a i) ∧ (∑ i, x a i) ≤ 1)
    (k : Counts r) (l : ℕ) :
    |∑ a ∈ s, f a * visibleMono β k l (x a)| ≤ R := by
  have hprod : ∀ t : Finset (Fin r), BoxBound s
      (fun a => f a * ∏ i ∈ t, max (x a i) 0 ^ k i) x β R := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using h
    | @insert i t hi ih =>
      have hu : ∀ a ∈ s, max (x a i) 0 ^ k i ∈ Set.Icc (0 : ℝ) 1 := by
        intro a ha
        obtain ⟨hn, ht⟩ := hx a ha
        have hle := (single_le_sum (fun j _ => hn j) (mem_univ i)).trans ht
        rw [max_eq_left (hn i)]
        exact pow_unit ⟨hn i, hle⟩ _
      have hm : Monotone (fun z : ℝ => max z 0 ^ k i) := by
        intro a b hab
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ hab) _
      simpa only [prod_insert hi, mul_assoc, mul_left_comm, mul_comm] using
        boxBound_mul_coord hR ih i _ hm hu
  have hm : Antitone (fun z : ℝ => max (1-z) 0 ^ l) := by
    intro a b hab
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith)) _
  have hu : ∀ a ∈ s, max (1 - ∑ i, x a i) 0 ^ l ∈ Set.Icc (0 : ℝ) 1 := by
    intro a ha
    obtain ⟨hn, ht⟩ := hx a ha
    rw [max_eq_left (sub_nonneg.mpr ht)]
    exact pow_unit ⟨sub_nonneg.mpr ht, sub_le_self _ (sum_nonneg fun i _ => hn i)⟩ _
  have hb := boxBound_mul_sum hR (hprod univ) _ hm hu
  apply le_trans _ (hb β le_rfl (fun _ => Set.univ) (fun _ => inferInstance))
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hn, ht⟩ := hx a ha
  have he : ∀ i, max (x a i) 0 = x a i := fun i => max_eq_left (hn i)
  by_cases hβ : (∑ i, x a i) < β <;>
    simp [visibleMono, boxIndicator, hβ, he, max_eq_left (sub_nonneg.mpr ht), mul_assoc]

end FixedLayers.Exclusion

namespace FixedLayers.Exclusion

variable {N K Q r B : ℕ} {C R η β θ : ℝ} {w : ℕ → ℝ}

/-- Index each projected point by its source and its ordered coordinates. -/
abbrev Atom (N r : ℕ) := Σ p : ℕ, Fin r ↪ Fin (N-p).primeFactors.card

def atoms (K N r : ℕ) (Y η : ℝ) : Finset (Atom N r) :=
  (atTarget K Y η N).sigma fun p =>
    (univ : Finset (Fin r ↪ Fin (N-p).primeFactors.card))

def projected (order : Ordering) (a : Atom N r) : Vec r :=
  orderedCoord (N-a.1) (order (N-a.1)) ∘ a.2

theorem empirical_eq_atoms (order : Ordering) (N K : ℕ) (w : ℕ → ℝ)
    (Y η : ℝ) (f : Vec r → ℝ) :
    empirical order K N w (doubleWindow Y N) η f =
      ∑ a ∈ atoms K N r Y η, (w a.1-1) * f (projected order a) := by
  rw [empirical_eq_atTarget, atoms, sum_sigma]
  simp only [projects, projected, mul_sum]

theorem projected_subprob (order : Ordering) {Y : ℝ} {a : Atom N r}
    (ha : a ∈ atoms K N r Y η) :
    (∀ i, 0 ≤ projected order a i) ∧ (∑ i, projected order a i) ≤ 1 := by
  have hret : retained K (N-a.1) (doubleWindow Y N) η :=
    (mem_filter.mp (mem_sigma.mp ha).1).2.2
  have hs := orderedCoord_mem_simplex hret.1 hret.2.2.1 (order (N-a.1))
  refine ⟨fun i => (hs.1 (a.2 i)).le, ?_⟩
  unfold projected
  simp only [Function.comp_apply]
  rw [← sum_image a.2.injective.injOn]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => (hs.1 i).le)).trans_eq hs.2

/-- Uniform extension of the box bound to visible monomials, with no
additional cost and no restriction on their exponents. -/
theorem abs_empirical_visibleMono_le (order : Ordering) {Y : ℝ}
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hgap : β + K*η ≤ θ)
    (hC : 0 ≤ C) (hw : Admissible K N C w)
    (hQ : 1 ≤ Q) (hr : RowsAt N (level N θ) Q w R)
    (hB : 0 < B) (hsize : ∀ m ∈ doubleWindow Y N, 1 < m → (B : ℝ) < (m : ℝ)^η)
    (k : Counts r) (l : ℕ) :
    |empirical order K N w (doubleWindow Y N) η (visibleMono β k l)| ≤
      (K : ℝ)^r * R + ((N : ℝ)/B)*((C+1)*(K : ℝ)^r) := by
  have hR : 0 ≤ R := by
    obtain ⟨e, he, hsum⟩ := hr
    exact (sum_nonneg fun d hd => (he d hd).1).trans hsum
  rw [empirical_eq_atoms]
  apply abs_visibleMono_le (by positivity) _ (fun _ ha => projected_subprob order ha)
  intro γ hγ W hW
  rw [← empirical_eq_atoms]
  exact abs_empirical_box_le order hη hθ
    ((add_le_add hγ le_rfl).trans hgap) hC hw hQ hr (doubleWindow_interval Y N)
    hW hB hsize

theorem tendsto_signed_visibleMono {c b : ℝ} {E : ℝ → Finset ℕ}
    {u : ℝ → ℕ → ℕ → ℝ}
    (hη : 0 < η) (hθ : 0 ≤ θ) (hgap : β + K*η ≤ θ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hf : ∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (u Y))
    (order : Ordering) (k : Counts r) (l : ℕ) :
    Tendsto (fun Y => (Real.log Y ^ 2 / Y^2) *
      signedMass K Y η (E Y) (u Y) (fun m =>
        projects (visibleMono β k l) (orderedCoord m (order m)))) atTop (𝓝 0) := by
  let a := 3 * ((K : ℝ)^r * c + 2 * ((C+1)*(K : ℝ)^r))
  have hlim : Tendsto (fun Y : ℝ => a / Real.log Y ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      Real.tendsto_log_atTop)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_cutoff hη, hf] with Y hY hl hs hg
  have hy : 0 < Y := by linarith
  have hx : 0 < Real.log Y := by linarith
  let M := (K : ℝ)^r * (c*Y/Real.log Y^4) +
    (2*Y/Real.log Y^4)*((C+1)*(K : ℝ)^r)
  have hM : 0 ≤ M := by unfold M; positivity
  have he : Real.log Y ^ 4 ≤ (⌈Real.log Y ^ 4⌉₊ : ℝ) := Nat.le_ceil _
  have hp : 0 < ⌈Real.log Y ^ 4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log Y ^ 2 / Y^2), signed_projects_eq]
  have heq : (Real.log Y ^ 2 / Y^2) * (3*Y*M) = a / Real.log Y^2 := by
    unfold M a
    field_simp
  rw [← heq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (target_card_le hY (E Y)) hM)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun N hN => ?_
  obtain ⟨ht, hn⟩ := mem_sdiff.mp hN
  obtain ⟨ha, hr⟩ := hg.2 N ht hn
  apply (abs_empirical_visibleMono_le order hη.le hθ hgap hC ha (period_one_pos hY hl ht)
    hr hp (fun m hm _ => hs N m hm) k l).trans
  have hn' := (mem_filter.mp ht).2.2.2.le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div₀ (by positivity) hn' (by positivity) he) (by positivity))

end FixedLayers.Exclusion

namespace FixedLayers.Exclusion

variable {K r : ℕ} {η β θ : ℝ}

/-- The first slot is the total mass of unmarked coordinates.
This is the ordinary multinomial basis on the chart, cut to the visible region. -/
def visibleBern (β : ℝ) (k : Counts (r+1)) (x : Vec r) : ℝ :=
  if (∑ i, x i) < β then (Nat.multinomial univ k : ℝ) *
    ∏ i, chart x i ^ k i else 0

theorem visibleBern_eq (β : ℝ) (k : Counts (r+1)) (x : Vec r) :
    visibleBern β k x =
      (Nat.multinomial univ k : ℝ) * visibleMono β (fun i => k i.succ) (k 0) x := by
  by_cases h : (∑ i, x i) < β
  · simp only [visibleBern, visibleMono, ite_eq_left h, Fin.prod_univ_succ, chart,
      Fin.cons_zero, Fin.cons_succ]
    ring
  · simp [visibleBern, visibleMono, h]

theorem signed_bern_eq (K : ℕ) (Y η β : ℝ) (E : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (order : Ordering) (k : Counts (r+1)) :
    signedMass K Y η E w
        (fun m => projects (visibleBern β k) (orderedCoord m (order m))) =
      (Nat.multinomial univ k : ℝ) * signedMass K Y η E w
        (fun m => projects (visibleMono β (fun i => k i.succ) (k 0))
          (orderedCoord m (order m))) := by
  simp only [signedMass, projects, visibleBern_eq, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- One choice of actual weights supplies all fixed-degree visible
multinomial tests. No claim of convergence uniform in the degree is needed. -/
theorem arithmetic_visibleBern (ha : Arithmetic K θ) (hη : 0 < η) (hgap : β + K*η ≤ θ) :
    ∃ C c b : ℝ, 0 < C ∧ 0 < c ∧ 0 < b ∧
      ∃ (E : ℝ → Finset ℕ) (w : ℝ → ℕ → ℕ → ℝ),
        (∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y)) ∧
        ∀ (order : Ordering) (r : ℕ) (k : Counts (r+1)),
          Tendsto (fun Y => (Real.log Y ^ 2 / Y^2) *
            signedMass K Y η (E Y) (w Y) (fun m =>
              projects (visibleBern β k) (orderedCoord m (order m)))) atTop (𝓝 0) := by
  obtain ⟨C,c,b,hC,hc,hb,E,w,hf⟩ := arithmetic_family ha
  refine ⟨C,c,b,hC,hc,hb,E,w,hf,?_⟩
  intro order r k
  have h := (tendsto_signed_visibleMono hη ha.1.1.le hgap hC.le hc.le hf order
    (fun i => k i.succ) (k 0)).const_mul (Nat.multinomial univ k : ℝ)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun Y => ?_)
  dsimp only
  rw [signed_bern_eq]
  exact mul_left_comm _ _ _

end FixedLayers.Exclusion
