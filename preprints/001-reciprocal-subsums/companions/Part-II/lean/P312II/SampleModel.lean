module
public import P312II.SampleBasic
public import P312II.BumpTail
public import Mathlib.Data.Int.NatAbs

/-! Finite sample-domain model for the simultaneous-residue construction. -/

@[expose] public section
open scoped BigOperators Classical

namespace P312II
noncomputable section

/-- The finite type of the selected prime columns. -/
abbrev PCols (P : Finset ℕ) := {p : ℕ // p ∈ P}

/-- The set of values of an ordered sample without replacement. -/
def embRange (P : Finset ℕ) {m : ℕ} (S : Fin m ↪ PCols P) : Finset ℕ :=
  Finset.univ.image (fun i => (S i).val)

lemma embRange_subset (P : Finset ℕ) {m : ℕ} (S : Fin m ↪ PCols P) :
    embRange P S ⊆ P := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  exact (S i).2

lemma mem_embRange_iff (P : Finset ℕ) {m : ℕ} (S : Fin m ↪ PCols P) (p : ℕ) :
    p ∈ embRange P S ↔ ∃ i, (S i).val = p := by
  simp [embRange]

lemma card_embRange (P : Finset ℕ) {m : ℕ} (S : Fin m ↪ PCols P) :
    (embRange P S).card = m := by
  rw [embRange, Finset.card_image_of_injective _ (fun i j h => S.injective (Subtype.ext h))]
  simp

lemma embRange_subtype_eq (P : Finset ℕ) {m : ℕ} (S : Fin m ↪ PCols P) :
    (embRange P S) = (Finset.univ.image S).map (Function.Embedding.subtype _) := by
  ext p
  simp [embRange]

/-- One independent difference of two uniform integers in `{0,...,h}`. -/
abbrev Inc (h : ℕ) := Fin (h + 1) × Fin (h + 1)

def incDelta (h : ℕ) (z : Inc h) : ℤ := (z.1.val : ℤ) - (z.2.val : ℤ)

lemma incDelta_natAbs_le (h : ℕ) (z : Inc h) : (incDelta h z).natAbs ≤ h := by
  by_cases hle : z.2.val ≤ z.1.val
  · rw [incDelta, Int.natAbs_natCast_sub_natCast_of_ge hle]
    have h1 : z.1.val ≤ h := Nat.le_of_lt_succ z.1.isLt
    have h2 : z.2.val ≤ h := Nat.le_of_lt_succ z.2.isLt
    omega
  · have hle' : z.1.val ≤ z.2.val := le_of_not_ge hle
    rw [incDelta, Int.natAbs_natCast_sub_natCast_of_le hle']
    have h1 : z.1.val ≤ h := Nat.le_of_lt_succ z.1.isLt
    have h2 : z.2.val ≤ h := Nat.le_of_lt_succ z.2.isLt
    omega

lemma incDelta_cast (h : ℕ) (z : Inc h) :
    (incDelta h z : ℝ) = (z.1.val : ℝ) - (z.2.val : ℝ) := by
  simp [incDelta]

/-- A bound `h` increment has the average exponential with pair choices. -/
lemma sum_exp_delta (h : ℕ) (θ : ℝ) :
    (∑ z : Inc h, Complex.exp (Complex.ofReal (θ * (incDelta h z : ℝ)) * Complex.I)) =
      (∑ z : Inc h, (Complex.exp (Complex.ofReal (θ * ((z.1.val : ℝ) - (z.2.val : ℝ))) * Complex.I))) := by
  apply Finset.sum_congr rfl
  intro z hz
  rw [incDelta_cast]

/-- All primitive random choices for a fixed sample: J base differences at every column
and one extra difference at every column (the latter is used only on the sample). -/
abbrev SampleDom (P : Finset ℕ) (x : ℝ) (T m J : ℕ) : Type :=
  (Π p : PCols P, Fin J → Inc (sampleH0 x T p.val)) ×
    (Π p : PCols P, Inc (sampleH1 m p.val))

def sampleEta0 (P : Finset ℕ) (x : ℝ) (T J : ℕ)
    (ω : Π p : PCols P, Fin J → Inc (sampleH0 x T p.val)) (p : PCols P) : ℤ :=
  ∑ j : Fin J, incDelta (sampleH0 x T p.val) (ω p j)

def sampleEta1 (P : Finset ℕ) (m : ℕ)
    (ω : Π p : PCols P, Inc (sampleH1 m p.val)) (p : PCols P) : ℤ :=
  incDelta (sampleH1 m p.val) (ω p)

def sampleEta (P : Finset ℕ) (x : ℝ) (T m J : ℕ) (S : Fin m ↪ PCols P)
    (ω : SampleDom P x T m J) (p : PCols P) : ℤ :=
  sampleEta0 P x T J ω.1 p +
    if p.val ∈ embRange P S then sampleEta1 P m ω.2 p else 0

/-- The integer multiplicity selected for a column in an outcome. -/
def sampleCount (P : Finset ℕ) (x : ℝ) (T m J : ℕ) (S : Fin m ↪ PCols P)
    (ω : SampleDom P x T m J) (p : PCols P) : ℤ :=
  (sampleB T m (embRange P S) p.val : ℤ) + sampleEta P x T m J S ω p

/-- The reciprocal mass of the sampled subfamily. -/
def sampleX (P : Finset ℕ) (x : ℝ) (T m J : ℕ) (S : Fin m ↪ PCols P)
    (ω : SampleDom P x T m J) : ℝ :=
  ∑ p : PCols P, (sampleCount P x T m J S ω p : ℝ) / (p.val : ℝ)

/-- The product factor arising from the J base increments at one column. -/
def sampleBase (P : Finset ℕ) (x : ℝ) (T J : ℕ) (t : ℝ) : ℝ :=
  ∏ p : PCols P, Complex.normSq (osc (sampleH0 x T p.val) (t / (2 * Real.pi * (p.val : ℝ)))) ^ J

/-- The extra factor at one column, for a sample containing that column. -/
def sampleExtra (m : ℕ) (t : ℝ) (p : ℕ) : ℝ :=
  Complex.normSq (osc (sampleH1 m p) (t / (2 * Real.pi * (p : ℝ))))

/-- The Fourier coefficient averaged over all increments, for a fixed sample. -/
def sampleFS (P : Finset ℕ) (x : ℝ) (T m J : ℕ) (S : Fin m ↪ PCols P) (t : ℝ) : ℝ :=
  sampleBase P x T J t * ∏ i : Fin m, sampleExtra m t (S i).val

lemma sampleExtra_nonneg (m : ℕ) (t : ℝ) (p : ℕ) : 0 ≤ sampleExtra m t p := by
  exact Complex.normSq_nonneg _

lemma sampleExtra_le_one (m : ℕ) (t : ℝ) (p : ℕ) : sampleExtra m t p ≤ 1 := by
  exact norm_sq_osc_le_one _ _

lemma prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (by simp)
    have ha1 := h1 a (by simp)
    have hs0 := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc
      f a * ∏ i ∈ s, f i ≤ 1 * 1 := by
        exact mul_le_mul ha1 hs1 hs0 (by norm_num)
      _ = 1 := by norm_num

lemma sampleBase_nonneg (P : Finset ℕ) (x : ℝ) (T J : ℕ) (t : ℝ) : 0 ≤ sampleBase P x T J t := by
  exact Finset.prod_nonneg (fun p hp => pow_nonneg (Complex.normSq_nonneg _) _)

lemma sampleBase_le_one (P : Finset ℕ) (x : ℝ) (T J : ℕ) (t : ℝ) : sampleBase P x T J t ≤ 1 := by
  apply prod_le_one_of_nonneg_le_one
  · intro p hp
    exact pow_nonneg (Complex.normSq_nonneg _) _
  · intro p hp
    exact pow_le_one₀ (Complex.normSq_nonneg _) (norm_sq_osc_le_one _ _)

lemma prod_sampleExtra_le_one (m : ℕ) (t : ℝ) (f : Fin m → ℕ) :
    (∏ i : Fin m, sampleExtra m t (f i)) ≤ 1 := by
  apply prod_le_one_of_nonneg_le_one
  · intro i hi; exact sampleExtra_nonneg _ _ _
  · intro i hi; exact sampleExtra_le_one _ _ _

lemma sampleFS_nonneg (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (t : ℝ) : 0 ≤ sampleFS P x T m J S t := by
  exact mul_nonneg (sampleBase_nonneg _ _ _ _ _)
    (Finset.prod_nonneg (fun i hi => sampleExtra_nonneg _ _ _))

lemma sampleFS_le_one (P : Finset ℕ) (x : ℝ) (T m J : ℕ)
    (S : Fin m ↪ PCols P) (t : ℝ) : sampleFS P x T m J S t ≤ 1 := by
  have hb := sampleBase_le_one P x T J t
  have he := prod_sampleExtra_le_one m t (fun i => (S i).val)
  have h0 : 0 ≤ ∏ i : Fin m, sampleExtra m t (S i).val :=
    Finset.prod_nonneg (fun i hi => sampleExtra_nonneg m t (S i).val)
  rw [sampleFS]
  simpa using mul_le_mul hb he h0 (by norm_num)

end
end P312II
