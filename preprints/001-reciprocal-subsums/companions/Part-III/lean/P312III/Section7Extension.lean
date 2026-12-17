import P312III.Statements7
import P312III.Section7Bounds
import P312III.Section7Heavy
import P312III.Section7Extra
import P312III.Asym
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Section 7: extension from `V` to `W`

The record-counting below is a Small-tail adaptation of the finite counting
pattern used in Part I / earlier work.  It deliberately uses renamed local
definitions (`recSupport`, `recSet`) and keeps all Part I imports explicit.
-/

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

@[expose] public section

namespace P312III

open Filter Finset Multiset

noncomputable section

/-- Reused (with attribution) from Part I `P312.Cover.reserve`: a finite family
of replicas bounded by the multiplicities of `s` is a submultiset of `s`. -/
lemma section7_reserve {s : Multiset ℕ} (E : Finset ℕ) (r : ℕ → ℕ)
    (h : ∀ n ∈ E, r n ≤ s.count n) :
    (∑ n ∈ E, Multiset.replicate (r n) n) ≤ s := by
  apply Multiset.le_iff_count.mpr
  intro p
  change Multiset.count p (E.val.map (fun n => Multiset.replicate (r n) n)).sum ≤ _
  rw [Multiset.count_sum]
  change (∑ n ∈ E, Multiset.count p (Multiset.replicate (r n) n)) ≤ _
  by_cases hp : p ∈ E
  · simpa [Multiset.count_replicate, hp] using h p hp
  · simp [Multiset.count_replicate, hp]

lemma section7_mass_add (s t : Multiset ℕ) :
    P312.mass (s + t) = P312.mass s + P312.mass t := by
  simp [P312.mass]

lemma section7_mass_replicate_singleton (n k : ℕ) :
    P312.mass (Multiset.replicate k n) = (k : ℝ) / (n : ℝ) := by
  rw [P312.mass, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  simp [div_eq_mul_inv]

lemma section7_mass_sum_replicate (E : Finset ℕ) (r : ℕ → ℕ) :
    P312.mass (∑ n ∈ E, Multiset.replicate (r n) n) = recipSumNat E r := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [P312.mass, recipSumNat]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, section7_mass_add, section7_mass_replicate_singleton]
      simp [recipSumNat, ih, ha]

/-- A `Bad` multiset passes its avoidance condition to every coordinate-bounded
subfamily on a finite prime set `E`. -/
lemma avoids_of_bad {x : ℝ} {t : Multiset ℕ} {E : Finset ℕ} (hb : P312.Bad x t) :
    Avoids x E (fun p => t.count p) := by
  intro a ha hgood
  let u : Multiset ℕ := ∑ n ∈ E, Multiset.replicate (a n) n
  have hu_le : u ≤ t := section7_reserve E a ha
  have hmu : P312.mass u = recipSumNat E a := section7_mass_sum_replicate E a
  refine hb ⟨u, hu_le, ?_, ?_⟩
  · rw [hmu]; exact hgood.1
  · rw [hmu]; exact hgood.2

lemma card_Icc_int_neg (M : ℕ) :
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
  rw [Int.card_Icc]
  omega

/-- Nonzero support of a coordinate function on a finite prime set. -/
def recSupport {E : Finset ℕ} (c : E → ℤ) : Finset E :=
  Finset.univ.filter fun p => c p ≠ 0

/-- Integer records on `E` with values in `[-M,M]` and support size at most `m`. -/
def recSet (E : Finset ℕ) (m M : ℕ) : Finset (E → ℤ) :=
  (Fintype.piFinset fun _p : E => Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
    (fun c => (recSupport c).card ≤ m)

/-- Lifting a record back to a function on all natural numbers by zero outside `E`. -/
def recLift (E : Finset ℕ) (c : E → ℤ) : ℕ → ℤ :=
  fun p => if h : p ∈ E then c ⟨p, h⟩ else 0

/-- The sum of a record on `E`. -/
def recSum (E : Finset ℕ) (c : E → ℤ) : ℝ :=
  recipSumInt E (recLift E c)

/-- Elementary cardinality bound for bounded-support integer records. -/
lemma card_recSet_le {E : Finset ℕ} {m M : ℕ} (hEc : 1 ≤ E.card) :
    (recSet E m M).card ≤ (m + 1) * (E.card * (2 * M + 1)) ^ m := by
  classical
  let Icc : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let V : Finset (E → ℤ) := Fintype.piFinset fun _p : E => Icc
  have hRec : recSet E m M = V.filter (fun c => (recSupport c).card ≤ m) := rfl
  let G : ℕ → Finset (E → ℤ) := fun k =>
    V.filter fun c => (recSupport c).card = k
  have hsub : recSet E m M ⊆ (Finset.range (m + 1)).biUnion G := by
    intro c hc
    have hc' := Finset.mem_filter.mp (hRec ▸ hc)
    have hle : (recSupport c).card ≤ m := hc'.2
    refine Finset.mem_biUnion.mpr ⟨(recSupport c).card, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    · exact Finset.mem_filter.mpr ⟨hc'.1, rfl⟩
  have hGk : ∀ k ∈ Finset.range (m + 1),
      (G k).card ≤ (E.card * (2 * M + 1)) ^ m := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let P : Finset (Finset E) := (Finset.univ : Finset E).powersetCard k
    have hmap : Set.MapsTo recSupport (G k : Set (E → ℤ)) (P : Set (Finset E)) := by
      intro c hcG
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hcG).2⟩
    have hcardGk : (G k).card =
        ∑ S ∈ P, ((G k).filter fun c => recSupport c = S).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    have hfiber : ∀ S ∈ P,
        ((G k).filter fun c => recSupport c = S).card ≤ (2 * M + 1) ^ k := by
      intro S hS
      let Fiber := (G k).filter fun c => recSupport c = S
      let Tgt : Finset (S → ℤ) := Fintype.piFinset fun _a : S => Icc
      have hSfacts := Finset.mem_powersetCard.mp hS
      have hScard : S.card = k := hSfacts.2
      have hle := Finset.card_le_card_of_injOn
        (s := Fiber) (t := Tgt) (f := fun (c : E → ℤ) (a : S) => c a.1)
        (by
          intro c hc
          have hcG := (Finset.mem_filter.mp hc).1
          have hcV := (Finset.mem_filter.mp hcG).1
          apply Fintype.mem_piFinset.mpr
          intro a
          exact Fintype.mem_piFinset.mp hcV a.1)
        (by
          intro c hc d hd heq
          have hcG := (Finset.mem_filter.mp hc).1
          have hcS : recSupport c = S := (Finset.mem_filter.mp hc).2
          have hdS : recSupport d = S := (Finset.mem_filter.mp hd).2
          funext p
          by_cases hp : p ∈ S
          · have h := congrFun heq ⟨p, hp⟩
            exact h
          · have hcp : c p = 0 := by
              by_contra hne
              have hmem : p ∈ recSupport c :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩
              rw [hcS] at hmem
              exact hp hmem
            have hdp : d p = 0 := by
              by_contra hne
              have hmem : p ∈ recSupport d :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩
              rw [hdS] at hmem
              exact hp hmem
            rw [hcp, hdp])
      have hTgt : Tgt.card = (2 * M + 1) ^ k := by
        rw [Fintype.card_piFinset]
        simp [Icc, card_Icc_int_neg M, hScard]
      exact hle.trans_eq hTgt
    have hPcard : P.card = Nat.choose E.card k := by
      simpa [P] using Finset.card_powersetCard k (Finset.univ : Finset E)
    calc
      (G k).card = ∑ S ∈ P, ((G k).filter fun c => recSupport c = S).card := hcardGk
      _ ≤ ∑ S ∈ P, (2 * M + 1) ^ k := Finset.sum_le_sum fun S hS => hfiber S hS
      _ = P.card * (2 * M + 1) ^ k := by
        rw [Finset.sum_const, Finset.card_eq_sum_ones]
        simp [nsmul_eq_mul]
      _ = Nat.choose E.card k * (2 * M + 1) ^ k := by rw [hPcard]
      _ ≤ E.card ^ k * (2 * M + 1) ^ k :=
        Nat.mul_le_mul_right _ (Nat.choose_le_pow E.card k)
      _ = (E.card * (2 * M + 1)) ^ k := by rw [mul_pow]
      _ ≤ (E.card * (2 * M + 1)) ^ m := by
        have hbase : 1 ≤ E.card * (2 * M + 1) := by
          have : 1 ≤ 2 * M + 1 := by omega
          exact one_le_mul hEc this
        exact pow_le_pow_right₀ hbase hkm
  calc
    (recSet E m M).card ≤ ((Finset.range (m + 1)).biUnion G).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (m + 1), (G k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (m + 1), (E.card * (2 * M + 1)) ^ m :=
      Finset.sum_le_sum hGk
    _ = (m + 1) * (E.card * (2 * M + 1)) ^ m := by
      simp [Finset.sum_const, nsmul_eq_mul]

lemma sum_over_coe {E : Finset ℕ} (f : ℕ → ℝ) :
    (∑ p : E, f p.1) = ∑ p ∈ E, f p := by
  exact Finset.sum_coe_sort E f

/-- Record of exceptional coordinates of an integer witness on `E`. -/
noncomputable def witnessRecord (x l : ℝ) {E : Finset ℕ} (a : ℕ → ℤ) : E → ℤ := by
  classical
  exact fun p => if alpha x * l < |(a p.1 : ℝ)| / (p.1 : ℝ) then a p.1 else 0

/-- Every element of `W_l(E)` is a translate (by one of the bounded records) of
an element of `V_l(E)`. -/
lemma wset_cover_record {x l : ℝ} {E : Finset ℕ} {m M : ℕ}
    (hl : 0 < l) (halpha : 0 < alpha x)
    (hpE : ∀ p ∈ E, 0 < p)
    (hm : Nat.ceil (1 / alpha x) ≤ m)
    (hM : ∀ p ∈ E, (p : ℝ) * l ≤ (M : ℝ))
    {y : ℝ} (hy : y ∈ Wset x E l) :
    ∃ c ∈ recSet E m M, y - recSum E c ∈ Vset x E l := by
  classical
  rcases hy with ⟨a, ha_mass, rfl⟩
  let c : E → ℤ := witnessRecord x l a
  have hsum_subtype : (∑ p : E, |(a p.1 : ℝ)| / (p.1 : ℝ)) ≤ l := by
    have hsum_eq : (∑ p : E, |(a p.1 : ℝ)| / (p.1 : ℝ)) =
        ∑ p ∈ E, |(a p : ℝ)| / (p : ℝ) :=
      sum_over_coe (E := E) (f := fun q : ℕ => |(a q : ℝ)| / (q : ℝ))
    exact hsum_eq.trans_le ha_mass
  have hterm_le_l : ∀ p : E, |(a p.1 : ℝ)| / (p.1 : ℝ) ≤ l := by
    intro p
    have hnonneg : ∀ q ∈ E, 0 ≤ |(a q : ℝ)| / (q : ℝ) := by
      intro q hq
      exact div_nonneg (abs_nonneg _) (by exact_mod_cast (hpE q hq).le)
    have hle_sum : |(a p.1 : ℝ)| / (p.1 : ℝ) ≤
        ∑ q ∈ E, |(a q : ℝ)| / (q : ℝ) :=
      Finset.single_le_sum hnonneg p.2
    exact hle_sum.trans ha_mass
  have hc_val : ∀ p : E, c p ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro p
    by_cases hcond : alpha x * l < |(a p.1 : ℝ)| / (p.1 : ℝ)
    · have hc_eq : c p = a p.1 := by simp [c, witnessRecord, hcond]
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hpE p.1 p.2
      have hterm := hterm_le_l p
      have hz_real : |(a p.1 : ℝ)| ≤ (M : ℝ) := by
        have h1 : |(a p.1 : ℝ)| ≤ l * (p.1 : ℝ) :=
          (div_le_iff₀ hp_pos).mp hterm
        have h2 : l * (p.1 : ℝ) ≤ (M : ℝ) := by
          simpa [mul_comm] using hM p.1 p.2
        exact h1.trans h2
      have hz_int : |a p.1| ≤ (M : ℤ) := by
        have h1 : ((|a p.1| : ℤ) : ℝ) ≤ (M : ℝ) := by
          simpa [Int.cast_abs] using hz_real
        exact_mod_cast h1
      have hbounds := abs_le.mp hz_int
      rw [hc_eq]
      exact Finset.mem_Icc.mpr hbounds
    · have hc_eq : c p = 0 := by simp [c, witnessRecord, hcond]
      rw [hc_eq]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsupp_card_le : (recSupport c).card ≤ m := by
    have hle_const : ∀ p ∈ recSupport c,
        alpha x * l ≤ |(a p.1 : ℝ)| / (p.1 : ℝ) := by
      intro p hp
      have hcp : c p ≠ 0 := (Finset.mem_filter.mp hp).2
      have hcond : alpha x * l < |(a p.1 : ℝ)| / (p.1 : ℝ) := by
        by_contra hnot
        have hc0 : c p = 0 := by simp [c, witnessRecord, hnot]
        exact hcp hc0
      exact le_of_lt hcond
    have hconst_le : ((recSupport c).card : ℝ) * (alpha x * l) ≤
        ∑ p ∈ recSupport c, |(a p.1 : ℝ)| / (p.1 : ℝ) := by
      calc
        ((recSupport c).card : ℝ) * (alpha x * l) =
            ∑ _p ∈ recSupport c, (alpha x * l) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ recSupport c, |(a p.1 : ℝ)| / (p.1 : ℝ) :=
          Finset.sum_le_sum fun p hp => hle_const p hp
    have hsupp_le_univ : ∑ p ∈ recSupport c, |(a p.1 : ℝ)| / (p.1 : ℝ) ≤
        ∑ p : E, |(a p.1 : ℝ)| / (p.1 : ℝ) := by
      have hsub : recSupport c ⊆ (Finset.univ : Finset E) := Finset.subset_univ _
      have hnn : ∀ p ∈ (Finset.univ : Finset E), p ∉ recSupport c →
          0 ≤ |(a p.1 : ℝ)| / (p.1 : ℝ) := by
        intro p _ _; positivity
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp hnot => hnn p hp hnot)
    have hmul_le : ((recSupport c).card : ℝ) * (alpha x * l) ≤ l :=
      hconst_le.trans (hsupp_le_univ.trans hsum_subtype)
    have hcard_alpha : ((recSupport c).card : ℝ) * alpha x ≤ 1 := by
      have heq : ((recSupport c).card : ℝ) * (alpha x * l) =
          (((recSupport c).card : ℝ) * alpha x) * l := by ring
      rw [heq] at hmul_le
      exact le_of_mul_le_mul_right (by simpa using hmul_le) hl
    have hcard_real : ((recSupport c).card : ℝ) ≤ 1 / alpha x :=
      (le_div_iff₀ halpha).mpr hcard_alpha
    have hcard_ceil : ((recSupport c).card : ℝ) ≤ (Nat.ceil (1 / alpha x) : ℝ) :=
      hcard_real.trans (Nat.le_ceil _)
    exact (Nat.cast_le.mp hcard_ceil).trans hm
  have hc_mem : c ∈ recSet E m M := by
    rw [recSet, Finset.mem_filter]
    exact ⟨Fintype.mem_piFinset.mpr hc_val, hsupp_card_le⟩
  let a' : ℕ → ℤ := fun p => a p - recLift E c p
  have hlin : recipSumInt E a' = recipSumInt E a - recSum E c := by
    simp only [recipSumInt, recSum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [a']
    push_cast
    ring
  have hlin' : recipSumInt E a = recipSumInt E a' + recSum E c := by
    rw [hlin]; ring
  refine ⟨c, hc_mem, ?_⟩
  unfold Vset
  refine ⟨a', ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · -- total mass of the residual witness
    apply le_trans ?_ ha_mass
    apply Finset.sum_le_sum
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpE p hp
    apply div_le_div_of_nonneg_right ?_ hp_pos.le
    have hres_abs : |a' p| ≤ |a p| := by
      by_cases hcond : alpha x * l < |(a p : ℝ)| / (p : ℝ)
      · have hc_eq : c ⟨p, hp⟩ = a p := by
          simp [c, witnessRecord, hcond]
        have hlift : recLift E c p = a p := by
          simp [recLift, hp, hc_eq]
        have hzero : a' p = 0 := by
          dsimp [a']
          rw [hlift]
          ring
        rw [hzero]
        simp
      · have hc_eq : c ⟨p, hp⟩ = 0 := by
          simp [c, witnessRecord, hcond]
        have hlift : recLift E c p = 0 := by
          simp [recLift, hp, hc_eq]
        have : a' p = a p := by
          dsimp [a']
          rw [hlift]
          ring
        rw [this]
    have hcast : |(a' p : ℝ)| ≤ |(a p : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs]
      exact_mod_cast hres_abs
    exact hcast
  · -- individual coordinate bound for the residual witness
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpE p hp
    by_cases hcond : alpha x * l < |(a p : ℝ)| / (p : ℝ)
    · have hc_eq : c ⟨p, hp⟩ = a p := by
        simp [c, witnessRecord, hcond]
      have hlift : recLift E c p = a p := by
        simp [recLift, hp, hc_eq]
      have hzero : a' p = 0 := by
        dsimp [a']
        rw [hlift]
        ring
      rw [hzero]
      simp only [Int.cast_zero, abs_zero, zero_div]
      positivity
    · have hc_eq : c ⟨p, hp⟩ = 0 := by
        simp [c, witnessRecord, hcond]
      have hlift : recLift E c p = 0 := by
        simp [recLift, hp, hc_eq]
      have heq : a' p = a p := by
        dsimp [a']
        rw [hlift]
        ring
      rw [heq]
      exact le_of_not_gt hcond
  · -- residual value decomposition
    rw [hlin']
    ring

/-- The set of occupied half-open cells of a real set `F`. -/
def occCells (h : ℝ) (F : Set ℝ) : Set ℤ :=
  {j : ℤ | ∃ y ∈ F, (j : ℝ) * h ≤ y ∧ y < ((j : ℝ) + 1) * h}

lemma occCount_eq_ncard (h : ℝ) (F : Set ℝ) :
    occCount h F = (occCells h F).ncard := rfl

lemma occCells_finite_of_abs_le {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) {F : Set ℝ}
    (hF : ∀ y ∈ F, |y| ≤ B) : (occCells h F).Finite := by
  classical
  let K : ℕ := Nat.ceil (B / h) + 1
  have hKge : B / h + 1 ≤ (K : ℝ) := by
    dsimp [K]
    push_cast
    linarith [Nat.le_ceil (B / h)]
  have hsub : occCells h F ⊆
      ((Finset.Icc (-(K : ℤ)) (K : ℤ) : Finset ℤ) : Set ℤ) := by
    intro j hj
    rcases hj with ⟨y, hyF, hlo, hhi⟩
    have hyabs := hF y hyF
    have hy_le_B : y ≤ B := (le_abs_self y).trans hyabs
    have hy_ge_negB : -B ≤ y := by
      have := neg_abs_le y
      linarith
    have hj_pos : (j : ℝ) * h ≤ B := hlo.trans hy_le_B
    have hj_le : (j : ℝ) ≤ B / h :=
      (le_div_iff₀ hh).mpr (by simpa [mul_comm] using hj_pos)
    have hj_le_K : j ≤ (K : ℤ) := by
      have hreal : (j : ℝ) ≤ (K : ℝ) := hj_le.trans (by linarith)
      exact_mod_cast hreal
    have hneg_lt : -B < ((j : ℝ) + 1) * h := lt_of_le_of_lt hy_ge_negB hhi
    have hj_gt : -((K : ℝ)) ≤ (j : ℝ) := by
      have h1 : -B / h < (j : ℝ) + 1 := by
        rw [div_lt_iff₀ hh]
        exact hneg_lt
      rw [neg_div] at h1
      have h3 : -(B / h) - 1 < (j : ℝ) := by linarith
      linarith
    have hj_ge_K : -(K : ℤ) ≤ j := by
      have hreal : ((-(K : ℤ) : ℤ) : ℝ) ≤ (j : ℝ) := by
        push_cast
        exact hj_gt
      exact_mod_cast hreal
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hj_ge_K, hj_le_K⟩)
  exact (Finset.Icc (-(K : ℤ)) (K : ℤ)).finite_toSet.subset hsub

lemma occCells_subset {h : ℝ} {F G : Set ℝ} (hFG : F ⊆ G) :
    occCells h F ⊆ occCells h G := by
  intro j hj
  rcases hj with ⟨y, hy, hlo, hhi⟩
  exact ⟨y, hFG hy, hlo, hhi⟩

lemma occCells_biUnion_finite {ι : Type*} {h : ℝ} (I : Finset ι) (F : ι → Set ℝ)
    (hfin : ∀ i ∈ I, (occCells h (F i)).Finite) :
    (⋃ i ∈ I, occCells h (F i)).Finite := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (hfin a (Finset.mem_insert_self a s)).union
        (ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi)))

lemma occCount_le_sum_of_cover {ι : Type*} {h : ℝ} (I : Finset ι)
    (F : ι → Set ℝ) (G : Set ℝ)
    (hcover : ∀ y ∈ G, ∃ i ∈ I, y ∈ F i)
    (hfin : ∀ i ∈ I, (occCells h (F i)).Finite) :
    occCount h G ≤ ∑ i ∈ I, occCount h (F i) := by
  classical
  simp_rw [occCount_eq_ncard]
  have hfinU : (⋃ i ∈ I, occCells h (F i)).Finite := occCells_biUnion_finite I F hfin
  have hsub : occCells h G ⊆ ⋃ i ∈ I, occCells h (F i) := by
    intro j hj
    rcases hj with ⟨y, hy, hlo, hhi⟩
    obtain ⟨i, hiI, hyi⟩ := hcover y hy
    simp only [Set.mem_iUnion]
    exact ⟨i, hiI, y, hyi, hlo, hhi⟩
  calc
    (occCells h G).ncard ≤ (⋃ i ∈ I, occCells h (F i)).ncard :=
      Set.ncard_le_ncard hsub hfinU
    _ ≤ ∑ i ∈ I, (occCells h (F i)).ncard :=
      Finset.set_ncard_biUnion_le I (occCells h ∘ F)

lemma eventually_const_mul_two_delta_L_sq_le_Z_logL {K a : ℝ} (hK : 0 ≤ K) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop,
      K * x ^ (2 * delta) * (L x) ^ 2 ≤ a * Z x * Real.log (L x) := by
  have hδ : 0 < 1 - 3 * delta := by unfold delta; norm_num
  have hpow : ∀ᶠ x : ℝ in atTop, (L x) ^ 5 ≤ x ^ (1 - 3 * delta) := by
    have h := eventually_log_pow_le_mul_rpow (n := 5) (s := 1 - 3 * delta) (c := 1)
      hδ one_pos
    filter_upwards [h] with x hx
    simpa using hx
  have hx1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_one_le_x
  have hLpos : ∀ᶠ x : ℝ in atTop, 0 < L x := eventually_L_pos
  have hLge1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ L x := eventually_L_ge_one
  have hLe : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1))
  have hLgeK : ∀ᶠ x : ℝ in atTop, K / a ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (K / a))
  filter_upwards [hpow, hx1, hLpos, hLge1, hLe, hLgeK]
    with x hpow hx1 hLpos hL1 hLe hLK
  have hx0 : 0 < x := by linarith
  have hLlog1 : 1 ≤ Real.log (L x) := by
    have := Real.log_le_log (Real.exp_pos 1) hLe
    rwa [Real.log_exp] at this
  have hKle : K ≤ a * L x := by
    have := (div_le_iff₀ ha).mp hLK
    simpa [mul_comm] using this
  let T : ℝ := (L x) ^ ((3 : ℝ) / 2)
  have hTpos : 0 < T := Real.rpow_pos_of_pos hLpos _
  have hTle : T ≤ (L x) ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (3 : ℝ) / 2 ≤ 2)
    have h2 : (L x) ^ (2 : ℝ) = (L x) ^ 2 := Real.rpow_natCast _ 2
    rwa [h2] at h
  have hx2pos : 0 < x ^ (2 * delta) := Real.rpow_pos_of_pos hx0 _
  have hxsplit : x ^ (1 - delta) = x ^ (2 * delta) * x ^ (1 - 3 * delta) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hcore : K * x ^ (2 * delta) * (L x) ^ 2 * T ≤
      a * x ^ (1 - delta) * Real.log (L x) := by
    have hstep1 : K * x ^ (2 * delta) * (L x) ^ 2 * T ≤
        (a * L x) * x ^ (2 * delta) * (L x) ^ 2 * (L x) ^ 2 := by
      gcongr
    have hstep2 : (a * L x) * x ^ (2 * delta) * (L x) ^ 2 * (L x) ^ 2 =
        a * x ^ (2 * delta) * (L x) ^ 5 := by ring
    have hstep3 : a * x ^ (2 * delta) * (L x) ^ 5 ≤
        a * x ^ (2 * delta) * x ^ (1 - 3 * delta) := by
      have hA : 0 ≤ a * x ^ (2 * delta) := by positivity
      exact mul_le_mul_of_nonneg_left hpow hA
    have hstep4 : a * x ^ (2 * delta) * x ^ (1 - 3 * delta) ≤
        a * x ^ (2 * delta) * x ^ (1 - 3 * delta) * Real.log (L x) := by
      have hB : 0 ≤ a * x ^ (2 * delta) * x ^ (1 - 3 * delta) := by
        have hxpow0 : 0 ≤ x ^ (1 - 3 * delta) := Real.rpow_nonneg hx0.le _
        positivity
      simpa using mul_le_mul_of_nonneg_left hLlog1 hB
    have hstep5 : a * x ^ (2 * delta) * x ^ (1 - 3 * delta) * Real.log (L x) =
        a * x ^ (1 - delta) * Real.log (L x) := by
      rw [hxsplit]
      ring
    calc
      K * x ^ (2 * delta) * (L x) ^ 2 * T ≤
          (a * L x) * x ^ (2 * delta) * (L x) ^ 2 * (L x) ^ 2 := hstep1
      _ = a * x ^ (2 * delta) * (L x) ^ 5 := hstep2
      _ ≤ a * x ^ (2 * delta) * x ^ (1 - 3 * delta) := hstep3
      _ ≤ a * x ^ (2 * delta) * x ^ (1 - 3 * delta) * Real.log (L x) := hstep4
      _ = a * x ^ (1 - delta) * Real.log (L x) := hstep5
  have hgoal : K * x ^ (2 * delta) * (L x) ^ 2 ≤
      a * (x ^ (1 - delta) / T) * Real.log (L x) := by
    have hdiv : K * x ^ (2 * delta) * (L x) ^ 2 ≤
        (a * x ^ (1 - delta) * Real.log (L x)) / T :=
      (le_div_iff₀ hTpos).mpr hcore
    have heq : (a * x ^ (1 - delta) * Real.log (L x)) / T =
        a * (x ^ (1 - delta) / T) * Real.log (L x) := by
      field_simp [hTpos.ne']
    rwa [heq] at hdiv
  simpa [Z, T] using hgoal

lemma abs_le_of_mem_Vset {x l : ℝ} {E : Finset ℕ}
    (hpE : ∀ p ∈ E, 0 < p) {y : ℝ} (hy : y ∈ Vset x E l) : |y| ≤ l := by
  rcases hy with ⟨a, hmass, hcoord, rfl⟩
  unfold recipSumInt
  have hsumabs : |∑ p ∈ E, (a p : ℝ) / (p : ℝ)| ≤
      ∑ p ∈ E, |(a p : ℝ) / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ p ∈ E, |(a p : ℝ) / (p : ℝ)| = |(a p : ℝ)| / (p : ℝ) := by
    intro p hp
    rw [abs_div]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpE p hp
    rw [abs_of_pos hp_pos]
  calc
    |∑ p ∈ E, (a p : ℝ) / (p : ℝ)| ≤ ∑ p ∈ E, |(a p : ℝ) / (p : ℝ)| := hsumabs
    _ = ∑ p ∈ E, |(a p : ℝ)| / (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact hterm p hp
    _ ≤ l := hmass

lemma abs_le_of_mem_translate_Vset {x l u : ℝ} {E : Finset ℕ}
    (hpE : ∀ p ∈ E, 0 < p) {y : ℝ}
    (hy : y ∈ translate u (Vset x E l)) : |y| ≤ |u| + l := by
  have hmem : y - u ∈ Vset x E l := hy
  have h1 : |y - u| ≤ l := abs_le_of_mem_Vset hpE hmem
  have h2 : |y| = |(y - u) + u| := by ring_nf
  calc
    |y| = |(y - u) + u| := h2
    _ ≤ |y - u| + |u| := abs_add_le _ _
    _ ≤ l + |u| := by linarith
    _ = |u| + l := by ring

/-- Eventual bound for the number of integer records under `log p ≤ C1 L^2`. -/
lemma recSet_card_eventually_le {C1 Clo : ℝ} (hC1 : 0 < C1) (hClo : 0 < Clo) :
    ∀ᶠ x : ℝ in atTop, ∀ E : Finset ℕ, Config x E →
      (∀ p ∈ E, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2) →
      let l := lam0 x
      let m := Nat.ceil (1 / alpha x)
      let M := Nat.ceil (Real.exp (C1 * (L x) ^ 2) * l)
      ((recSet E m M).card : ℝ) ≤
        Real.exp ((Clo / 8) * Z x * Real.log (L x)) := by
  have hAbs := eventually_const_mul_two_delta_L_sq_le_Z_logL
    (K := 2 * (C1 + 9)) (a := Clo / 8) (by positivity) (by positivity)
  have hx1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_one_le_x
  have hxpos : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_x_pos
  have hLpos : ∀ᶠ x : ℝ in atTop, 0 < L x := eventually_L_pos
  have hL1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ L x := eventually_L_ge_one
  have hLgeK : ∀ᶠ x : ℝ in atTop, 2 / C1 ≤ L x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 / C1))
  filter_upwards [hAbs, hx1, hxpos, hLpos, hL1, hLgeK]
    with x hAbsx hx1 hx0 hLpos hL1 hLC
  intro E hE hlogE
  let l : ℝ := lam0 x
  let m : ℕ := Nat.ceil (1 / alpha x)
  let M : ℕ := Nat.ceil (Real.exp (C1 * (L x) ^ 2) * l)
  change ((recSet E m M).card : ℝ) ≤
    Real.exp ((Clo / 8) * Z x * Real.log (L x))
  have hlpos : 0 < l := by
    dsimp [l, lam0]
    exact Real.rpow_pos_of_pos hLpos _
  have hl_nonneg : 0 ≤ l := hlpos.le
  have halpha_pos : 0 < alpha x := by
    unfold alpha
    exact Real.rpow_pos_of_pos hx0 _
  have hdelta_pos : 0 < delta := by unfold delta; norm_num
  have hdelta_lt : delta < 1 / 2 := by unfold delta; norm_num
  have halpha_eq : 1 / alpha x = x ^ (2 * delta) := by
    unfold alpha
    have hneg : x ^ (-(2 * delta)) = (x ^ (2 * delta))⁻¹ :=
      Real.rpow_neg hx0.le (2 * delta)
    rw [hneg, one_div, inv_inv]
  have hx2_ge1 : (1 : ℝ) ≤ x ^ (2 * delta) :=
    Real.one_le_rpow hx1 (by positivity)
  have hx2_nonneg : 0 ≤ x ^ (2 * delta) := Real.rpow_nonneg hx0.le _
  have hm_le : (m : ℝ) ≤ 2 * x ^ (2 * delta) := by
    have hceil_lt : (m : ℝ) < x ^ (2 * delta) + 1 := by
      dsimp [m]
      rw [halpha_eq]
      exact Nat.ceil_lt_add_one hx2_nonneg
    linarith
  have hN_pos : 0 < N x := by
    have hApos : 0 < Nat.ceil (x ^ (2 - delta)) :=
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hx0 _)
    have hAposR : (0 : ℝ) < (Nat.ceil (x ^ (2 - delta)) : ℕ) := by exact_mod_cast hApos
    unfold N
    refine Nat.ceil_pos.mpr (div_pos hAposR hLpos)
  have hx_le_xpd : x ≤ x ^ (2 - delta) := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1
      (by unfold delta; norm_num : (1 : ℝ) ≤ 2 - delta)
    simpa [Real.rpow_one] using h
  have hxpd_ge1 : (1 : ℝ) ≤ x ^ (2 - delta) :=
    Real.one_le_rpow hx1 (by unfold delta; norm_num)
  have hL_le_xpd : L x ≤ x ^ (2 - delta) := by
    have hlogx : L x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    linarith
  have hN_le : (N x : ℝ) ≤ 3 * x ^ (2 - delta) / L x := by
    let A : ℕ := Nat.ceil (x ^ (2 - delta))
    have hA_le : (A : ℝ) ≤ 2 * x ^ (2 - delta) := by
      have hceil_lt : (A : ℝ) < x ^ (2 - delta) + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le _)
      linarith
    have harg_nonneg : 0 ≤ (A : ℝ) / L x :=
      div_nonneg (Nat.cast_nonneg _) hLpos.le
    have hN_lt : (N x : ℝ) < (A : ℝ) / L x + 1 := by
      unfold N
      exact Nat.ceil_lt_add_one harg_nonneg
    have hAdiv_le : (A : ℝ) / L x ≤ 2 * x ^ (2 - delta) / L x :=
      div_le_div_of_nonneg_right hA_le hLpos.le
    have hquot_ge1 : (1 : ℝ) ≤ x ^ (2 - delta) / L x := by
      rw [le_div_iff₀ hLpos]
      simpa [mul_comm] using hL_le_xpd
    have hrewrite : 2 * x ^ (2 - delta) / L x = 2 * (x ^ (2 - delta) / L x) := by
      ring
    have hN_lt2 : (N x : ℝ) < 2 * (x ^ (2 - delta) / L x) + 1 := by
      linarith
    have hN_lt3 : (N x : ℝ) < 3 * (x ^ (2 - delta) / L x) := by linarith
    have hrewrite2 : 3 * (x ^ (2 - delta) / L x) = 3 * x ^ (2 - delta) / L x := by
      ring
    rw [← hrewrite2]
    exact le_of_lt hN_lt3
  have hEcard_eq : E.card = N x := hE.2.2.1
  have hEcard_pos : 0 < E.card := by rw [hEcard_eq]; exact hN_pos
  have hlogE_bound : Real.log (E.card : ℝ) ≤ 4 * (L x) ^ 2 := by
    rw [hEcard_eq]
    have hNposR : (0 : ℝ) < (N x : ℝ) := by exact_mod_cast hN_pos
    have hRhsPos : 0 < 3 * x ^ (2 - delta) / L x := by
      apply div_pos
      · have : 0 < x ^ (2 - delta) := Real.rpow_pos_of_pos hx0 _
        positivity
      · exact hLpos
    have hlog_le := Real.log_le_log hNposR hN_le
    have hlog_rhs : Real.log (3 * x ^ (2 - delta) / L x) =
        Real.log 3 + (2 - delta) * L x - Real.log (L x) := by
      rw [Real.log_div (by positivity) hLpos.ne']
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne']
      rw [Real.log_rpow hx0]
      rfl
    rw [hlog_rhs] at hlog_le
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have hlogL_nonneg : 0 ≤ Real.log (L x) := Real.log_nonneg hL1
    have hLd : (2 - delta) * L x ≤ 2 * L x :=
      mul_le_mul_of_nonneg_right (by linarith) hLpos.le
    have hLsq : L x ≤ (L x) ^ 2 := by nlinarith [hL1]
    nlinarith
  have hl_eq_inv : l = ((L x) ^ 2)⁻¹ := by
    dsimp [l]
    unfold lam0
    rw [Real.rpow_neg hLpos.le, ← Real.rpow_natCast]
    norm_num
  have hCL_ge2 : 2 ≤ C1 * L x := by
    have h := (div_le_iff₀ hC1).mp hLC
    simpa [mul_comm] using h
  have hA_ge1 : 1 ≤ Real.exp (C1 * (L x) ^ 2) * l := by
    have ht : 0 ≤ C1 * (L x) ^ 2 := by positivity
    have hquad := Real.quadratic_le_exp_of_nonneg ht
    have hsq : (C1 * (L x) ^ 2) ^ 2 = C1 ^ 2 * ((L x) ^ 2) ^ 2 := by ring
    have hexp_ge : C1 ^ 2 * ((L x) ^ 2) ^ 2 / 2 ≤ Real.exp (C1 * (L x) ^ 2) := by
      rw [← hsq]
      linarith [hquad]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge hl_nonneg
    have hleft : 1 ≤ C1 ^ 2 * ((L x) ^ 2) ^ 2 / 2 * l := by
      rw [hl_eq_inv]
      have hL2pos : (0 : ℝ) < (L x) ^ 2 := by positivity
      field_simp [hL2pos.ne']
      nlinarith [hCL_ge2, hC1]
    linarith
  have hM_le : (M : ℝ) ≤ 2 * (Real.exp (C1 * (L x) ^ 2) * l) := by
    dsimp [M]
    have hA_nonneg : 0 ≤ Real.exp (C1 * (L x) ^ 2) * l :=
      le_trans zero_le_one hA_ge1
    have hceil := Nat.ceil_lt_add_one hA_nonneg
    linarith
  have h2M1_le : 2 * (M : ℝ) + 1 ≤ 5 * (Real.exp (C1 * (L x) ^ 2) * l) := by
    nlinarith
  have h2M1_pos : 0 < 2 * (M : ℝ) + 1 := by
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    linarith
  have hlog_M : Real.log (2 * (M : ℝ) + 1) ≤ (C1 + 4) * (L x) ^ 2 := by
    have hlog_le := Real.log_le_log h2M1_pos h2M1_le
    have hrhs_pos : 0 < 5 * (Real.exp (C1 * (L x) ^ 2) * l) := by
      have := h2M1_pos.trans_le h2M1_le
      exact this
    have hlog_rhs : Real.log (5 * (Real.exp (C1 * (L x) ^ 2) * l)) =
        Real.log 5 + C1 * (L x) ^ 2 + Real.log l := by
      rw [Real.log_mul (by norm_num) (ne_of_gt (mul_pos (Real.exp_pos _) hlpos))]
      rw [Real.log_mul (Real.exp_pos _).ne' hlpos.ne']
      rw [Real.log_exp]
      ring
    rw [hlog_rhs] at hlog_le
    have hlog5 : Real.log 5 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
      linarith
    have hlogl : Real.log l ≤ 0 := by
      have hl_le : l ≤ 1 := by
        rw [hl_eq_inv]
        rw [inv_le_one₀ (by positivity)]
        nlinarith [hL1]
      exact Real.log_nonpos hlpos.le hl_le
    have hLsq_ge1 : 1 ≤ (L x) ^ 2 := by nlinarith [hL1]
    nlinarith
  have hlog_prod : Real.log ((E.card : ℝ) * (2 * (M : ℝ) + 1)) ≤
      (C1 + 8) * (L x) ^ 2 := by
    have hEposR : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEcard_pos
    rw [Real.log_mul hEposR.ne' h2M1_pos.ne']
    linarith [hlogE_bound, hlog_M]
  have hprod_pos : 0 < (E.card : ℝ) * (2 * (M : ℝ) + 1) := by
    have hEposR : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEcard_pos
    positivity
  have hprod_le_exp : (E.card : ℝ) * (2 * (M : ℝ) + 1) ≤
      Real.exp ((C1 + 8) * (L x) ^ 2) :=
    (Real.log_le_iff_le_exp hprod_pos).mp hlog_prod
  have hR_nat := card_recSet_le (E := E) (m := m) (M := M) (by omega : 1 ≤ E.card)
  have hRreal : ((recSet E m M).card : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * (((E.card * (2 * M + 1) : ℕ) : ℝ)) ^ m := by
    exact_mod_cast hR_nat
  have hprod_cast : ((E.card * (2 * M + 1) : ℕ) : ℝ) =
      (E.card : ℝ) * (2 * (M : ℝ) + 1) := by push_cast; ring
  have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hprod_cast, hm1_cast] at hRreal
  have hR1 : ((recSet E m M).card : ℝ) ≤
      ((m : ℝ) + 1) * (Real.exp ((C1 + 8) * (L x) ^ 2)) ^ m := by
    have hpowle : ((E.card : ℝ) * (2 * (M : ℝ) + 1)) ^ m ≤
        (Real.exp ((C1 + 8) * (L x) ^ 2)) ^ m :=
      pow_le_pow_left₀ hprod_pos.le hprod_le_exp m
    exact hRreal.trans (mul_le_mul_of_nonneg_left hpowle (by positivity))
  have hm1_le_exp : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := by
    have := Real.add_one_le_exp (m : ℝ)
    linarith
  have hR2 : ((recSet E m M).card : ℝ) ≤
      Real.exp ((m : ℝ) + (m : ℝ) * ((C1 + 8) * (L x) ^ 2)) := by
    calc
      ((recSet E m M).card : ℝ) ≤
          ((m : ℝ) + 1) * (Real.exp ((C1 + 8) * (L x) ^ 2)) ^ m := hR1
      _ ≤ Real.exp (m : ℝ) * (Real.exp ((C1 + 8) * (L x) ^ 2)) ^ m := by
        exact mul_le_mul_of_nonneg_right hm1_le_exp (by positivity)
      _ = Real.exp ((m : ℝ) + (m : ℝ) * ((C1 + 8) * (L x) ^ 2)) := by
        calc
          Real.exp (m : ℝ) * (Real.exp ((C1 + 8) * (L x) ^ 2)) ^ m =
              Real.exp (m : ℝ) * Real.exp ((m : ℝ) * ((C1 + 8) * (L x) ^ 2)) := by
            rw [Real.exp_nat_mul]
          _ = Real.exp ((m : ℝ) + (m : ℝ) * ((C1 + 8) * (L x) ^ 2)) := by
            rw [← Real.exp_add]
  have hexp_le : (m : ℝ) + (m : ℝ) * ((C1 + 8) * (L x) ^ 2) ≤
      2 * (C1 + 9) * x ^ (2 * delta) * (L x) ^ 2 := by
    have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hL2_ge1 : 1 ≤ (L x) ^ 2 := by nlinarith [hL1]
    have h1 : (m : ℝ) + (m : ℝ) * ((C1 + 8) * (L x) ^ 2) ≤
        (m : ℝ) * ((C1 + 9) * (L x) ^ 2) := by
      nlinarith [hm_nonneg, hL2_ge1]
    have h2 : (m : ℝ) * ((C1 + 9) * (L x) ^ 2) ≤
        (2 * x ^ (2 * delta)) * ((C1 + 9) * (L x) ^ 2) :=
      mul_le_mul_of_nonneg_right hm_le (by positivity)
    nlinarith
  calc
    ((recSet E m M).card : ℝ) ≤
        Real.exp ((m : ℝ) + (m : ℝ) * ((C1 + 8) * (L x) ^ 2)) := hR2
    _ ≤ Real.exp (2 * (C1 + 9) * x ^ (2 * delta) * (L x) ^ 2) :=
      Real.exp_le_exp.mpr hexp_le
    _ ≤ Real.exp ((Clo / 8) * Z x * Real.log (L x)) :=
      Real.exp_le_exp.mpr hAbsx

/-- The `W` extension: under `log p ≤ C1 L^2`, (7.2)+(7.3) imply (7.4)
for the larger set `W`, uniformly over all translates. -/
lemma wupper_of_bounds73 {Clo Chi Crho C73 C1 : ℝ}
    (hClo : 0 < Clo) (hCrho : 0 < Crho) (hC73 : 0 < C73) (hC1 : 0 < C1) :
    ∀ᶠ x : ℝ in atTop, ∀ (E : Finset ℕ), Config x E →
      (∀ p ∈ E, Real.log (p : ℝ) ≤ C1 * (L x) ^ 2) →
      ∀ {r : ℕ} {ρ : ℝ}, 0 < ρ →
        Clo * Z x ≤ (r : ℝ) →
        (r : ℝ) ≤ Chi * x / L x →
        ρ ≤ Crho * (L x) ^ ((3 : ℝ) / 2) →
        (∀ l : ℝ, x ^ (-(4 / 5 : ℝ)) ≤ l → l ≤ 1 / 10 → ∀ v : ℝ,
          (occCount (eta x) (translate v (Vset x E l)) : ℝ) ≤
            C73 * (Real.exp x / l) * (28 * l * ρ) ^ r) →
        WUpper (Clo / 16) x E := by
  have hAbs := eventually_const_mul_L_sq_le_exp_Z_logL (C := C73) (a := Clo / 16)
    hC73 (by positivity)
  have hRec := recSet_card_eventually_le (C1 := C1) (Clo := Clo) hC1 hClo
  have hRange := eventually_lam0_range
  have hLpos : ∀ᶠ x : ℝ in atTop, 0 < L x := eventually_L_pos
  have hL1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ L x := eventually_L_ge_one
  have hx1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_one_le_x
  have hL14 : ∀ᶠ x : ℝ in atTop, 28 * Crho ≤ Real.exp ((1 / 4 : ℝ) * Real.log (L x)) := by
    have hloglim : Tendsto (fun x : ℝ => Real.log (L x)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have h : ∀ᶠ x : ℝ in atTop,
        Real.log (max 1 (28 * Crho)) ≤ (1 / 4 : ℝ) * Real.log (L x) := by
      have h1 := hloglim.eventually
        (eventually_ge_atTop (4 * Real.log (max 1 (28 * Crho))))
      filter_upwards [h1] with x hx
      nlinarith
    filter_upwards [h] with x hx
    have hKpos : 0 < max 1 (28 * Crho) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hKle : max 1 (28 * Crho) ≤ Real.exp ((1 / 4 : ℝ) * Real.log (L x)) :=
      (Real.log_le_iff_le_exp hKpos).mp hx
    exact (le_max_right _ _).trans hKle
  filter_upwards [hAbs, hRec, hRange, hLpos, hL1, hx1, hL14]
    with x hAbsx hRecx hRangeX hLpos hL1 hx1 hL14
  intro E hE hlogE r ρ hρpos hrlo hrhi hrho h73 v
  let l : ℝ := lam0 x
  let m : ℕ := Nat.ceil (1 / alpha x)
  let M : ℕ := Nat.ceil (Real.exp (C1 * (L x) ^ 2) * l)
  have hx0 : 0 < x := by linarith
  have hlpos : 0 < l := by
    dsimp [l, lam0]
    exact Real.rpow_pos_of_pos hLpos _
  have hll_nonneg : 0 ≤ Real.log (L x) := Real.log_nonneg hL1
  have halpha_pos : 0 < alpha x := by
    unfold alpha
    exact Real.rpow_pos_of_pos hx0 _
  have hRecE : ((recSet E m M).card : ℝ) ≤
      Real.exp ((Clo / 8) * Z x * Real.log (L x)) := by
    have h := hRecx E hE hlogE
    simpa [l, m, M] using h
  have hEprimes : ∀ p ∈ E, p.Prime := hE.2.1
  have hpE : ∀ p ∈ E, 0 < p := by
    intro p hp
    exact (hEprimes p hp).pos
  have hMbound : ∀ p ∈ E, (p : ℝ) * l ≤ (M : ℝ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpE p hp
    have hp_le : (p : ℝ) ≤ Real.exp (C1 * (L x) ^ 2) :=
      (Real.log_le_iff_le_exp hp_pos).mp (hlogE p hp)
    have hmul : (p : ℝ) * l ≤ Real.exp (C1 * (L x) ^ 2) * l :=
      mul_le_mul_of_nonneg_right hp_le hlpos.le
    have hceil : Real.exp (C1 * (L x) ^ 2) * l ≤ (M : ℝ) := by
      dsimp [M]
      exact Nat.le_ceil _
    exact hmul.trans hceil
  have hle_range : x ^ (-(4 / 5 : ℝ)) ≤ l ∧ l ≤ 1 / 10 := by
    simpa [l] using hRangeX
  have h73at : ∀ v : ℝ,
      (occCount (eta x) (translate v (Vset x E l)) : ℝ) ≤
        C73 * (Real.exp x / l) * (28 * l * ρ) ^ r := by
    intro v
    exact h73 l hle_range.1 hle_range.2 v
  let lam0' : ℝ := lam0 x
  have hlam0 : lam0 x = Real.exp (-2 * Real.log (L x)) := by
    unfold lam0
    rw [Real.rpow_def_of_pos hLpos]
    congr 1
    ring
  have hL32 : (L x) ^ ((3 : ℝ) / 2) =
      Real.exp ((3 / 2 : ℝ) * Real.log (L x)) := by
    rw [Real.rpow_def_of_pos hLpos]
    congr 1
    ring
  have hL2exp : (L x) ^ 2 = Real.exp (2 * Real.log (L x)) := by
    calc
      (L x) ^ 2 = (Real.exp (Real.log (L x))) ^ 2 := by
        rw [Real.exp_log hLpos]
      _ = Real.exp (2 * Real.log (L x)) := by
        rw [← Real.exp_nat_mul]
        norm_num
  have hdiv : Real.exp x / l = Real.exp x * (L x) ^ 2 := by
    dsimp [l]
    calc
      Real.exp x / lam0 x = Real.exp x * (Real.exp (-2 * Real.log (L x)))⁻¹ := by
        rw [hlam0, div_eq_mul_inv]
      _ = Real.exp x * Real.exp (-(-2 * Real.log (L x))) := by
        rw [← Real.exp_neg (-2 * Real.log (L x))]
      _ = Real.exp x * Real.exp (2 * Real.log (L x)) := by
        congr 2
        ring
      _ = Real.exp x * (L x) ^ 2 := by rw [hL2exp]
  have hbase_nn : 0 ≤ 28 * l * ρ := by positivity
  have hbase_le : 28 * l * ρ ≤ Real.exp (-(1 / 4 : ℝ) * Real.log (L x)) := by
    have hρle : ρ ≤ Crho * Real.exp ((3 / 2 : ℝ) * Real.log (L x)) := by
      have hρle' := hrho
      rw [hL32] at hρle'
      exact hρle'
    have hl_eq : l = Real.exp (-2 * Real.log (L x)) := by dsimp [l]; exact hlam0
    have hstep : 28 * l * ρ ≤
        28 * Real.exp (-2 * Real.log (L x)) *
          (Crho * Real.exp ((3 / 2 : ℝ) * Real.log (L x))) := by
      have hlam_pos : 0 < l := hlpos
      have h1 : 28 * l ≤ 28 * Real.exp (-2 * Real.log (L x)) := by
        rw [hl_eq]
      exact mul_le_mul h1 hρle hρpos.le (by positivity)
    have heq : 28 * Real.exp (-2 * Real.log (L x)) *
          (Crho * Real.exp ((3 / 2 : ℝ) * Real.log (L x))) =
        (28 * Crho) * Real.exp (-(1 / 2 : ℝ) * Real.log (L x)) := by
      have hexp : Real.exp (-2 * Real.log (L x)) *
            Real.exp ((3 / 2 : ℝ) * Real.log (L x)) =
          Real.exp (-(1 / 2 : ℝ) * Real.log (L x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        28 * Real.exp (-2 * Real.log (L x)) *
              (Crho * Real.exp ((3 / 2 : ℝ) * Real.log (L x))) =
            28 * Crho * (Real.exp (-2 * Real.log (L x)) *
              Real.exp ((3 / 2 : ℝ) * Real.log (L x))) := by ring
        _ = 28 * Crho * Real.exp (-(1 / 2 : ℝ) * Real.log (L x)) := by rw [hexp]
    have hstep2 : (28 * Crho) * Real.exp (-(1 / 2 : ℝ) * Real.log (L x)) ≤
        Real.exp ((1 / 4 : ℝ) * Real.log (L x)) *
          Real.exp (-(1 / 2 : ℝ) * Real.log (L x)) :=
      mul_le_mul_of_nonneg_right hL14 (Real.exp_pos _).le
    have hcombine : Real.exp ((1 / 4 : ℝ) * Real.log (L x)) *
          Real.exp (-(1 / 2 : ℝ) * Real.log (L x)) =
        Real.exp (-(1 / 4 : ℝ) * Real.log (L x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      28 * l * ρ ≤ 28 * Real.exp (-2 * Real.log (L x)) *
          (Crho * Real.exp ((3 / 2 : ℝ) * Real.log (L x))) := hstep
      _ = (28 * Crho) * Real.exp (-(1 / 2 : ℝ) * Real.log (L x)) := heq
      _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log (L x)) *
          Real.exp (-(1 / 2 : ℝ) * Real.log (L x)) := hstep2
      _ = Real.exp (-(1 / 4 : ℝ) * Real.log (L x)) := hcombine
  have hpow_le : (28 * l * ρ) ^ r ≤
      Real.exp (-(1 / 4 : ℝ) * Real.log (L x) * (r : ℝ)) := by
    calc
      (28 * l * ρ) ^ r ≤ (Real.exp (-(1 / 4 : ℝ) * Real.log (L x))) ^ r :=
        pow_le_pow_left₀ hbase_nn hbase_le r
      _ = Real.exp ((r : ℝ) * (-(1 / 4 : ℝ) * Real.log (L x))) := by
        rw [Real.exp_nat_mul]
      _ = Real.exp (-(1 / 4 : ℝ) * Real.log (L x) * (r : ℝ)) := by
        congr 1
        ring
  have hZpos : 0 < Z x := by
    unfold Z
    apply div_pos (Real.rpow_pos_of_pos hx0 _)
    exact Real.rpow_pos_of_pos hLpos _
  have hpow_le2 : Real.exp (-(1 / 4 : ℝ) * Real.log (L x) * (r : ℝ)) ≤
      Real.exp (-(Clo / 4) * Z x * Real.log (L x)) := by
    apply Real.exp_le_exp.mpr
    have hrlo' : Clo * Z x * Real.log (L x) ≤
        (r : ℝ) * Real.log (L x) :=
      mul_le_mul_of_nonneg_right hrlo hll_nonneg
    nlinarith
  have hcover : ∀ y ∈ translate v (Wset x E l),
      ∃ c ∈ recSet E m M, y ∈ translate (v + recSum E c) (Vset x E l) := by
    intro y hy
    have hyW : y - v ∈ Wset x E l := hy
    obtain ⟨c, hc_mem, hmemV⟩ :=
      wset_cover_record (x := x) (l := l) (E := E) (m := m) (M := M)
        hlpos halpha_pos hpE (le_rfl : Nat.ceil (1 / alpha x) ≤ m) hMbound hyW
    refine ⟨c, hc_mem, ?_⟩
    have hmem' : y - (v + recSum E c) ∈ Vset x E l := by
      have hcalc : y - (v + recSum E c) = (y - v) - recSum E c := by ring
      rw [hcalc]
      exact hmemV
    exact hmem'
  have hfin : ∀ c ∈ recSet E m M,
      (occCells (eta x) (translate (v + recSum E c) (Vset x E l))).Finite := by
    intro c hc
    have heta_pos : 0 < eta x := by unfold eta; positivity
    apply occCells_finite_of_abs_le (h := eta x)
      (B := |v + recSum E c| + l) heta_pos (by positivity)
    intro y hy
    exact abs_le_of_mem_translate_Vset hpE hy
  have hocc1_nat := occCount_le_sum_of_cover (h := eta x) (I := recSet E m M)
    (F := fun c => translate (v + recSum E c) (Vset x E l))
    (G := translate v (Wset x E l)) hcover hfin
  have hocc1 : (occCount (eta x) (translate v (Wset x E l)) : ℝ) ≤
      ∑ c ∈ recSet E m M,
        (occCount (eta x) (translate (v + recSum E c) (Vset x E l)) : ℝ) := by
    exact_mod_cast hocc1_nat
  have hsum_bound : ∑ c ∈ recSet E m M,
        (occCount (eta x) (translate (v + recSum E c) (Vset x E l)) : ℝ) ≤
      ((recSet E m M).card : ℝ) *
        (C73 * (Real.exp x / l) * (28 * l * ρ) ^ r) := by
    calc
      ∑ c ∈ recSet E m M,
          (occCount (eta x) (translate (v + recSum E c) (Vset x E l)) : ℝ) ≤
          ∑ _c ∈ recSet E m M,
            (C73 * (Real.exp x / l) * (28 * l * ρ) ^ r) := by
        apply Finset.sum_le_sum
        intro c hc
        exact h73at (v + recSum E c)
      _ = ((recSet E m M).card : ℝ) *
            (C73 * (Real.exp x / l) * (28 * l * ρ) ^ r) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hoccB : (occCount (eta x) (translate v (Wset x E l)) : ℝ) ≤
      ((recSet E m M).card : ℝ) *
        (C73 * (Real.exp x / l) * (28 * l * ρ) ^ r) := hocc1.trans hsum_bound
  have hoccC : (occCount (eta x) (translate v (Wset x E l)) : ℝ) ≤
      ((recSet E m M).card : ℝ) *
        (C73 * (Real.exp x * (L x) ^ 2) *
          Real.exp (-(Clo / 4) * Z x * Real.log (L x))) := by
    calc
      (occCount (eta x) (translate v (Wset x E l)) : ℝ) ≤
          ((recSet E m M).card : ℝ) *
            (C73 * (Real.exp x / l) * (28 * l * ρ) ^ r) := hoccB
      _ = ((recSet E m M).card : ℝ) *
            (C73 * (Real.exp x * (L x) ^ 2) * (28 * l * ρ) ^ r) := by
        rw [hdiv]
      _ ≤ ((recSet E m M).card : ℝ) *
            (C73 * (Real.exp x * (L x) ^ 2) *
              Real.exp (-(Clo / 4) * Z x * Real.log (L x))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (hpow_le.trans hpow_le2) (by positivity)
  have hRec_bound : ((recSet E m M).card : ℝ) ≤
      Real.exp ((Clo / 8) * Z x * Real.log (L x)) := hRecE
  have hAbs' : C73 * (L x) ^ 2 ≤ Real.exp ((Clo / 16) * Z x * Real.log (L x)) := by
    simpa [mul_assoc] using hAbsx
  have hpos_exp : 0 ≤ Real.exp x := (Real.exp_pos _).le
  calc
    (occCount (eta x) (translate v (Wset x E l)) : ℝ) ≤
        ((recSet E m M).card : ℝ) *
          (C73 * (Real.exp x * (L x) ^ 2) *
            Real.exp (-(Clo / 4) * Z x * Real.log (L x))) := hoccC
    _ = Real.exp x * (((recSet E m M).card : ℝ) * (C73 * (L x) ^ 2)) *
          Real.exp (-(Clo / 4) * Z x * Real.log (L x)) := by ring
    _ ≤ Real.exp x *
          (Real.exp ((Clo / 8) * Z x * Real.log (L x)) *
            Real.exp ((Clo / 16) * Z x * Real.log (L x))) *
          Real.exp (-(Clo / 4) * Z x * Real.log (L x)) := by
      have hmul : ((recSet E m M).card : ℝ) * (C73 * (L x) ^ 2) ≤
          Real.exp ((Clo / 8) * Z x * Real.log (L x)) *
            Real.exp ((Clo / 16) * Z x * Real.log (L x)) := by
        have hCnonneg : 0 ≤ C73 * (L x) ^ 2 := by positivity
        exact mul_le_mul hRec_bound hAbs' hCnonneg (Real.exp_pos _).le
      have h2 : Real.exp x * (((recSet E m M).card : ℝ) * (C73 * (L x) ^ 2)) ≤
          Real.exp x * (Real.exp ((Clo / 8) * Z x * Real.log (L x)) *
            Real.exp ((Clo / 16) * Z x * Real.log (L x))) :=
        mul_le_mul_of_nonneg_left hmul hpos_exp
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (x + (((Clo / 8) * Z x * Real.log (L x)) +
          ((Clo / 16) * Z x * Real.log (L x)) +
          (-(Clo / 4) * Z x * Real.log (L x)))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (x - (Clo / 16) * Z x * Real.log (L x)) := by
      apply Real.exp_le_exp.mpr
      have hT : 0 ≤ Z x * Real.log (L x) := mul_nonneg hZpos.le hll_nonneg
      nlinarith

end

end P312III
