import P312III.Hoeffding
import P312III.Lemma23
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- The set of centered residue vectors in the range of Lemma 2.2. -/
def residueVectors {k : ℕ} (p : Fin k → ℕ) (H U : ℝ) : Set (Fin k → ℝ) :=
  {v : Fin k → ℝ | ∃ q : ℤ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ U ∧
    (∀ j, |(cres (p j) q : ℝ)| ≤ H + 1) ∧
    v = fun j => (cres (p j) q : ℝ)}

/-- If the variance proxy `V = ∑ (M |c_i|)^2` vanishes, then the linear functional
vanishes identically on the coefficient box. -/
lemma box_sum_eq_zero_of_V_zero {d M : ℕ} (c : Fin d → ℝ)
    (hV : (∑ i : Fin d, ((M : ℝ) * |c i|) ^ 2) = 0)
    (b : Fin d → ℤ) (hb : b ∈ P312.coeffBox d M) :
    (∑ i, (b i : ℝ) * c i) = 0 := by
  have hterms : ∀ i : Fin d, ((M : ℝ) * |c i|) ^ 2 = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i => ((M : ℝ) * |c i|) ^ 2) (fun i hi => by positivity)).mp hV i (mem_univ i)
  apply sum_eq_zero
  intro i hi
  have hi0 := hterms i
  have hsq : (M : ℝ) * |c i| = 0 := sq_eq_zero_iff.mp hi0
  by_cases hM : M = 0
  · have hbabs : |b i| ≤ (M : ℤ) := (P312.coeffBox_mem).mp hb i
    have hM0 : (M : ℤ) = 0 := by simp [hM]
    rw [hM0] at hbabs
    have hb0 : |b i| = 0 := le_antisymm hbabs (abs_nonneg _)
    have hnat : ((b i).natAbs : ℤ) = 0 := by
      rw [Int.natCast_natAbs]
      exact hb0
    have hbi : b i = 0 := Int.natAbs_eq_zero.mp (by omega)
    simp [hbi]
  · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
    have hci_abs : |c i| = 0 := by
      rcases mul_eq_zero.mp hsq with h | h
      · linarith
      · exact h
    have hci : c i = 0 := abs_eq_zero.mp hci_abs
    simp [hci]

/-- Lemma 2.2 (dimension) of the manuscript. -/
theorem lemma22 {k d M : ℕ} (p : Fin k → ℕ) {P H U : ℝ}
    (hk : 0 < k) (hd : 0 < d) (hM : 0 < M)
    (hP : 0 < P) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hp : ∀ j, P ≤ (p j : ℝ))
    (h24 : 2 * (k : ℝ) *
      Real.exp (-(P ^ 2) / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2)) < 1 / 2)
    (h25 : ((2 * M + 1 : ℕ) : ℝ) ^ d / 2 > 2 * (d : ℝ) * (M : ℝ) * U + 1) :
    Module.finrank ℝ (Submodule.span ℝ (residueVectors p H U)) < d := by
  classical
  let Qfin : Finset ℤ := Finset.Icc (0 : ℤ) (⌊U⌋₊ : ℤ)
  let α := {q : ℤ // q ∈ Qfin ∧ ∀ j : Fin k, |(cres (p j) q : ℝ)| ≤ H + 1}
  let r : α → Fin k → ℤ := fun q j => cres (p j) q.1
  let t : α → ℤ := fun q => q.1
  have hαfinite : Finite α := by
    apply Finite.of_injective (fun i : α => (⟨i.1, i.2.1⟩ : {q : ℤ // q ∈ Qfin}))
    intro a b h
    apply Subtype.ext
    simpa using congrArg (fun x : {q : ℤ // q ∈ Qfin} => (x : ℤ)) h
  haveI : Finite α := hαfinite
  have hr : ∀ (i : α) (j : Fin k), (p j : ℤ) ∣ t i - r i j := by
    intro i j
    exact P312.centered_dvd (p j) i.1
  have ht : ∀ i : α, |t i| ≤ (⌊U⌋₊ : ℤ) := by
    intro i
    have hi : i.1 ∈ Finset.Icc (0 : ℤ) (⌊U⌋₊ : ℤ) := i.2.1
    rw [mem_Icc] at hi
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hfl0 : (0 : ℤ) ≤ (⌊U⌋₊ : ℤ) := by exact_mod_cast Nat.zero_le _
      have h0 : (0 : ℤ) ≤ i.1 := hi.1
      linarith
    · have hfl0 : (0 : ℤ) ≤ (⌊U⌋₊ : ℤ) := by exact_mod_cast Nat.zero_le _
      exact hi.2
  have hαbound (i : α) : 0 ≤ (i.1 : ℝ) ∧ (i.1 : ℝ) ≤ U := by
    have hi : i.1 ∈ Finset.Icc (0 : ℤ) (⌊U⌋₊ : ℤ) := i.2.1
    rw [mem_Icc] at hi
    have h0 : (0 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi.1
    have hle : (i.1 : ℝ) ≤ (⌊U⌋₊ : ℝ) := by exact_mod_cast hi.2
    have hfl : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le hU
    exact ⟨h0, hle.trans hfl⟩
  have hbounded (i : α) (j : Fin k) : |(r i j : ℝ)| ≤ H + 1 := i.2.2 j
  -- The one-coordinate Hoeffding tail bound.
  have hfailure (f : Fin d → α) (j : Fin k) :
      (((P312.coeffBox d M).filter fun b =>
        P ≤ 2 * |∑ i : Fin d, (b i : ℝ) * (r (f i) j : ℝ)|).card : ℝ) ≤
        2 * ((P312.coeffBox d M).card : ℝ) *
          Real.exp (-(P ^ 2) / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2)) := by
    let c : Fin d → ℝ := fun i => (r (f i) j : ℝ)
    let V : ℝ := ∑ i : Fin d, ((M : ℝ) * |c i|) ^ 2
    have hVle : V ≤ (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2 := by
      calc
        V ≤ ∑ _i : Fin d, (M : ℝ) ^ 2 * (H + 1) ^ 2 := by
          apply sum_le_sum
          intro i hi
          have hc : |c i| ≤ H + 1 := hbounded (f i) j
          calc
            ((M : ℝ) * |c i|) ^ 2 = (M : ℝ) ^ 2 * |c i| ^ 2 := by ring
            _ ≤ (M : ℝ) ^ 2 * (H + 1) ^ 2 := by
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hc 2)
                (sq_nonneg _)
        _ = (d : ℝ) * ((M : ℝ) ^ 2 * (H + 1) ^ 2) := by simp
        _ = (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2 := by ring
    by_cases hV0 : V = 0
    · have hsumzero : ∀ b ∈ P312.coeffBox d M,
          (∑ i : Fin d, (b i : ℝ) * c i) = 0 :=
        box_sum_eq_zero_of_V_zero c hV0
      have hempty : ((P312.coeffBox d M).filter fun b =>
          P ≤ 2 * |∑ i : Fin d, (b i : ℝ) * c i|) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        have hbm := mem_filter.mp hb
        rw [hsumzero b hbm.1, abs_zero, mul_zero] at hbm
        linarith [hbm.2]
      have hfilter_eq0 :
          ((P312.coeffBox d M).filter fun b =>
            P ≤ 2 * |∑ i : Fin d, (b i : ℝ) * (r (f i) j : ℝ)|) =
          ((P312.coeffBox d M).filter fun b =>
            P ≤ 2 * |∑ i : Fin d, (b i : ℝ) * c i|) := by
        apply filter_congr
        intro b hb
        rfl
      rw [hfilter_eq0, hempty]
      simp only [card_empty, Nat.cast_zero]
      positivity
    · have hVpos : 0 < V := lt_of_le_of_ne (by
        apply sum_nonneg; intro i hi; positivity) (Ne.symm hV0)
      have hmain := box_filter_abs_le d M c (lam := P / 2) (by linarith)
      have hfilter_eq :
          ((P312.coeffBox d M).filter fun b =>
            P ≤ 2 * |∑ i : Fin d, (b i : ℝ) * (r (f i) j : ℝ)|) =
          ((P312.coeffBox d M).filter fun b =>
            P / 2 ≤ |∑ i : Fin d, (b i : ℝ) * c i|) := by
        apply filter_congr
        intro b hb
        constructor <;> intro h
        · linarith
        · linarith
      rw [hfilter_eq]
      have hexp_le : Real.exp (-((P / 2) ^ 2) / (2 * V)) ≤
          Real.exp (-(P ^ 2) / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hDpos : 0 < (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2 := by positivity
        have h1 : (P / 2) ^ 2 = P ^ 2 / 4 := by ring
        rw [h1, neg_div]
        let D : ℝ := (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2
        have hquot : (P ^ 2 / 8) / D ≤ (P ^ 2 / 4) / (2 * V) := by
          have h := div_le_div_of_nonneg_left (a := P ^ 2 / 4) (b := 2 * D) (c := 2 * V)
            (by positivity) (by positivity) (by nlinarith [hVle])
          have hleft : (P ^ 2 / 4) / (2 * D) = (P ^ 2 / 8) / D := by
            have hDne : D ≠ 0 := by dsimp [D]; positivity
            field_simp [hDne]
            ring
          rwa [hleft] at h
        have hEq : (P ^ 2 / 8) / D =
            P ^ 2 / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2) := by
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
          have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
          have hH0 : H + 1 ≠ 0 := by positivity
          dsimp [D]
          field_simp [hd0, hM0, hH0]
        rw [hEq] at hquot
        simpa [neg_div] using neg_le_neg hquot
      calc
        (((P312.coeffBox d M).filter fun b =>
          P / 2 ≤ |∑ i : Fin d, (b i : ℝ) * c i|).card : ℝ)
            ≤ 2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) * Real.exp (-((P / 2) ^ 2) / (2 * V)) := by
              simpa [V] using hmain
        _ ≤ 2 * (((2 * M + 1 : ℕ) : ℝ) ^ d) *
              Real.exp (-(P ^ 2) / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2)) := by
              exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 2 * ((P312.coeffBox d M).card : ℝ) *
              Real.exp (-(P ^ 2) / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2)) := by
              rw [P312.coeffBox_card]
              push_cast
              ring
  -- Half of the box avoids all wrapping events simultaneously.
  have hmany : ∀ f : Fin d → α, ∃ B : Finset (Fin d → ℤ),
      2 * (d * (M * ⌊U⌋₊)) + 1 < B.card ∧
        ∀ b ∈ B, P312.NoWrap p (fun i j => r (f i) j) b ∧
          ∀ i, |b i| ≤ (M : ℤ) := by
    intro f
    let C : Finset (Fin d → ℤ) := P312.coeffBox d M
    let Good : Finset (Fin d → ℤ) := C.filter fun b =>
      P312.NoWrap p (fun i j => r (f i) j) b
    let Bad : Finset (Fin d → ℤ) := C.filter fun b =>
      ¬ P312.NoWrap p (fun i j => r (f i) j) b
    have hBadSub : Bad ⊆ Finset.univ.biUnion fun j : Fin k =>
        C.filter fun b => P ≤ 2 * |∑ i : Fin d, (b i : ℝ) * (r (f i) j : ℝ)| := by
      intro b hb
      have hbm := mem_filter.mp hb
      have hnot : ¬ P312.NoWrap p (fun i j => r (f i) j) b := hbm.2
      unfold P312.NoWrap at hnot
      have hexists : ∃ j : Fin k, (p j : ℤ) ≤ 2 * |∑ i : Fin d, b i * r (f i) j| := by
        by_contra hno
        push Not at hno
        exact hnot hno
      obtain ⟨j, hj⟩ := hexists
      apply mem_biUnion.mpr
      refine ⟨j, mem_univ j, mem_filter.mpr ⟨hbm.1, ?_⟩⟩
      have hreal : (p j : ℝ) ≤ 2 * |(∑ i : Fin d, b i * r (f i) j : ℤ)| := by
        exact_mod_cast hj
      have hcast : ((∑ i : Fin d, b i * r (f i) j : ℤ) : ℝ) =
          ∑ i : Fin d, (b i : ℝ) * (r (f i) j : ℝ) := by
        push_cast
        rfl
      rw [Int.cast_abs, hcast] at hreal
      exact (hp j).trans hreal
    have hBadCard : (Bad.card : ℝ) ≤
        2 * (k : ℝ) * (C.card : ℝ) *
          Real.exp (-(P ^ 2) / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2)) := by
      calc
        (Bad.card : ℝ) ≤ ((Finset.univ.biUnion fun j : Fin k =>
            C.filter fun b => P ≤ 2 * |∑ i : Fin d, (b i : ℝ) * (r (f i) j : ℝ)|).card : ℝ) := by
              exact_mod_cast card_le_card hBadSub
        _ ≤ (∑ j : Fin k, ((C.filter fun b =>
              P ≤ 2 * |∑ i : Fin d, (b i : ℝ) * (r (f i) j : ℝ)|).card : ℝ)) := by
              have := card_biUnion_le (s := (Finset.univ : Finset (Fin k)))
                (t := fun j => C.filter fun b =>
                  P ≤ 2 * |∑ i : Fin d, (b i : ℝ) * (r (f i) j : ℝ)|)
              -- Insert the real cast using the Nat inequality.
              have hnat := card_biUnion_le (s := (Finset.univ : Finset (Fin k)))
                (t := fun j => C.filter fun b =>
                  P ≤ 2 * |∑ i : Fin d, (b i : ℝ) * (r (f i) j : ℝ)|)
              exact_mod_cast hnat
        _ ≤ ∑ _j : Fin k, (2 * (C.card : ℝ) *
              Real.exp (-(P ^ 2) / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2))) := by
              apply sum_le_sum
              intro j hj
              simpa [C] using hfailure f j
        _ = 2 * (k : ℝ) * (C.card : ℝ) *
              Real.exp (-(P ^ 2) / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2)) := by
              simp
              ring
    have hCpos : (0 : ℝ) < (C.card : ℝ) := by
      rw [show C = P312.coeffBox d M from rfl, P312.coeffBox_card]
      have hbase : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
      positivity
    have hBadLtHalf : (Bad.card : ℝ) < (C.card : ℝ) / 2 := by
      calc
        (Bad.card : ℝ) ≤ 2 * (k : ℝ) * (C.card : ℝ) *
            Real.exp (-(P ^ 2) / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2)) := hBadCard
        _ = (C.card : ℝ) * (2 * (k : ℝ) *
            Real.exp (-(P ^ 2) / (8 * (d : ℝ) * (M : ℝ) ^ 2 * (H + 1) ^ 2))) := by ring
        _ < (C.card : ℝ) * (1 / 2) := by
            exact mul_lt_mul_of_pos_left h24 hCpos
        _ = (C.card : ℝ) / 2 := by ring
    have hsplit : C.card = Good.card + Bad.card := by
      have := card_filter_add_card_filter_not (s := C)
        (p := fun b => P312.NoWrap p (fun i j => r (f i) j) b)
      simpa [Good, Bad] using this.symm
    have hGoodHalf : (C.card : ℝ) / 2 < (Good.card : ℝ) := by
      have hsplitR : (C.card : ℝ) = (Good.card : ℝ) + (Bad.card : ℝ) := by
        rw [hsplit]; push_cast; ring
      linarith
    have hGoodLarge : 2 * (d * (M * ⌊U⌋₊)) + 1 < Good.card := by
      have hfloor : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le hU
      have hTle : (2 * (d * (M * ⌊U⌋₊)) + 1 : ℝ) ≤
          2 * (d : ℝ) * (M : ℝ) * U + 1 := by
        have hdM : 0 ≤ (d : ℝ) * (M : ℝ) := by positivity
        have hmult : (d : ℝ) * (M : ℝ) * (⌊U⌋₊ : ℝ) ≤ (d : ℝ) * (M : ℝ) * U :=
          mul_le_mul_of_nonneg_left hfloor hdM
        push_cast
        nlinarith
      have hhalf : (2 * (d * (M * ⌊U⌋₊)) + 1 : ℝ) < (C.card : ℝ) / 2 := by
        have hc : (C.card : ℝ) = ((2 * M + 1 : ℕ) : ℝ) ^ d := by
          simp [C, P312.coeffBox_card]
        rw [hc]
        linarith
      have hltR : (2 * (d * (M * ⌊U⌋₊)) + 1 : ℝ) < (Good.card : ℝ) := hhalf.trans hGoodHalf
      exact_mod_cast hltR
    refine ⟨Good, hGoodLarge, ?_⟩
    intro b hb
    have hbm := mem_filter.mp hb
    exact ⟨hbm.2, (P312.coeffBox_mem).mp hbm.1⟩
  have hdim := P312.sampled_dim_lt (α := α) (κ := Fin k) (d := d) (M := M)
    (T := ⌊U⌋₊) (p := p) (r := r) (t := t) hr ht hmany
  have hset : Set.range (fun (i : α) (j : Fin k) => (r i j : ℝ)) =
      residueVectors p H U := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i.1, (hαbound i).1, (hαbound i).2, ?_, rfl⟩
      intro j
      exact hbounded i j
    · rintro ⟨q, hq0, hqU, hqbound, rfl⟩
      have hqnonneg : (0 : ℤ) ≤ q := by exact_mod_cast hq0
      have hqfloor : q ≤ (⌊U⌋₊ : ℤ) := by
        have hqZ : ((q.natAbs : ℕ) : ℤ) = q := by
          rw [Int.natCast_natAbs, abs_of_nonneg hqnonneg]
        have hqR : ((q.natAbs : ℕ) : ℝ) = (q : ℝ) := by
          simpa using congrArg (fun z : ℤ => (z : ℝ)) hqZ
        have hnat : q.natAbs ≤ ⌊U⌋₊ := Nat.le_floor (by rwa [hqR])
        have hnatZ : (q.natAbs : ℤ) ≤ (⌊U⌋₊ : ℤ) := by exact_mod_cast hnat
        rwa [hqZ] at hnatZ
      have hqfloor0 : (0 : ℤ) ≤ q := by exact_mod_cast hq0
      let i : α := ⟨q, mem_Icc.mpr ⟨hqfloor0, hqfloor⟩, hqbound⟩
      refine ⟨i, ?_⟩
      rfl
  rw [hset] at hdim
  exact hdim

end

end P312III
