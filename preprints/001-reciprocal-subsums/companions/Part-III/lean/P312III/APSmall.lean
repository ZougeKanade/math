import P312III.APFourier

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

@[expose] public section

namespace P312III

open Finset

noncomputable section

lemma int_not_dvd_of_natAbs_lt {p : ℕ} (hp : 0 < p) {c : ℤ} (hc0 : c ≠ 0)
    (hlt : c.natAbs < p) : ¬ (((p : ℤ)) ∣ c) := by
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by
    intro h0
    apply hc0
    rw [hk, h0]
    simp
  have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
  have hcab : c.natAbs = p * k.natAbs := by
    rw [hk, Int.natAbs_mul]
    simp
  have hle : p ≤ c.natAbs := by
    calc
      p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * k.natAbs := Nat.mul_le_mul_left p hkpos
      _ = c.natAbs := hcab.symm
  omega

/-- A nontrivial integer linear combination of reciprocals of distinct primes
with reduced numerators strictly smaller than the respective prime has
denominator bounded below by `1 / product`. -/
lemma linear_comb_primes_ne_zero {ι : Type} [DecidableEq ι] {T : Finset ι}
    {p : ι → ℕ} {c : ι → ℤ}
    (hne : T.Nonempty) (hp : ∀ i ∈ T, (p i).Prime) (hinj : Set.InjOn p T)
    (hc0 : ∀ i ∈ T, c i ≠ 0) (hclt : ∀ i ∈ T, |(c i : ℝ)| < (p i : ℝ)) :
    (∑ i ∈ T, (c i : ℝ) / (p i : ℝ)) ≠ 0 ∧
      (1 : ℝ) / (∏ i ∈ T, (p i : ℝ)) ≤
        |∑ i ∈ T, (c i : ℝ) / (p i : ℝ)| := by
  classical
  let D : ℕ := ∏ i ∈ T, p i
  have hp_pos : ∀ i ∈ T, 0 < p i := fun i hi => (hp i hi).pos
  have hDposNat : 0 < D := by
    apply Finset.prod_pos
    intro i hi
    exact hp_pos i hi
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDposNat
  let q : ι → ℕ := fun i => D / p i
  have hq_mul : ∀ i ∈ T, q i * p i = D := by
    intro i hi
    dsimp [q, D]
    exact Nat.div_mul_cancel (Finset.dvd_prod_of_mem p hi)
  have hqpos : ∀ i ∈ T, 0 < q i := by
    intro i hi
    have hmul := hq_mul i hi
    by_contra hq0
    have hq0' : q i = 0 := by omega
    rw [hq0', zero_mul] at hmul
    omega
  have hq_eq_erase : ∀ i ∈ T, q i = ∏ j ∈ T.erase i, p j := by
    intro i hi
    apply Nat.eq_of_mul_eq_mul_right (hp_pos i hi)
    rw [hq_mul i hi]
    exact (Finset.prod_erase_mul T p hi).symm
  let N : ℤ := ∑ i ∈ T, c i * (q i : ℤ)
  -- Numerator is nonzero via reduction modulo one prime.
  have hN_ne : N ≠ 0 := by
    intro hN0
    obtain ⟨i0, hi0⟩ := hne
    haveI : Fact (p i0).Prime := ⟨hp i0 hi0⟩
    have hmod_zero : (N : ZMod (p i0)) = 0 := by rw [hN0]; simp
    have hterm_zero : ∀ i ∈ T, i ≠ i0 →
        ((c i : ZMod (p i0)) * ((q i : ℕ) : ZMod (p i0))) = 0 := by
      intro i hi hne_i
      have hdiv : p i0 ∣ q i := by
        rw [hq_eq_erase i hi]
        exact Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨hne_i.symm, hi0⟩)
      have hqcast : ((q i : ℕ) : ZMod (p i0)) = 0 :=
        (ZMod.natCast_eq_zero_iff (q i) (p i0)).mpr hdiv
      rw [hqcast, mul_zero]
    have hNcast : (N : ZMod (p i0)) =
        (c i0 : ZMod (p i0)) * ∏ k ∈ T.erase i0, ((p k : ℕ) : ZMod (p i0)) := by
      dsimp [N]
      push_cast
      rw [Finset.sum_eq_single i0]
      · have hqi := hq_eq_erase i0 hi0
        rw [hqi]
        push_cast
        rfl
      · intro i hi hne_i
        exact hterm_zero i hi hne_i
      · intro hi_not
        exact absurd hi0 hi_not
    have hc_cast_ne : (c i0 : ZMod (p i0)) ≠ 0 := by
      intro hzero
      have hdvd : ((p i0 : ℕ) : ℤ) ∣ c i0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (c i0) (p i0)).mp hzero
      have hlt_abs : |(c i0 : ℝ)| < (p i0 : ℝ) := hclt i0 hi0
      have hlt_nat : (c i0).natAbs < p i0 := by
        have h1 : ((|(c i0 : ℝ)|) : ℝ) = ((c i0).natAbs : ℝ) := by
          have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (c i0))
          simpa [Int.cast_abs] using h.symm
        have h2 : ((c i0).natAbs : ℝ) < (p i0 : ℝ) := by
          rw [← h1]; exact hlt_abs
        exact_mod_cast h2
      exact int_not_dvd_of_natAbs_lt (hp_pos i0 hi0) (hc0 i0 hi0) hlt_nat hdvd
    have hprod_ne : (∏ k ∈ T.erase i0, ((p k : ℕ) : ZMod (p i0))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      have hk_mem : k ∈ T := (Finset.mem_erase.mp hk).2
      have hk_ne : k ≠ i0 := (Finset.mem_erase.mp hk).1
      have hpk_eq_ne : p i0 ≠ p k := by
        intro heq
        exact hk_ne (hinj hk_mem hi0 heq.symm)
      have hnotdvd : ¬ (p i0 ∣ p k) := by
        intro hd
        have heq := (Nat.prime_dvd_prime_iff_eq (hp i0 hi0) (hp k hk_mem)).mp hd
        exact hpk_eq_ne heq
      exact (ZMod.natCast_eq_zero_iff (p k) (p i0)).not.mpr hnotdvd
    have hprod_term_ne :
        (c i0 : ZMod (p i0)) * ∏ k ∈ T.erase i0, ((p k : ℕ) : ZMod (p i0)) ≠ 0 :=
      mul_ne_zero hc_cast_ne hprod_ne
    rw [hNcast] at hmod_zero
    exact hprod_term_ne hmod_zero
  -- Real identity `sum = N / D`.
  have hsum_eq : (∑ i ∈ T, (c i : ℝ) / (p i : ℝ)) = (N : ℝ) / (D : ℝ) := by
    have hterm (i : ι) (hi : i ∈ T) :
        (c i : ℝ) / (p i : ℝ) =
          (((c i * (q i : ℤ) : ℤ)) : ℝ) / (D : ℝ) := by
      have hpR : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp_pos i hi).ne'
      have hqD : (q i : ℝ) * (p i : ℝ) = (D : ℝ) := by
        exact_mod_cast hq_mul i hi
      rw [div_eq_div_iff hpR hDposR.ne']
      push_cast
      calc
        (c i : ℝ) * (D : ℝ) = (c i : ℝ) * ((q i : ℝ) * (p i : ℝ)) := by rw [hqD]
        _ = ((c i : ℝ) * (q i : ℝ)) * (p i : ℝ) := by ring
    calc
      (∑ i ∈ T, (c i : ℝ) / (p i : ℝ))
          = ∑ i ∈ T, (((c i * (q i : ℤ) : ℤ)) : ℝ) / (D : ℝ) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hterm i hi
      _ = (∑ i ∈ T, (((c i * (q i : ℤ) : ℤ)) : ℝ)) / (D : ℝ) := by
              rw [Finset.sum_div]
      _ = (N : ℝ) / (D : ℝ) := by
              congr 1
              dsimp [N]
              push_cast
              rfl
  have hN_ne_R : (N : ℝ) ≠ 0 := by exact_mod_cast hN_ne
  have hNabs : (1 : ℝ) ≤ |(N : ℝ)| := by
    have h := Int.one_le_abs hN_ne
    have hcast : ((1 : ℤ) : ℝ) ≤ ((|N| : ℤ) : ℝ) := by exact_mod_cast h
    rwa [Int.cast_abs] at hcast
  have hprod_cast : (∏ i ∈ T, (p i : ℝ)) = (D : ℝ) := by
    dsimp [D]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [hsum_eq]
    exact div_ne_zero hN_ne_R hDposR.ne'
  · rw [hsum_eq, abs_div, abs_of_pos hDposR, hprod_cast]
    have hpos : (0 : ℝ) < |(N : ℝ)| := by linarith
    calc
      (1 : ℝ) / (D : ℝ)
          ≤ |(N : ℝ)| / (D : ℝ) :=
            div_le_div_of_nonneg_right hNabs hDposR.le

/-- If all elements of a finite set of positive integers are `< A` and the full
product is at least `A`, there is a subset whose product lies in `[A, A^2)`. -/
lemma exists_subset_prod_between {α : Type} [DecidableEq α] (T : Finset α) (p : α → ℕ)
    {A : ℝ} (hA : 1 < A)
    (hpos : ∀ i ∈ T, 0 < p i)
    (hall : ∀ i ∈ T, (p i : ℝ) < A)
    (hprod : A ≤ ∏ i ∈ T, (p i : ℝ)) :
    ∃ S ⊆ T, A ≤ ∏ i ∈ S, (p i : ℝ) ∧ ∏ i ∈ S, (p i : ℝ) < A ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp at hprod
      linarith
  | @insert a T ha ih =>
      have hposT : ∀ i ∈ T, 0 < p i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
      have hallT : ∀ i ∈ T, (p i : ℝ) < A := fun i hi => hall i (Finset.mem_insert_of_mem hi)
      by_cases hge : A ≤ ∏ i ∈ T, (p i : ℝ)
      · rcases ih hposT hallT hge with ⟨S, hST, hSA, hSA2⟩
        exact ⟨S, hST.trans (Finset.subset_insert a T), hSA, hSA2⟩
      · refine ⟨insert a T, fun x hx => hx, hprod, ?_⟩
        rw [Finset.prod_insert ha]
        have hTlt : ∏ i ∈ T, (p i : ℝ) < A := lt_of_not_ge hge
        have hTnn : 0 ≤ ∏ i ∈ T, (p i : ℝ) :=
          Finset.prod_nonneg (fun i hi => by positivity)
        have ha_lt : (p a : ℝ) < A := hall a (Finset.mem_insert_self a T)
        nlinarith

/-- Box in which the coordinates in `S0` are fixed to zero. -/
def fixedZeroBox {m : ℕ} (U : Fin m → ℕ) (S0 : Finset (Fin m)) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun j : Fin m => if j ∈ S0 then ({0} : Finset ℕ) else Finset.range (U j)

lemma fixedZeroBox_card {m : ℕ} (U : Fin m → ℕ) (S0 : Finset (Fin m)) :
    (fixedZeroBox U S0).card =
      ∏ j ∈ (Finset.univ.filter fun j : Fin m => j ∉ S0), U j := by
  classical
  unfold fixedZeroBox
  rw [Fintype.card_piFinset]
  have h1 : (∏ j : Fin m,
      (if j ∈ S0 then ({0} : Finset ℕ) else Finset.range (U j)).card) =
      ∏ j : Fin m, (if j ∈ S0 then (1 : ℕ) else U j) := by
    apply Finset.prod_congr rfl
    intro j hj
    by_cases hmem : j ∈ S0 <;> simp [hmem]
  rw [h1]
  rw [← Fintype.prod_ite_mem (s := (Finset.univ.filter fun j : Fin m => j ∉ S0))
    (f := fun j : Fin m => U j)]
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hmem : j ∈ S0
  · have hnot : j ∉ (Finset.univ.filter fun j : Fin m => j ∉ S0) := by simp [hmem]
    simp [hmem, hnot]
  · have hmem' : j ∈ (Finset.univ.filter fun j : Fin m => j ∉ S0) := by simp [hmem]
    simp [hmem, hmem']

lemma wBox_card_factor (x : ℝ) (m Q : ℕ) {k : ℕ} (f : Fin k → ℕ)
    (S0 : Finset (Fin k)) :
    (wBox x m Q f).card =
      (∏ j ∈ S0, apStepCap x m Q (f j)) *
        (fixedZeroBox (fun j => apStepCap x m Q (f j)) S0).card := by
  classical
  let U : Fin k → ℕ := fun j => apStepCap x m Q (f j)
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (s := (Finset.univ : Finset (Fin k))) (p := fun j => j ∈ S0) (f := U)
  have hfilt : (Finset.univ.filter fun j : Fin k => j ∈ S0) = S0 := by
    ext j; simp
  rw [wBox_card]
  rw [← hsplit, hfilt]
  dsimp [U]
  rw [fixedZeroBox_card]

/-- Zero out the coordinates in `S0`. -/
def zeroOn {m : ℕ} (S0 : Finset (Fin m)) (u : Fin m → ℕ) : Fin m → ℕ :=
  fun j => if j ∈ S0 then 0 else u j

lemma zeroOn_mem_fixedZeroBox {m : ℕ} (U : Fin m → ℕ) (S0 : Finset (Fin m))
    {u : Fin m → ℕ} (hu : ∀ j, u j < U j) :
    zeroOn S0 u ∈ fixedZeroBox U S0 := by
  unfold zeroOn fixedZeroBox
  rw [Fintype.mem_piFinset]
  intro j
  by_cases hmem : j ∈ S0
  · simp [hmem]
  · simp [hmem, Finset.mem_range.mpr (hu j)]

lemma card_fiber_le_of_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (C : Finset α) (f : α → β) (t : Finset β) (M : ℕ)
    (Hf : ∀ a ∈ C, f a ∈ t)
    (hfib : ∀ b ∈ t, (C.filter fun a => f a = b).card ≤ M) :
    C.card ≤ M * t.card := by
  classical
  exact Finset.card_le_mul_card_image_of_maps_to (f := f) (s := C) (t := t) Hf M
    (fun b hb => hfib b hb)

/-- Conditional collision bound for a difference vector with fewer than `m/100`
nonzero entries. -/
lemma small_support_box_bound
    (x : ℝ) (m Q : ℕ) {E : Finset ℕ}
    (f : Fin m → ℕ) (d : Fin m → ℤ) {h : ℝ}
    (T : Finset (Fin m))
    (hT : ∀ i, i ∈ T ↔ d i ≠ 0)
    (hne : T.Nonempty)
    (hE : Config x E) (hQ : 2 ≤ Q)
    (hf_inj : Function.Injective f)
    (hfE : ∀ i, f i ∈ E)
    (hhpos : 0 < h)
    (hd_abs : ∀ i, |d i| ≤ ((Q - 1 : ℕ) : ℤ))
    (hU_geom : ∀ i ∈ T,
      ((Q - 1 : ℕ) : ℝ) * (apStepCap x m Q (f i) : ℝ) < (f i : ℝ))
    (hUpos_all : ∀ i, 0 < apStepCap x m Q (f i))
    (hAlower : Real.exp (x / 3) ≤ 1 / h)
    (hbigfrac : ∀ i ∈ T, Real.exp (x / 3) ≤ (f i : ℝ) →
      3 * (2 * h * (f i : ℝ) + 1) / (apStepCap x m Q (f i) : ℝ) ≤
        Real.exp (-(x / 10)))
    (hprefixU : ∀ S ⊆ T, Real.exp (x / 3) ≤ ∏ i ∈ S, (f i : ℝ) →
      Real.exp (x / 10) ≤
        ∏ i ∈ S, (apStepCap x m Q (f i) : ℝ))
    (hspace : 2 * h * (Real.exp (x / 3)) ^ 2 < 1) :
    ((((wBox x m Q f).filter (fun u => |apDiffSum f d u| ≤ h)).card : ℝ) /
      ((wBox x m Q f).card : ℝ)) ≤ Real.exp (-(x / 10)) := by
  classical
  let U : Fin m → ℕ := fun i => apStepCap x m Q (f i)
  let box := wBox x m Q f
  let C := box.filter fun u => |apDiffSum f d u| ≤ h
  let A : ℝ := Real.exp (x / 3)
  have hA1 : 1 < A := by
    dsimp [A]
    rw [Real.one_lt_exp_iff]
    linarith [hE.hx]
  have hApos : 0 < A := by linarith
  have hprime : ∀ i, (f i).Prime := fun i => Config.primes hE (f i) (hfE i)
  have hppos : ∀ i, 0 < f i := fun i => (hprime i).pos
  let DR : ℝ := ∏ i ∈ T, (f i : ℝ)
  have hDRpos : 0 < DR := by
    dsimp [DR]
    exact Finset.prod_pos (fun i hi => by exact_mod_cast hppos i)
  have hboxposNat : 0 < (wBox x m Q f).card := wBox_card_pos x m Q f hUpos_all
  have hboxposR : (0 : ℝ) < ((wBox x m Q f).card : ℝ) := by exact_mod_cast hboxposNat
  have hsmall_case : h * DR < 1 → C = ∅ := by
    intro hDsmall
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u huC
    have huBox : u ∈ wBox x m Q f := (Finset.mem_filter.mp huC).1
    have hcoll : |apDiffSum f d u| ≤ h := (Finset.mem_filter.mp huC).2
    let c : Fin m → ℤ := fun i => d i * ((u i + 1 : ℕ) : ℤ)
    have hinjT : Set.InjOn f (T : Set (Fin m)) := hf_inj.injOn
    have hc0 : ∀ i ∈ T, c i ≠ 0 := by
      intro i hi
      have hdi : d i ≠ 0 := (hT i).mp hi
      have hsucc_nat : (u i + 1 : ℕ) ≠ 0 := by omega
      have hsucc : ((u i + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hsucc_nat
      exact mul_ne_zero hdi hsucc
    have hclt : ∀ i ∈ T, |(c i : ℝ)| < (f i : ℝ) := by
      intro i hi
      have hu_lt_nat : u i < U i := (mem_wBox_iff.mp huBox) i
      have hleU : (u i : ℝ) + 1 ≤ (U i : ℝ) := by
        have hle_nat : u i + 1 ≤ U i := by omega
        exact_mod_cast hle_nat
      have hdR : |(d i : ℝ)| ≤ ((Q - 1 : ℕ) : ℝ) := by
        have h := hd_abs i
        have hcast : ((|d i| : ℤ) : ℝ) = |(d i : ℝ)| := by
          simpa [Int.cast_abs]
        rw [← hcast]
        exact_mod_cast h
      have hcabs : |(c i : ℝ)| = |(d i : ℝ)| * ((u i : ℝ) + 1) := by
        dsimp [c]
        push_cast
        rw [abs_mul]
        have hnonneg : 0 ≤ (u i : ℝ) + 1 := by positivity
        rw [abs_of_nonneg hnonneg]
      rw [hcabs]
      calc
        |(d i : ℝ)| * ((u i : ℝ) + 1)
            ≤ ((Q - 1 : ℕ) : ℝ) * (U i : ℝ) :=
              mul_le_mul hdR hleU (by positivity) (by positivity)
        _ < (f i : ℝ) := hU_geom i hi
    have hlc := linear_comb_primes_ne_zero (T := T) (p := f) (c := c)
      hne (fun i hi => hprime i) hinjT hc0 hclt
    have hsumT : (∑ i ∈ T, (c i : ℝ) / (f i : ℝ)) = apDiffSum f d u := by
      unfold apDiffSum
      apply Finset.sum_subset (Finset.subset_univ T)
      intro i hiU hiNotT
      have hdi : d i = 0 := by
        by_contra hdi
        exact hiNotT ((hT i).mpr hdi)
      simp [c, hdi]
    have hlow : (1 : ℝ) / DR ≤ |apDiffSum f d u| := by
      rw [← hsumT]
      exact hlc.2
    have hle_h : (1 : ℝ) / DR ≤ h := hlow.trans hcoll
    have h1le : (1 : ℝ) ≤ h * DR := by
      have := mul_le_mul_of_nonneg_right hle_h hDRpos.le
      have hcancel : (1 / DR) * DR = 1 := by field_simp [hDRpos.ne']
      rwa [hcancel] at this
    linarith
  by_cases hDsmall : h * DR < 1
  · have hCempty := hsmall_case hDsmall
    have hCcard : (C.card : ℝ) = 0 := by simp [C, hCempty]
    rw [show ((((wBox x m Q f).filter (fun u => |apDiffSum f d u| ≤ h)).card : ℝ) /
        ((wBox x m Q f).card : ℝ)) = (C.card : ℝ) / (box.card : ℝ) from rfl]
    rw [hCcard]
    simp [div_eq_mul_inv]
    exact (Real.exp_pos _).le

  · have hDRge : A ≤ DR := by
      have h1 : (1 : ℝ) ≤ h * DR := le_of_not_gt hDsmall
      have hinv : (1 : ℝ) / h ≤ DR := by
        rw [div_le_iff₀ hhpos]
        linarith
      exact hAlower.trans hinv
    by_cases hbigp : ∃ i ∈ T, A ≤ (f i : ℝ)
    · obtain ⟨i0, hi0T, hi0big⟩ := hbigp
      let S0 : Finset (Fin m) := {i0}
      let restBox := fixedZeroBox U S0
      let M : ℕ := Nat.ceil (2 * h * (f i0 : ℝ))
      let n : ℕ := 2 * M + 1
      have hfiber : ∀ b ∈ restBox,
          (C.filter fun u => zeroOn S0 u = b).card ≤ n := by
        intro b hb
        let F := C.filter fun u => zeroOn S0 u = b
        by_cases hF : F.Nonempty
        · obtain ⟨u0, hu0F⟩ := hF
          have hu0C : u0 ∈ C := (Finset.mem_filter.mp hu0F).1
          have hu0Box : u0 ∈ wBox x m Q f := (Finset.mem_filter.mp hu0C).1
          have hu0Coll : |apDiffSum f d u0| ≤ h := (Finset.mem_filter.mp hu0C).2
          have hu0rest : zeroOn S0 u0 = b := (Finset.mem_filter.mp hu0F).2
          let I : Finset ℕ := Finset.Icc (u0 i0 - M) (u0 i0 + M)
          have hIF : F.image (fun u => u i0) ⊆ I := by
            intro v hv
            rw [Finset.mem_image] at hv
            obtain ⟨u, huF, rfl⟩ := hv
            have huC : u ∈ C := (Finset.mem_filter.mp huF).1
            have huBox : u ∈ wBox x m Q f := (Finset.mem_filter.mp huC).1
            have huColl : |apDiffSum f d u| ≤ h := (Finset.mem_filter.mp huC).2
            have hurest : zeroOn S0 u = b := (Finset.mem_filter.mp huF).2
            have hsame (j : Fin m) (hj : j ≠ i0) : u j = u0 j := by
              have h1 : zeroOn S0 u j = b j := by
                have := congrFun hurest j; simpa using this
              have h2 : zeroOn S0 u0 j = b j := by
                have := congrFun hu0rest j; simpa using this
              have heq : zeroOn S0 u j = zeroOn S0 u0 j := h1.trans h2.symm
              simpa [zeroOn, S0, hj] using heq
            have hdiff_sum : apDiffSum f d u - apDiffSum f d u0 =
                (d i0 : ℝ) * (((u i0 : ℝ) - (u0 i0 : ℝ)) / (f i0 : ℝ)) := by
              unfold apDiffSum
              rw [← Finset.sum_sub_distrib]
              rw [Finset.sum_eq_single i0]
              · have hfi_ne : (f i0 : ℝ) ≠ 0 := by
                  exact_mod_cast (hppos i0).ne'
                push_cast
                field_simp [hfi_ne]
                ring
              · intro j hj hi
                have hsamej : u j = u0 j := hsame j hi
                simp [hsamej]
              · intro hi_not
                exact absurd (Finset.mem_univ i0) hi_not
            have hdiff_abs_le : |apDiffSum f d u - apDiffSum f d u0| ≤ 2 * h := by
              calc
                |apDiffSum f d u - apDiffSum f d u0|
                    ≤ |apDiffSum f d u| + |apDiffSum f d u0| := abs_sub _ _
                _ ≤ h + h := add_le_add huColl hu0Coll
                _ = 2 * h := by ring
            have hfi_pos : 0 < (f i0 : ℝ) := by exact_mod_cast hppos i0
            have hdi_ne : d i0 ≠ 0 := (hT i0).mp hi0T
            have hdi_abs_ge1 : (1 : ℝ) ≤ |(d i0 : ℝ)| := by
              have h1 : (1 : ℤ) ≤ |d i0| := Int.one_le_abs hdi_ne
              have hcast : ((|d i0| : ℤ) : ℝ) = |(d i0 : ℝ)| := by
                simpa [Int.cast_abs]
              rw [← hcast]
              exact_mod_cast h1
            have hstep_abs : |(d i0 : ℝ)| *
                |((u i0 : ℝ) - (u0 i0 : ℝ)) / (f i0 : ℝ)| ≤ 2 * h := by
              have := hdiff_abs_le
              rw [hdiff_sum, abs_mul] at this
              exact this
            have hquot_le : |((u i0 : ℝ) - (u0 i0 : ℝ)) / (f i0 : ℝ)| ≤ 2 * h := by
              have hnonneg_abs : 0 ≤ |((u i0 : ℝ) - (u0 i0 : ℝ)) / (f i0 : ℝ)| := abs_nonneg _
              nlinarith
            have hquot_abs_eq : |((u i0 : ℝ) - (u0 i0 : ℝ)) / (f i0 : ℝ)| =
                |(u i0 : ℝ) - (u0 i0 : ℝ)| / (f i0 : ℝ) := by
              rw [abs_div, abs_of_pos hfi_pos]
            rw [hquot_abs_eq] at hquot_le
            have hdiff_le_L : |(u i0 : ℝ) - (u0 i0 : ℝ)| ≤ 2 * h * (f i0 : ℝ) := by
              rw [div_le_iff₀ hfi_pos] at hquot_le
              linarith
            have hL_le_M : 2 * h * (f i0 : ℝ) ≤ (M : ℝ) := by
              dsimp [M]
              exact Nat.le_ceil _
            have hdiff_le_M : |(u i0 : ℝ) - (u0 i0 : ℝ)| ≤ (M : ℝ) := hdiff_le_L.trans hL_le_M
            have hdiff_int : |((u i0 : ℤ) - (u0 i0 : ℤ))| ≤ (M : ℤ) := by
              have hR_int : ((|((u i0 : ℤ) - (u0 i0 : ℤ))| : ℤ) : ℝ) ≤ (M : ℝ) := by
                have heq : ((|((u i0 : ℤ) - (u0 i0 : ℤ))| : ℤ) : ℝ) =
                    |(u i0 : ℝ) - (u0 i0 : ℝ)| := by
                  rw [Int.cast_abs]
                  push_cast
                  rfl
                rwa [heq]
              exact_mod_cast hR_int
            have hbounds := abs_le.mp hdiff_int
            have hmem : u i0 ∈ I := by
              dsimp [I]
              rw [Finset.mem_Icc]
              omega
            exact hmem
          have hinj_on : Set.InjOn (fun u : Fin m → ℕ => u i0) (F : Set (Fin m → ℕ)) := by
            intro u hu v hv huv
            have huF : u ∈ F := hu
            have hvF : v ∈ F := hv
            have hurest : zeroOn S0 u = b := (Finset.mem_filter.mp huF).2
            have hvrest : zeroOn S0 v = b := (Finset.mem_filter.mp hvF).2
            funext j
            by_cases hj : j = i0
            · subst hj; exact huv
            · have h1 : zeroOn S0 u j = b j := by
                have := congrFun hurest j; simpa using this
              have h2 : zeroOn S0 v j = b j := by
                have := congrFun hvrest j; simpa using this
              have heq : zeroOn S0 u j = zeroOn S0 v j := h1.trans h2.symm
              simpa [zeroOn, S0, hj] using heq
          have hcardF_image : (F.image (fun u => u i0)).card = F.card := by
            rw [Finset.card_image_of_injOn hinj_on]
          have hIcard : I.card ≤ n := by
            dsimp [I, n]
            rw [Nat.card_Icc]
            omega
          calc
            F.card = (F.image (fun u => u i0)).card := hcardF_image.symm
            _ ≤ I.card := Finset.card_le_card hIF
            _ ≤ n := hIcard
        · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
          change F.card ≤ n
          rw [hFempty]
          simp
      have hCbound_nat : C.card ≤ n * restBox.card := by
        apply card_fiber_le_of_bound C (zeroOn S0) restBox n
        · intro u hu
          have huBox : u ∈ wBox x m Q f := (Finset.mem_filter.mp hu).1
          exact zeroOn_mem_fixedZeroBox U S0 (mem_wBox_iff.mp huBox)
        · exact hfiber
      have hboxsplit : (box.card : ℝ) = (U i0 : ℝ) * (restBox.card : ℝ) := by
        dsimp [box, restBox, S0]
        rw [wBox_card_factor x m Q f {i0}]
        simp [U]
      have hCboundR : (C.card : ℝ) ≤ (n : ℝ) * (restBox.card : ℝ) := by
        exact_mod_cast hCbound_nat
      have hUiposR : (0 : ℝ) < (U i0 : ℝ) := by exact_mod_cast hUpos_all i0
      have hboxpos' : (0 : ℝ) < (U i0 : ℝ) * (restBox.card : ℝ) := by
        rw [← hboxsplit]; exact hboxposR
      have hrestposR : (0 : ℝ) < (restBox.card : ℝ) :=
        pos_of_mul_pos_right hboxpos' hUiposR.le
      have hfrac_n : (C.card : ℝ) / (box.card : ℝ) ≤ (n : ℝ) / (U i0 : ℝ) := by
        calc
          (C.card : ℝ) / (box.card : ℝ)
              ≤ ((n : ℝ) * (restBox.card : ℝ)) / (box.card : ℝ) :=
                div_le_div_of_nonneg_right hCboundR hboxposR.le
          _ = ((n : ℝ) * (restBox.card : ℝ)) /
                ((U i0 : ℝ) * (restBox.card : ℝ)) := by rw [hboxsplit]
          _ = (n : ℝ) / (U i0 : ℝ) := by
                field_simp [hUiposR.ne', hrestposR.ne']
      have hfi0posR : (0 : ℝ) < (f i0 : ℝ) := by exact_mod_cast hppos i0
      have hM_lt : (M : ℝ) < 2 * h * (f i0 : ℝ) + 1 := by
        dsimp [M]
        exact Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * h * (f i0 : ℝ))
      have hn_le : (n : ℝ) ≤ 3 * (2 * h * (f i0 : ℝ) + 1) := by
        dsimp [n]
        push_cast
        nlinarith [hM_lt, hhpos, hfi0posR]
      have hfrac_le : (n : ℝ) / (U i0 : ℝ) ≤ Real.exp (-(x / 10)) := by
        have hbi := hbigfrac i0 hi0T hi0big
        calc
          (n : ℝ) / (U i0 : ℝ)
              ≤ (3 * (2 * h * (f i0 : ℝ) + 1)) / (U i0 : ℝ) :=
                div_le_div_of_nonneg_right hn_le hUiposR.le
          _ ≤ Real.exp (-(x / 10)) := hbi
      exact hfrac_n.trans hfrac_le
    · have hall : ∀ i ∈ T, (f i : ℝ) < A := by
        intro i hi
        exact lt_of_not_ge (fun hge => hbigp ⟨i, hi, hge⟩)
      have hposT : ∀ i ∈ T, 0 < f i := fun i hi => hppos i
      obtain ⟨S, hST, hSA, hSA2⟩ := exists_subset_prod_between T f hA1 hposT hall hDRge
      have hSne : S.Nonempty := by
        by_contra h
        have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        rw [hS0] at hSA
        simp at hSA
        linarith
      let restBoxS := fixedZeroBox U S
      have hfiberS : ∀ b ∈ restBoxS,
          (C.filter fun u => zeroOn S u = b).card ≤ 1 := by
        intro b hb
        rw [Finset.card_le_one]
        intro u hu v hv
        have huC : u ∈ C := (Finset.mem_filter.mp hu).1
        have hvC : v ∈ C := (Finset.mem_filter.mp hv).1
        have hurest : zeroOn S u = b := (Finset.mem_filter.mp hu).2
        have hvrest : zeroOn S v = b := (Finset.mem_filter.mp hv).2
        by_contra huv
        have huBox : u ∈ wBox x m Q f := (Finset.mem_filter.mp huC).1
        have hvBox : v ∈ wBox x m Q f := (Finset.mem_filter.mp hvC).1
        have huColl : |apDiffSum f d u| ≤ h := (Finset.mem_filter.mp huC).2
        have hvColl : |apDiffSum f d v| ≤ h := (Finset.mem_filter.mp hvC).2
        have hsame_out : ∀ j, j ∉ S → u j = v j := by
          intro j hj
          have h1 : zeroOn S u j = b j := by
            have := congrFun hurest j; simpa using this
          have h2 : zeroOn S v j = b j := by
            have := congrFun hvrest j; simpa using this
          have heq : zeroOn S u j = zeroOn S v j := h1.trans h2.symm
          simpa [zeroOn, hj] using heq
        let S'' : Finset (Fin m) := Finset.univ.filter fun j => j ∈ S ∧ u j ≠ v j
        have hS''sub : S'' ⊆ S := by
          intro j hj
          exact (Finset.mem_filter.mp hj).2.1
        have hS''ne : S''.Nonempty := by
          have hex : ∃ j, u j ≠ v j := by
            by_contra h
            push Not at h
            exact huv (funext h)
          obtain ⟨j, hj⟩ := hex
          have hjS : j ∈ S := by
            by_contra hjnot
            exact hj (hsame_out j hjnot)
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨hjS, hj⟩⟩⟩
        let c : Fin m → ℤ := fun j => d j * ((u j : ℤ) - (v j : ℤ))
        have hc0 : ∀ j ∈ S'', c j ≠ 0 := by
          intro j hj
          have hjm := Finset.mem_filter.mp hj
          have hjS : j ∈ S := hjm.2.1
          have hneuv : u j ≠ v j := hjm.2.2
          have hdj : d j ≠ 0 := (hT j).mp (hST hjS)
          have hdiff0 : ((u j : ℤ) - (v j : ℤ)) ≠ 0 := by
            intro h0
            apply hneuv
            exact_mod_cast (sub_eq_zero.mp h0)
          exact mul_ne_zero hdj hdiff0
        have hclt : ∀ j ∈ S'', |(c j : ℝ)| < (f j : ℝ) := by
          intro j hj
          have hjS : j ∈ S := (Finset.mem_filter.mp hj).2.1
          have hjT : j ∈ T := hST hjS
          have hu_lt := (mem_wBox_iff.mp huBox) j
          have hv_lt := (mem_wBox_iff.mp hvBox) j
          have huv_int_lt : |((u j : ℤ) - (v j : ℤ))| < (U j : ℤ) := by
            have hu_ltZ : (u j : ℤ) < (U j : ℤ) := by exact_mod_cast hu_lt
            have hv_ltZ : (v j : ℤ) < (U j : ℤ) := by exact_mod_cast hv_lt
            have hu_nnZ : (0 : ℤ) ≤ (u j : ℤ) := by positivity
            have hv_nnZ : (0 : ℤ) ≤ (v j : ℤ) := by positivity
            rw [abs_lt]
            constructor <;> omega
          have huv_abs_R : |(u j : ℝ) - (v j : ℝ)| < (U j : ℝ) := by
            have hR : ((|((u j : ℤ) - (v j : ℤ))| : ℤ) : ℝ) < (U j : ℝ) := by
              exact_mod_cast huv_int_lt
            have heq : ((|((u j : ℤ) - (v j : ℤ))| : ℤ) : ℝ) =
                |(u j : ℝ) - (v j : ℝ)| := by
              rw [Int.cast_abs]
              push_cast
              rfl
            rwa [heq] at hR
          have hdR : |(d j : ℝ)| ≤ ((Q - 1 : ℕ) : ℝ) := by
            have h := hd_abs j
            have hcast : ((|d j| : ℤ) : ℝ) = |(d j : ℝ)| := by
              simpa [Int.cast_abs]
            rw [← hcast]
            exact_mod_cast h
          have hcabs : |(c j : ℝ)| = |(d j : ℝ)| * |(u j : ℝ) - (v j : ℝ)| := by
            dsimp [c]
            push_cast
            rw [abs_mul]
          rw [hcabs]
          calc
            |(d j : ℝ)| * |(u j : ℝ) - (v j : ℝ)|
                ≤ ((Q - 1 : ℕ) : ℝ) * (U j : ℝ) :=
                  mul_le_mul hdR huv_abs_R.le (abs_nonneg _) (by positivity)
            _ < (f j : ℝ) := hU_geom j hjT
        have hlc := linear_comb_primes_ne_zero (T := S'') (p := f) (c := c)
          hS''ne (fun j hj => hprime j) (fun a ha b hb hab => hf_inj hab) hc0 hclt
        have hsum_diff : (∑ j ∈ S'', (c j : ℝ) / (f j : ℝ)) =
            apDiffSum f d u - apDiffSum f d v := by
          have hterm (j : Fin m) :
              (((d j * ((u j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (f j : ℝ)) -
                (((d j * ((v j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (f j : ℝ)) =
                (c j : ℝ) / (f j : ℝ) := by
            dsimp [c]
            push_cast
            ring
          unfold apDiffSum
          rw [← Finset.sum_sub_distrib]
          symm
          calc
            (∑ j : Fin m,
                (((d j * ((u j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (f j : ℝ) -
                  ((d j * ((v j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (f j : ℝ)))
                = ∑ j ∈ S'', (((d j * ((u j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (f j : ℝ) -
                  ((d j * ((v j + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (f j : ℝ)) := by
                  symm
                  apply Finset.sum_subset (Finset.subset_univ S'')
                  intro j hjU hjnot
                  by_cases hdj : d j = 0
                  · simp [hdj]
                  · have hjT : j ∈ T := (hT j).mpr hdj
                    have hsamej : u j = v j := by
                      by_cases hjS : j ∈ S
                      · by_contra hneuv
                        exact hjnot (Finset.mem_filter.mpr
                          ⟨Finset.mem_univ j, ⟨hjS, hneuv⟩⟩)
                      · exact hsame_out j hjS
                    simp [hsamej]
            _ = ∑ j ∈ S'', (c j : ℝ) / (f j : ℝ) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  exact hterm j
        have hdiff_abs_le : |apDiffSum f d u - apDiffSum f d v| ≤ 2 * h := by
          calc
            |apDiffSum f d u - apDiffSum f d v|
                ≤ |apDiffSum f d u| + |apDiffSum f d v| := abs_sub _ _
            _ ≤ h + h := add_le_add huColl hvColl
            _ = 2 * h := by ring
        have hprodSS_le : (∏ j ∈ S'', (f j : ℝ)) ≤ (∏ j ∈ S, (f j : ℝ)) := by
          have hnat : (∏ j ∈ S'', f j) ≤ (∏ j ∈ S, f j) := by
            apply Finset.prod_le_prod_of_subset_of_one_le hS''sub
            intro j hjS hjn
            exact le_of_lt (hprime j).one_lt
          exact_mod_cast hnat
        have hDSSpos : 0 < (∏ j ∈ S'', (f j : ℝ)) := by
          apply Finset.prod_pos
          intro j hj
          exact_mod_cast hppos j
        have hDSpos : 0 < (∏ j ∈ S, (f j : ℝ)) := by
          apply Finset.prod_pos
          intro j hj
          exact_mod_cast hppos j
        have hlowS : (1 : ℝ) / (∏ j ∈ S, (f j : ℝ)) ≤
            |apDiffSum f d u - apDiffSum f d v| := by
          have h1 : (1 : ℝ) / (∏ j ∈ S, (f j : ℝ)) ≤
              1 / (∏ j ∈ S'', (f j : ℝ)) :=
            one_div_le_one_div_of_le hDSSpos hprodSS_le
          have h2 : (1 : ℝ) / (∏ j ∈ S'', (f j : ℝ)) ≤
              |apDiffSum f d u - apDiffSum f d v| := by
            rw [← hsum_diff]
            exact hlc.2
          exact h1.trans h2
        have h1le : (1 : ℝ) ≤ 2 * h * (∏ j ∈ S, (f j : ℝ)) := by
          have hlow2 : (1 : ℝ) / (∏ j ∈ S, (f j : ℝ)) ≤ 2 * h :=
            hlowS.trans hdiff_abs_le
          have := mul_le_mul_of_nonneg_right hlow2 hDSpos.le
          have hcancel : (1 / (∏ j ∈ S, (f j : ℝ))) *
              (∏ j ∈ S, (f j : ℝ)) = 1 := by field_simp [hDSpos.ne']
          rw [hcancel] at this
          linarith
        have hlt1 : 2 * h * (∏ j ∈ S, (f j : ℝ)) < 1 := by
          have h2 : 2 * h * (∏ j ∈ S, (f j : ℝ)) <
              2 * h * (Real.exp (x / 3)) ^ 2 :=
            mul_lt_mul_of_pos_left hSA2 (by positivity)
          linarith [hspace]
        linarith
      have hCbound_nat : C.card ≤ 1 * restBoxS.card := by
        apply card_fiber_le_of_bound C (zeroOn S) restBoxS 1
        · intro u hu
          have huBox : u ∈ wBox x m Q f := (Finset.mem_filter.mp hu).1
          exact zeroOn_mem_fixedZeroBox U S (mem_wBox_iff.mp huBox)
        · exact hfiberS
      have hboxsplitS : (box.card : ℝ) =
          (∏ j ∈ S, (U j : ℝ)) * (restBoxS.card : ℝ) := by
        dsimp [box, restBoxS]
        rw [wBox_card_factor x m Q f S]
        push_cast
        rfl
      have hPpos : (0 : ℝ) < ∏ j ∈ S, (U j : ℝ) := by
        apply Finset.prod_pos
        intro j hj
        exact_mod_cast hUpos_all j
      have hboxposS : (0 : ℝ) <
          (∏ j ∈ S, (U j : ℝ)) * (restBoxS.card : ℝ) := by
        rw [← hboxsplitS]; exact hboxposR
      have hrestposS : (0 : ℝ) < (restBoxS.card : ℝ) :=
        pos_of_mul_pos_right hboxposS hPpos.le
      have hCboundR : (C.card : ℝ) ≤ 1 * (restBoxS.card : ℝ) := by
        exact_mod_cast hCbound_nat
      have hfrac_le : (C.card : ℝ) / (box.card : ℝ) ≤
          (1 : ℝ) / (∏ j ∈ S, (U j : ℝ)) := by
        calc
          (C.card : ℝ) / (box.card : ℝ)
              ≤ (1 * (restBoxS.card : ℝ)) / (box.card : ℝ) :=
                div_le_div_of_nonneg_right hCboundR hboxposR.le
          _ = (1 * (restBoxS.card : ℝ)) /
                ((∏ j ∈ S, (U j : ℝ)) * (restBoxS.card : ℝ)) := by rw [hboxsplitS]
          _ = 1 / (∏ j ∈ S, (U j : ℝ)) := by
                field_simp [hPpos.ne', hrestposS.ne']
      have hprefixS : Real.exp (x / 10) ≤ ∏ j ∈ S, (U j : ℝ) := by
        have h := hprefixU S hST hSA
        simpa [U] using h
      have hrecip : (1 : ℝ) / (∏ j ∈ S, (U j : ℝ)) ≤
          Real.exp (-(x / 10)) := by
        have h1 := one_div_le_one_div_of_le (Real.exp_pos (x / 10)) hprefixS
        have h2 : (1 : ℝ) / Real.exp (x / 10) = Real.exp (-(x / 10)) := by
          rw [one_div, ← Real.exp_neg]
        rwa [h2] at h1
      exact hfrac_le.trans hrecip

end

end P312III
