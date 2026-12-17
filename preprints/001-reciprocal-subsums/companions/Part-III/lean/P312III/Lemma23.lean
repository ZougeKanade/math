import P312.Packing
import P312.Residues
import P312III.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Field

set_option linter.unusedVariables false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- Centered residue of an integer modulo `p`, using the Part I representative. -/
def cres (p : ℕ) (q : ℤ) : ℤ := P312.centered p q

lemma cres_dvd (p : ℕ) (q : ℤ) : (p : ℤ) ∣ q - cres p q := P312.centered_dvd p q

/-- The eligible integers of Lemma 2.3: `0 ≤ q ≤ U` and at least `ρ|E₀|`
primes of `E₀` satisfy `|r_p(q)| ≤ H+1`. -/
def Eligible (E₀ : Finset ℕ) (H U ρ : ℝ) (q : ℤ) : Prop :=
  0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ U ∧
    ρ * (E₀.card : ℝ) ≤
      ((E₀.filter fun p => |(cres p q : ℝ)| ≤ H + 1).card : ℝ)

/-- Finite set version of `Eligible`, contained in `[0, ceil U]`. -/
def eligibleFin (E₀ : Finset ℕ) (H U ρ : ℝ) : Finset ℤ := by
  classical
  exact (Finset.Icc (0 : ℤ) (⌈U⌉₊ : ℤ)).filter fun q => Eligible E₀ H U ρ q

lemma mem_eligibleFin {E₀ : Finset ℕ} {H U ρ : ℝ} {q : ℤ} :
    q ∈ eligibleFin E₀ H U ρ ↔ Eligible E₀ H U ρ q := by
  classical
  unfold eligibleFin
  rw [mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, h⟩
    · exact_mod_cast h.1
    · exact_mod_cast h.2.1.trans (Nat.le_ceil U)

/-- A sample of `k` positions from `E₀`, with repetition. -/
def samples (E₀ : Finset ℕ) (k : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ : Fin k => E₀

lemma card_samples (E₀ : Finset ℕ) (k : ℕ) :
    (samples E₀ k).card = E₀.card ^ k := by
  simp [samples]

/-- The sampled coordinate vector at the integer `q` satisfies all bounds. -/
def Surv (H : ℝ) (E₀ : Finset ℕ) (k : ℕ) (q : ℤ) : Finset (Fin k → ℕ) :=
  (samples E₀ k).filter fun f => ∀ i, |(cres (f i) q : ℝ)| ≤ H + 1

/-- The sampled coordinates are all close to the coordinates at `q'`. -/
def Near (s : ℝ) (E₀ : Finset ℕ) (k : ℕ) (q q' : ℤ) : Finset (Fin k → ℕ) :=
  (samples E₀ k).filter fun f =>
    ∀ i, |(cres (f i) q : ℝ) - (cres (f i) q' : ℝ)| ≤ s

/-- Samples in `Surv q` which are not near `q'` for any `q' ∈ U \ {q}`. -/
def Keep (H s : ℝ) (E₀ : Finset ℕ) (k : ℕ) (U : Finset ℤ) (q : ℤ) :
    Finset (Fin k → ℕ) :=
  (Surv H E₀ k q).filter fun f =>
    ∀ q' ∈ U, q' ≠ q → f ∉ Near s E₀ k q q'

/-- The `q ∈ U` kept by one fixed sample `f`. -/
def keptBy (H s : ℝ) (E₀ : Finset ℕ) (k : ℕ) (U : Finset ℤ) (f : Fin k → ℕ) : Finset ℤ :=
  U.filter fun q =>
    (∀ i, |(cres (f i) q : ℝ)| ≤ H + 1) ∧
      ∀ q' ∈ U, q' ≠ q → ¬ (∀ i, |(cres (f i) q : ℝ) - (cres (f i) q' : ℝ)| ≤ s)

/-- Any two distinct integers in the same class modulo `⌊s⌋₊ + 1` are more than
`s` apart. -/
lemma separated_of_same_class {s : ℝ} (hs : 1 ≤ s) {q q' : ℤ} (hne : q ≠ q')
    (hmod : q % ((⌊s⌋₊ : ℤ) + 1) = q' % ((⌊s⌋₊ : ℤ) + 1)) :
    s < |(q : ℝ) - (q' : ℝ)| := by
  exact P312.separated_difference (s := s) hne hmod

/-- The number of primes of `E₀` whose centered residues at `q` and `q'` are within
`s` is at most `(2s+1)h`. -/
lemma near_prime_card_le (E₀ : Finset ℕ) {s U : ℝ} {h : ℕ}
    (hs : 1 ≤ s) (_hU : 0 ≤ U) (hdiv : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ U + s →
      (E₀.filter fun (p : ℕ) => (p : ℤ) ∣ n).card ≤ h)
    {q q' : ℤ} (hq0 : 0 ≤ (q : ℝ)) (hqU : (q : ℝ) ≤ U)
    (hq'0 : 0 ≤ (q' : ℝ)) (hq'U : (q' : ℝ) ≤ U)
    (hne : q ≠ q')
    (hmod : q % ((⌊s⌋₊ : ℤ) + 1) = q' % ((⌊s⌋₊ : ℤ) + 1)) :
    ((E₀.filter fun p => |(cres p q : ℝ) - (cres p q' : ℝ)| ≤ s).card : ℝ) ≤
      (2 * s + 1) * (h : ℝ) := by
  let D : Finset ℤ := Finset.Icc (-(⌊s⌋₊ : ℤ)) (⌊s⌋₊ : ℤ)
  let F : ℤ → Finset ℕ := fun a => E₀.filter fun (p : ℕ) => (p : ℤ) ∣ q - q' - a
  have hsep := separated_of_same_class hs hne hmod
  have hsub : (E₀.filter fun p => |(cres p q : ℝ) - (cres p q' : ℝ)| ≤ s) ⊆
      D.biUnion F := by
    intro p hp
    obtain ⟨hpE, hclose⟩ := mem_filter.mp hp
    let a : ℤ := cres p q - cres p q'
    have haReal : |(a : ℝ)| ≤ s := by simpa [a] using hclose
    have haFloor : |a| ≤ (⌊s⌋₊ : ℤ) := by
      have : a.natAbs ≤ ⌊s⌋₊ := by
        apply Nat.le_floor
        simpa [Nat.cast_natAbs, Int.cast_abs] using haReal
      rw [← Int.natCast_natAbs]
      exact_mod_cast this
    have haMem : a ∈ D := by
      rw [mem_Icc]
      exact abs_le.mp haFloor
    have hdvd : (p : ℤ) ∣ q - q' - a := by
      have h1 := cres_dvd p q
      have h2 := cres_dvd p q'
      have : (p : ℤ) ∣ (q - cres p q) - (q' - cres p q') := dvd_sub h1 h2
      convert this using 1
      simp [a]
      ring
    refine mem_biUnion.mpr ⟨a, haMem, mem_filter.mpr ⟨hpE, hdvd⟩⟩
  have hF (a : ℤ) (ha : a ∈ D) : (F a).card ≤ h := by
    have ha' : |(a : ℝ)| ≤ s := by
      have h1 : |a| ≤ (⌊s⌋₊ : ℤ) := abs_le.mpr (mem_Icc.mp ha)
      have h2 : (|a| : ℝ) ≤ (⌊s⌋₊ : ℝ) := by exact_mod_cast h1
      have h3 : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le (by linarith)
      simpa [Int.cast_abs] using h2.trans h3
    have hnz : q - q' - a ≠ 0 := by
      intro hzero
      have hqa : (q : ℝ) - (q' : ℝ) = (a : ℝ) := by
        have : q - q' = a := by omega
        exact_mod_cast this
      rw [hqa] at hsep
      exact hsep.not_ge ha'
    apply hdiv (q - q' - a) hnz
    have hb : |((q - q' - a : ℤ) : ℝ)| ≤ |(q : ℝ) - (q' : ℝ)| + |(a : ℝ)| := by
      rw [Int.cast_sub, Int.cast_sub]
      calc
        |((q : ℝ) - (q' : ℝ)) - (a : ℝ)| ≤ |(q : ℝ) - (q' : ℝ)| + |(a : ℝ)| :=
          abs_sub _ _
        _ = _ := rfl
    have hqdiff : |(q : ℝ) - (q' : ℝ)| ≤ U := by
      rw [abs_le]
      constructor <;> linarith
    exact hb.trans (add_le_add hqdiff ha')
  have hcardR : (((E₀.filter fun p => |(cres p q : ℝ) - (cres p q' : ℝ)| ≤ s).card : ℕ) : ℝ) ≤
      ((D.biUnion F).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hDunR : (((D.biUnion F).card : ℕ) : ℝ) ≤ ∑ a ∈ D, ((F a).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : ((D.biUnion F).card : ℕ) ≤ ∑ a ∈ D, (F a).card)
  have hsumR : (∑ a ∈ D, ((F a).card : ℝ)) ≤ (D.card : ℝ) * h := by
    calc
      ∑ a ∈ D, ((F a).card : ℝ) ≤ ∑ _a ∈ D, (h : ℝ) := by
        apply sum_le_sum
        intro a ha
        exact_mod_cast hF a ha
      _ = (D.card : ℝ) * h := by simp
  have hsumleR : (((∑ a ∈ D, (F a).card : ℕ)) : ℝ) ≤ (D.card : ℝ) * h := by
    have hEq : (((∑ a ∈ D, (F a).card : ℕ)) : ℝ) = ∑ a ∈ D, ((F a).card : ℝ) := by
      simp
    rw [hEq]; exact hsumR
  have hDcard : (D.card : ℕ) = 2 * ⌊s⌋₊ + 1 := by
    unfold D
    rw [Int.card_Icc]
    omega
  have hDreal : (D.card : ℝ) ≤ 2 * s + 1 := by
    rw [hDcard]
    push_cast
    have := Nat.floor_le (by linarith : (0 : ℝ) ≤ s)
    linarith
  have hT' : (((E₀.filter fun p => |(cres p q : ℝ) - (cres p q' : ℝ)| ≤ s).card : ℕ) : ℝ) ≤
      (D.card : ℝ) * h := by
    have hnat : (E₀.filter fun p => |(cres p q : ℝ) - (cres p q' : ℝ)| ≤ s).card ≤
        ∑ a ∈ D, (F a).card := (card_le_card hsub).trans card_biUnion_le
    have hnat2 : (∑ a ∈ D, (F a).card) ≤ D.card * h := by
      calc
        ∑ a ∈ D, (F a).card ≤ ∑ _a ∈ D, h := sum_le_sum hF
        _ = D.card * h := by simp
    have hnat3 : (E₀.filter fun p => |(cres p q : ℝ) - (cres p q' : ℝ)| ≤ s).card ≤
        D.card * h := hnat.trans hnat2
    exact_mod_cast hnat3
  exact hT'.trans (mul_le_mul_of_nonneg_right hDreal (Nat.cast_nonneg h))

/-- A finite packing bound for the kept integers of one sample. -/
lemma keptBy_card_le {d : ℕ} {H s U ρ : ℝ} {E₀ : Finset ℕ} {k : ℕ}
    (hH : 0 ≤ H) (hs : 0 < s)
    (hdim : ∀ f ∈ samples E₀ k,
      Module.finrank ℝ (Submodule.span ℝ
        {v : Fin k → ℝ | ∃ q : ℤ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ U ∧
          (∀ i, |(cres (f i) q : ℝ)| ≤ H + 1) ∧
          v = fun i => (cres (f i) q : ℝ)}) ≤ d)
    (Uset : Finset ℤ) (hUset : ∀ q ∈ Uset, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ U)
    (f : Fin k → ℕ) (hf : f ∈ samples E₀ k) :
    ((keptBy H s E₀ k Uset f).card : ℝ) ≤ (1 + 2 * (H + 1) / s) ^ d := by
  classical
  let S := keptBy H s E₀ k Uset f
  let v : ℤ → Fin k → ℝ := fun q i => (cres (f i) q : ℝ)
  have hv : ∀ q ∈ S, ∀ i, |v q i| ≤ H + 1 := by
    intro q hq i
    exact (mem_filter.mp hq).2.1 i
  have hsep : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → ∃ i, s < |v q i - v q' i| := by
    intro q hq q' hq' hne
    have hqmem := mem_filter.mp hq
    have hq'mem := mem_filter.mp hq'
    have hnot : ¬ (∀ i, |v q i - v q' i| ≤ s) := by
      intro hclose
      exact hqmem.2.2 q' hq'mem.1 (Ne.symm hne) (by simpa [v] using hclose)
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine ⟨i, ?_⟩
    simpa [v, abs_sub_comm] using hi
  have hspanle : Module.finrank ℝ
      (Submodule.span ℝ (v '' (S : Set ℤ))) ≤ d := by
    apply (Submodule.finrank_mono ?_).trans (hdim f hf)
    apply Submodule.span_mono
    rintro w ⟨q, hq, rfl⟩
    obtain ⟨hqU0, hqUU⟩ := hUset q (mem_filter.mp hq).1
    refine ⟨q, hqU0, hqUU, (mem_filter.mp hq).2.1, ?_⟩
    rfl
  have hpack := P312.sampled_packing (S := S) (v := v) (H := H + 1) (s := s)
    (by linarith) hs
    (fun q hq j => by simpa [Real.norm_eq_abs] using hv q hq j)
    (by
      intro q hq q' hq' hne
      obtain ⟨i, hi⟩ := hsep q hq q' hq' hne
      exact ⟨i, hi⟩)
    (by simpa [v] using hspanle)
  simpa [S, v] using hpack

/-- Pure real-arithmetic contradiction in the averaging step of Lemma 2.3. -/
lemma averaging_algebra {T ρ ν F : ℝ} {k J : ℕ}
    (hT : 0 < T) (hρ : 0 < ρ) (hν : 0 ≤ ν) (hF1 : 1 ≤ F) (hJ1 : 1 ≤ J)
    (hJlo : 4 * (1 / ρ) ^ k * F ≤ (J : ℝ))
    (hJhi : (J : ℝ) ≤ 5 * (1 / ρ) ^ k * F)
    (hineq : 5 * F * (ν / ρ ^ 2) ^ k ≤ 1 / 2)
    (hkey : (J : ℝ) * ((ρ * T) ^ k - ((J - 1 : ℕ) : ℝ) * (ν * T) ^ k) ≤ T ^ k * F) :
    False := by
  have hTk : 0 < T ^ k := pow_pos hT k
  have hρk : 0 < ρ ^ k := pow_pos hρ k
  have hνk : 0 ≤ ν ^ k := pow_nonneg hν k
  have hpowρ : (ρ * T) ^ k = ρ ^ k * T ^ k := mul_pow ρ T k
  have hpowν : (ν * T) ^ k = ν ^ k * T ^ k := mul_pow ν T k
  rw [hpowρ, hpowν] at hkey
  have hJm : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub hJ1]
    simp
  rw [hJm] at hkey
  have hkey' : (J : ℝ) * (ρ ^ k - ((J : ℝ) - 1) * ν ^ k) ≤ F := by
    have hfac : (J : ℝ) * (ρ ^ k * T ^ k - ((J : ℝ) - 1) * (ν ^ k * T ^ k)) =
        T ^ k * ((J : ℝ) * (ρ ^ k - ((J : ℝ) - 1) * ν ^ k)) := by ring
    rw [hfac] at hkey
    exact le_of_mul_le_mul_left hkey hTk
  have hpow_id : (1 / ρ) ^ k * ν ^ k = ρ ^ k * (ν / ρ ^ 2) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp [hρ.ne']
  have hJν : (J : ℝ) * ν ^ k ≤ ρ ^ k / 2 := by
    have h1 : (J : ℝ) * ν ^ k ≤ 5 * (1 / ρ) ^ k * F * ν ^ k := by
      exact mul_le_mul_of_nonneg_right hJhi hνk
    have h2 : 5 * (1 / ρ) ^ k * F * ν ^ k = 5 * F * ((1 / ρ) ^ k * ν ^ k) := by ring
    have h3 : 5 * F * ((1 / ρ) ^ k * ν ^ k) =
        (5 * F * (ν / ρ ^ 2) ^ k) * ρ ^ k := by
      rw [hpow_id]; ring
    have h4 : (5 * F * (ν / ρ ^ 2) ^ k) * ρ ^ k ≤ (1 / 2) * ρ ^ k := by
      exact mul_le_mul_of_nonneg_right hineq hρk.le
    linarith
  have hJnonneg : (0 : ℝ) ≤ J := by exact_mod_cast (Nat.zero_le J)
  have hquad : (J : ℝ) * ((J : ℝ) - 1) * ν ^ k ≤ (J : ℝ) * (ρ ^ k / 2) := by
    have hJm_le : (J : ℝ) - 1 ≤ (J : ℝ) := by linarith
    have h1 : ((J : ℝ) - 1) * ν ^ k ≤ (J : ℝ) * ν ^ k :=
      mul_le_mul_of_nonneg_right hJm_le hνk
    have h2 : (J : ℝ) * (((J : ℝ) - 1) * ν ^ k) ≤ (J : ℝ) * ((J : ℝ) * ν ^ k) :=
      mul_le_mul_of_nonneg_left h1 hJnonneg
    have h3 : (J : ℝ) * ((J : ℝ) * ν ^ k) ≤ (J : ℝ) * (ρ ^ k / 2) :=
      mul_le_mul_of_nonneg_left hJν hJnonneg
    nlinarith
  have hJρ : 4 * F ≤ (J : ℝ) * ρ ^ k := by
    have h1 := mul_le_mul_of_nonneg_right hJlo hρk.le
    have h2 : (4 * (1 / ρ) ^ k * F) * ρ ^ k = 4 * F := by
      have hinv : (1 / ρ) ^ k * ρ ^ k = 1 := by
        rw [← mul_pow]
        have hbase : (1 / ρ) * ρ = 1 := by field_simp [hρ.ne']
        rw [hbase, one_pow]
      calc
        (4 * (1 / ρ) ^ k * F) * ρ ^ k = 4 * F * ((1 / ρ) ^ k * ρ ^ k) := by ring
        _ = 4 * F := by rw [hinv]; ring
    linarith
  have hlow : (J : ℝ) * (ρ ^ k - ((J : ℝ) - 1) * ν ^ k) =
      (J : ℝ) * ρ ^ k - (J : ℝ) * ((J : ℝ) - 1) * ν ^ k := by ring
  nlinarith [hF1]

/-- One residue class of eligible integers modulo `⌊s⌋₊ + 1` has fewer than `J`
elements. -/
lemma class_card_lt {E₀ : Finset ℕ} {H U ρ s : ℝ} {k d h : ℕ} {C : Finset ℤ}
    (hT : 0 < E₀.card) (hH : 0 ≤ H) (hU0 : 0 ≤ U) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs : 1 ≤ s) (hk : 0 < k)
    (hdim : ∀ f ∈ samples E₀ k,
      Module.finrank ℝ (Submodule.span ℝ
        {v : Fin k → ℝ | ∃ q : ℤ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ U ∧
          (∀ i, |(cres (f i) q : ℝ)| ≤ H + 1) ∧
          v = fun i => (cres (f i) q : ℝ)}) ≤ d)
    (hdiv : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ U + s →
      (E₀.filter fun (p : ℕ) => (p : ℤ) ∣ n).card ≤ h)
    (hCsub : C ⊆ eligibleFin E₀ H U ρ)
    (hCmod : ∀ q ∈ C, ∀ q' ∈ C,
      q % ((⌊s⌋₊ : ℤ) + 1) = q' % ((⌊s⌋₊ : ℤ) + 1))
    (hineq : 5 * (1 + 2 * (H + 1) / s) ^ d *
      (((2 * s + 1) * (h : ℝ) / (E₀.card : ℝ)) / ρ ^ 2) ^ k ≤ 1 / 2) :
    (C.card : ℝ) < (⌈4 * (1 / ρ) ^ k * (1 + 2 * (H + 1) / s) ^ d⌉₊ : ℝ) := by
  classical
  let T : ℝ := (E₀.card : ℝ)
  let F : ℝ := (1 + 2 * (H + 1) / s) ^ d
  let ν : ℝ := (2 * s + 1) * (h : ℝ) / T
  let J : ℕ := ⌈4 * (1 / ρ) ^ k * F⌉₊
  have hTpos : 0 < T := by dsimp [T]; exact_mod_cast hT
  have hTne : T ≠ 0 := hTpos.ne'
  have hF1 : 1 ≤ F := by
    have hbase : (1 : ℝ) ≤ 1 + 2 * (H + 1) / s := by
      have : 0 ≤ 2 * (H + 1) / s := by
        have hs0 : 0 < s := by linarith
        positivity
      linarith
    dsimp [F]
    exact one_le_pow₀ (n := d) hbase
  have hνnonneg : 0 ≤ ν := by
    have hs0 : 0 < s := by linarith
    have hnum : 0 ≤ (2 * s + 1) * (h : ℝ) := by positivity
    exact div_nonneg hnum hTpos.le
  have hXge : 4 ≤ 4 * (1 / ρ) ^ k * F := by
    have hρle : 1 ≤ (1 / ρ) ^ k := by
      have h1 : 1 ≤ 1 / ρ := by
        rw [le_div_iff₀ hρ0]
        simpa using hρ1
      exact one_le_pow₀ (n := k) h1
    have hprod : 1 ≤ (1 / ρ) ^ k * F := by nlinarith [hρle, hF1]
    nlinarith [hprod]
  have hJlo : 4 * (1 / ρ) ^ k * F ≤ (J : ℝ) := Nat.le_ceil _
  have hJhi : (J : ℝ) ≤ 5 * (1 / ρ) ^ k * F := by
    have hlt : (J : ℝ) < 4 * (1 / ρ) ^ k * F + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [hXge]
  have hJ1 : 1 ≤ J := by
    have : (0 : ℝ) < J := by linarith [hXge, hJlo]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity))
  by_contra hnot
  have hCge : J ≤ C.card := by
    exact_mod_cast (le_of_not_gt hnot)
  obtain ⟨Uset, hUsubC, hUcard⟩ := Finset.exists_subset_card_eq hCge
  have hUsub : Uset ⊆ eligibleFin E₀ H U ρ := hUsubC.trans hCsub
  have hUmod : ∀ q ∈ Uset, ∀ q' ∈ Uset,
      q % ((⌊s⌋₊ : ℤ) + 1) = q' % ((⌊s⌋₊ : ℤ) + 1) := by
    intro q hq q' hq'
    exact hCmod q (hUsubC hq) q' (hUsubC hq')
  let Ω := samples E₀ k
  have hΩcard : (Ω.card : ℝ) = T ^ k := by
    rw [card_samples]
    simp [T, Nat.cast_pow]
  -- Lower bound for the number of kept samples at each q.
  have hKeepLower (q : ℤ) (hqU : q ∈ Uset) :
      (ρ * T) ^ k - ((J - 1 : ℕ) : ℝ) * (ν * T) ^ k ≤
        ((Keep H s E₀ k Uset q).card : ℝ) := by
    have hqElig : Eligible E₀ H U ρ q := mem_eligibleFin.mp (hUsub hqU)
    let ok : Finset ℕ := E₀.filter fun p => |(cres p q : ℝ)| ≤ H + 1
    have hSurvEq : (Surv H E₀ k q).card = ok.card ^ k := by
      simpa [Surv, samples, ok] using
        (P312.sample_count (E := E₀) (k := k) (P := fun p => |(cres p q : ℝ)| ≤ H + 1))
    have hok : ρ * T ≤ (ok.card : ℝ) := hqElig.2.2
    have hSurv : (ρ * T) ^ k ≤ ((Surv H E₀ k q).card : ℝ) := by
      rw [hSurvEq, Nat.cast_pow]
      exact pow_le_pow_left₀ (mul_nonneg hρ0.le hTpos.le) hok k
    let nearPrime : ℤ → Finset ℕ := fun q' =>
      E₀.filter fun p => |(cres p q : ℝ) - (cres p q' : ℝ)| ≤ s
    have hNearCard (q' : ℤ) :
        (Near s E₀ k q q').card = (nearPrime q').card ^ k := by
      simpa [Near, samples, nearPrime] using
        (P312.sample_count (E := E₀) (k := k)
          (P := fun p => |(cres p q : ℝ) - (cres p q' : ℝ)| ≤ s))
    have hNearBound (q' : ℤ) (hq'U : q' ∈ Uset) (hne : q' ≠ q) :
        ((Near s E₀ k q q').card : ℝ) ≤ (ν * T) ^ k := by
      have hq' : Eligible E₀ H U ρ q' := mem_eligibleFin.mp (hUsub hq'U)
      have hmod := hUmod q hqU q' hq'U
      have hprime := near_prime_card_le (E₀ := E₀) (s := s) (U := U) (h := h)
        hs hU0 hdiv hqElig.1 hqElig.2.1 hq'.1 hq'.2.1 (Ne.symm hne) hmod
      have hcard : ((Near s E₀ k q q').card : ℝ) = ((nearPrime q').card : ℝ) ^ k := by
        rw [hNearCard, Nat.cast_pow]
      have hνT : ν * T = (2 * s + 1) * (h : ℝ) := by
        simp [ν, hTne]
      rw [hcard, hνT]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hprime k
    -- Delete all near neighbours of q from the surviving samples.
    let B := (Uset.erase q).biUnion fun q' => Near s E₀ k q q'
    have hsubKeep : Surv H E₀ k q \ B ⊆ Keep H s E₀ k Uset q := by
      intro f hf
      rw [mem_sdiff] at hf
      obtain ⟨hfS, hfB⟩ := hf
      refine mem_filter.mpr ⟨hfS, ?_⟩
      intro q' hq' hne hfNear
      apply hfB
      exact mem_biUnion.mpr ⟨q', mem_erase.mpr ⟨hne, hq'⟩, hfNear⟩
    have hsplit := Finset.card_le_card_sdiff_add_card (s := Surv H E₀ k q) (t := B)
    have hsubsetCard : (Surv H E₀ k q \ B).card ≤ (Keep H s E₀ k Uset q).card :=
      card_le_card hsubKeep
    have hBcard : B.card ≤ ∑ q' ∈ Uset.erase q, (Near s E₀ k q q').card :=
      card_biUnion_le
    have hsumNear : (∑ q' ∈ Uset.erase q, ((Near s E₀ k q q').card : ℝ)) ≤
        ((J - 1 : ℕ) : ℝ) * (ν * T) ^ k := by
      have hcardErase : (Uset.erase q).card = J - 1 := by
        rw [card_erase_of_mem hqU, hUcard]
      calc
        ∑ q' ∈ Uset.erase q, ((Near s E₀ k q q').card : ℝ)
            ≤ ∑ _q' ∈ Uset.erase q, (ν * T) ^ k := by
              apply sum_le_sum
              intro q' hq'
              exact hNearBound q' (mem_of_mem_erase hq') (ne_of_mem_erase hq')
        _ = ((Uset.erase q).card : ℝ) * (ν * T) ^ k := by simp
        _ = ((J - 1 : ℕ) : ℝ) * (ν * T) ^ k := by rw [hcardErase]
    have hBreal : (B.card : ℝ) ≤ ((J - 1 : ℕ) : ℝ) * (ν * T) ^ k :=
      (by exact_mod_cast hBcard : (B.card : ℝ) ≤
        ∑ q' ∈ Uset.erase q, ((Near s E₀ k q q').card : ℝ)).trans hsumNear
    have hSplitReal : ((Surv H E₀ k q).card : ℝ) ≤
        ((Surv H E₀ k q \ B).card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast hsplit
    have hKeepR : ((Surv H E₀ k q \ B).card : ℝ) ≤
        ((Keep H s E₀ k Uset q).card : ℝ) := by exact_mod_cast hsubsetCard
    linarith
  -- Lower bound summed over the class.
  have hsumLower :
      (J : ℝ) * ((ρ * T) ^ k - ((J - 1 : ℕ) : ℝ) * (ν * T) ^ k) ≤
        ∑ q ∈ Uset, ((Keep H s E₀ k Uset q).card : ℝ) := by
    have hconst : (∑ _q ∈ Uset, ((ρ * T) ^ k - ((J - 1 : ℕ) : ℝ) * (ν * T) ^ k)) =
        (J : ℝ) * ((ρ * T) ^ k - ((J - 1 : ℕ) : ℝ) * (ν * T) ^ k) := by
      rw [sum_const, nsmul_eq_mul]
      have hc : (Uset.card : ℝ) = J := by exact_mod_cast hUcard
      rw [hc]
    rw [← hconst]
    exact sum_le_sum fun q hq => hKeepLower q hq
  -- Double count over samples.
  have hdouble :
      (∑ q ∈ Uset, ((Keep H s E₀ k Uset q).card : ℝ)) =
        ∑ f ∈ Ω, ((keptBy H s E₀ k Uset f).card : ℝ) := by
    have hindicator {α : Type} [DecidableEq α] (s t : Finset α) (h : t ⊆ s) :
        ((t.card : ℕ) : ℝ) = ∑ x ∈ s, if x ∈ t then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have hfilter : s.filter (fun x => x ∈ t) = t := by
        ext x
        simp only [mem_filter]
        exact ⟨fun hx => hx.2, fun hx => ⟨h hx, hx⟩⟩
      rw [hfilter]
      simp
    have hsubKeep (q : ℤ) : Keep H s E₀ k Uset q ⊆ Ω := by
      intro f hf
      exact (mem_filter.mp (mem_filter.mp hf).1).1
    have hsubKept (f : Fin k → ℕ) : keptBy H s E₀ k Uset f ⊆ Uset := by
      intro q hq
      exact (mem_filter.mp hq).1
    calc
      ∑ q ∈ Uset, ((Keep H s E₀ k Uset q).card : ℝ)
          = ∑ q ∈ Uset, ∑ f ∈ Ω, (if f ∈ Keep H s E₀ k Uset q then (1 : ℝ) else 0) := by
            apply sum_congr rfl
            intro q hq
            exact hindicator Ω (Keep H s E₀ k Uset q) (hsubKeep q)
      _ = ∑ f ∈ Ω, ∑ q ∈ Uset, (if f ∈ Keep H s E₀ k Uset q then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ f ∈ Ω, ((keptBy H s E₀ k Uset f).card : ℝ) := by
            apply sum_congr rfl
            intro f hf
            rw [hindicator Uset (keptBy H s E₀ k Uset f) (hsubKept f)]
            apply sum_congr rfl
            intro q hq
            have hiff : (f ∈ Keep H s E₀ k Uset q) ↔ (q ∈ keptBy H s E₀ k Uset f) := by
              constructor
              · intro hfK
                have hS := mem_filter.mp hfK
                have hSurv := mem_filter.mp hS.1
                refine mem_filter.mpr ⟨hq, ?_⟩
                refine ⟨hSurv.2, ?_⟩
                intro q' hq' hne hclose
                exact hS.2 q' hq' hne (mem_filter.mpr ⟨hf, hclose⟩)
              · intro hK
                have hK' := mem_filter.mp hK
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨hf, hK'.2.1⟩, ?_⟩
                intro q' hq' hne hnear
                exact hK'.2.2 q' hq' hne (mem_filter.mp hnear).2
            by_cases hc : f ∈ Keep H s E₀ k Uset q
            · have hc' : q ∈ keptBy H s E₀ k Uset f := hiff.mp hc
              simp [hc, hc']
            · have hc' : q ∉ keptBy H s E₀ k Uset f := fun h => hc (hiff.mpr h)
              simp [hc, hc']
  -- Upper bound each sample's kept set by the packing number.
  have hsumUpper :
      (∑ f ∈ Ω, ((keptBy H s E₀ k Uset f).card : ℝ)) ≤
        (Ω.card : ℝ) * F := by
    have hterm (f : Fin k → ℕ) (hf : f ∈ Ω) :
        ((keptBy H s E₀ k Uset f).card : ℝ) ≤ F := by
      have hpack := keptBy_card_le (d := d) (H := H) (s := s) (U := U) (ρ := ρ)
        (E₀ := E₀) (k := k) hH (by linarith) hdim
        (Uset := Uset) (fun q hq => (mem_eligibleFin.mp (hUsub hq)).1 |> fun h0 =>
          ⟨h0, (mem_eligibleFin.mp (hUsub hq)).2.1⟩) f hf
      simpa [F] using hpack
    calc
      ∑ f ∈ Ω, ((keptBy H s E₀ k Uset f).card : ℝ)
          ≤ ∑ _f ∈ Ω, F := sum_le_sum hterm
      _ = (Ω.card : ℝ) * F := by simp
  have hkey : (J : ℝ) * ((ρ * T) ^ k - ((J - 1 : ℕ) : ℝ) * (ν * T) ^ k) ≤
      T ^ k * F := by
    calc
      (J : ℝ) * ((ρ * T) ^ k - ((J - 1 : ℕ) : ℝ) * (ν * T) ^ k)
          ≤ ∑ q ∈ Uset, ((Keep H s E₀ k Uset q).card : ℝ) := hsumLower
      _ ≤ (Ω.card : ℝ) * F := by
            rw [hdouble]; exact hsumUpper
      _ = T ^ k * F := by rw [hΩcard]
  exact averaging_algebra hTpos hρ0 hνnonneg hF1 hJ1 hJlo hJhi
    (by simpa [F, ν, T] using hineq) hkey

/-- Lemma 2.3 (sampling and packing) of the manuscript: under a dimension bound
on every sampled residue family and a prime-divisor bound, the eligible integers
are at most `(1+s) J_*`. -/
theorem lemma23 (E₀ : Finset ℕ) (H U ρ : ℝ) (k d h : ℕ) (s : ℝ)
    (hT : 0 < E₀.card) (hH : 0 ≤ H) (hU0 : 0 ≤ U) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs : 1 ≤ s) (hk : 0 < k)
    (hdim : ∀ f ∈ samples E₀ k,
      Module.finrank ℝ (Submodule.span ℝ
        {v : Fin k → ℝ | ∃ q : ℤ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ U ∧
          (∀ i, |(cres (f i) q : ℝ)| ≤ H + 1) ∧
          v = fun i => (cres (f i) q : ℝ)}) ≤ d)
    (hdiv : ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ U + s →
      (E₀.filter fun (p : ℕ) => (p : ℤ) ∣ n).card ≤ h)
    (hineq : 5 * (1 + 2 * (H + 1) / s) ^ d *
      (((2 * s + 1) * (h : ℝ) / (E₀.card : ℝ)) / ρ ^ 2) ^ k ≤ 1 / 2) :
    ((eligibleFin E₀ H U ρ).card : ℝ) ≤
      (1 + s) * (⌈4 * (1 / ρ) ^ k * (1 + 2 * (H + 1) / s) ^ d⌉₊ : ℝ) := by
  classical
  let F : ℝ := (1 + 2 * (H + 1) / s) ^ d
  let J : ℕ := ⌈4 * (1 / ρ) ^ k * F⌉₊
  let M : ℕ := ⌊s⌋₊ + 1
  have hMpos : 0 < M := Nat.succ_pos _
  have hMreal : (M : ℝ) ≤ 1 + s := by
    have hs0 : 0 < s := by linarith
    have hfl : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs0.le
    dsimp [M]
    push_cast
    linarith
  let cls : ℕ → Finset ℤ := fun r => (eligibleFin E₀ H U ρ).filter fun q => q % (M : ℤ) = (r : ℤ)
  have hcover : eligibleFin E₀ H U ρ ⊆
      (Finset.range M).biUnion cls := by
    intro q hq
    have hq0 : 0 ≤ q := by
      have h : (0 : ℤ) ≤ q := by exact_mod_cast (mem_eligibleFin.mp hq).1
      exact h
    have hrem0 : 0 ≤ q % (M : ℤ) := Int.emod_nonneg q (by exact_mod_cast hMpos.ne')
    have hremlt : q % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos q (by exact_mod_cast hMpos)
    have hremNat : (q % (M : ℤ)).natAbs < M := by omega
    apply mem_biUnion.mpr
    refine ⟨(q % (M : ℤ)).natAbs, mem_range.mpr hremNat, ?_⟩
    refine mem_filter.mpr ⟨hq, ?_⟩
    exact (Int.natAbs_of_nonneg hrem0).symm
  have hclassBound (r : ℕ) : (cls r).card ≤ J - 1 := by
    by_cases hr : cls r = ∅
    · rw [hr]
      simp only [card_empty]
      omega
    · have hnon : (cls r).Nonempty := Finset.nonempty_iff_ne_empty.mpr hr
      obtain ⟨q, hq⟩ := hnon
      have hlt := class_card_lt (E₀ := E₀) (H := H) (U := U) (ρ := ρ) (s := s)
        (k := k) (d := d) (h := h) (C := cls r) hT hH hU0 hρ0 hρ1 hs hk hdim hdiv
        (filter_subset _ _)
        (by
          intro a ha b hb
          have haM : a % (M : ℤ) = (r : ℤ) := (mem_filter.mp ha).2
          have hbM : b % (M : ℤ) = (r : ℤ) := (mem_filter.mp hb).2
          change a % ((⌊s⌋₊ : ℤ) + 1) = b % ((⌊s⌋₊ : ℤ) + 1)
          change a % (M : ℤ) = b % (M : ℤ)
          rw [haM, hbM])
        hineq
      have hcardNat : (cls r).card < J := by
        have hlt' : ((cls r).card : ℝ) < (J : ℝ) := by
          simpa [J, F] using hlt
        exact_mod_cast hlt'
      omega
  have hMcount : (eligibleFin E₀ H U ρ).card ≤ M * J := by
    calc
      (eligibleFin E₀ H U ρ).card
          ≤ ((Finset.range M).biUnion cls).card := card_le_card hcover
      _ ≤ ∑ r ∈ Finset.range M, (cls r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range M, J := by
            apply sum_le_sum
            intro r hr
            have := hclassBound r
            omega
      _ = M * J := by simp
  have hreal : ((eligibleFin E₀ H U ρ).card : ℝ) ≤ (M : ℝ) * (J : ℝ) := by
    exact_mod_cast hMcount
  calc
    ((eligibleFin E₀ H U ρ).card : ℝ) ≤ (M : ℝ) * (J : ℝ) := hreal
    _ ≤ (1 + s) * (J : ℝ) := by
      exact mul_le_mul_of_nonneg_right hMreal (by positivity)
    _ = (1 + s) * (⌈4 * (1 / ρ) ^ k * (1 + 2 * (H + 1) / s) ^ d⌉₊ : ℝ) := by
      simp [J, F]

end

end P312III
