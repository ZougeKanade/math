import P312III.Thm1FreqSum

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

@[expose] public section

namespace P312III

open Filter Finset

noncomputable section

/-- One-prime perturbation box `[0, pertCap]²`. -/
def pairSet (m p : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (pertCap m p + 1) ×ˢ Finset.range (pertCap m p + 1)

/-- Product perturbation space over a finite set of primes. -/
def pertOmega (m : ℕ) (S : Finset ℕ) : Finset (S → ℕ × ℕ) :=
  Fintype.piFinset fun p : S => pairSet m (p : ℕ)

lemma sum_pair_cphase {m p : ℕ} (hp : 0 < p) (d : ℤ) :
    (∑ q ∈ pairSet m p,
      cphase ((d : ℝ) * (((q.1 : ℝ) - (q.2 : ℝ)) / (p : ℝ)))) =
      (((pertCap m p + 1 : ℕ) ^ 2 : ℕ) : ℂ) *
        ((‖factorSum p (pertCap m p + 1) d‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let M : ℕ := pertCap m p + 1
  have hMpos : 0 < M := by dsimp [M]; omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  let z : ℂ := ∑ u ∈ Finset.range M,
    cphase (((d : ℝ) * (u : ℝ)) / (p : ℝ))
  have hfactor : factorSum p M d = (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ) * z := by
    dsimp [factorSum, z, M]
  have hz_norm : (‖factorSum p M d‖ ^ 2 : ℝ) = (1 / (M : ℝ) ^ 2) * ‖z‖ ^ 2 := by
    rw [hfactor, norm_mul, norm_one_div_nat_complex, mul_pow]
    field_simp [hMR.ne']
  -- pair sum equals `z * conj z`
  have hpair : (∑ q ∈ pairSet m p,
      cphase ((d : ℝ) * (((q.1 : ℝ) - (q.2 : ℝ)) / (p : ℝ)))) = z * starRingEnd ℂ z := by
    dsimp [pairSet]
    rw [Finset.sum_product]
    have hinner : ∀ u ∈ Finset.range M,
        (∑ u' ∈ Finset.range M,
          cphase ((d : ℝ) * (((u : ℝ) - (u' : ℝ)) / (p : ℝ)))) =
          cphase (((d : ℝ) * (u : ℝ)) / (p : ℝ)) * starRingEnd ℂ z := by
      intro u hu
      have hstep : ∀ u' ∈ Finset.range M,
          cphase ((d : ℝ) * (((u : ℝ) - (u' : ℝ)) / (p : ℝ))) =
            cphase (((d : ℝ) * (u : ℝ)) / (p : ℝ)) *
              cphase (-(((d : ℝ) * (u' : ℝ)) / (p : ℝ))) := by
        intro u' hu'
        rw [← cphase_add]
        congr 1
        ring
      calc
        (∑ u' ∈ Finset.range M,
            cphase ((d : ℝ) * (((u : ℝ) - (u' : ℝ)) / (p : ℝ))))
            = ∑ u' ∈ Finset.range M,
                cphase (((d : ℝ) * (u : ℝ)) / (p : ℝ)) *
                  cphase (-(((d : ℝ) * (u' : ℝ)) / (p : ℝ))) :=
              Finset.sum_congr rfl hstep
        _ = cphase (((d : ℝ) * (u : ℝ)) / (p : ℝ)) *
              ∑ u' ∈ Finset.range M,
                cphase (-(((d : ℝ) * (u' : ℝ)) / (p : ℝ))) := by
              rw [Finset.mul_sum]
        _ = cphase (((d : ℝ) * (u : ℝ)) / (p : ℝ)) * starRingEnd ℂ z := by
              congr 1
              dsimp [z]
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro u' hu'
              rw [conj_cphase]
    calc
      (∑ u ∈ Finset.range M, ∑ u' ∈ Finset.range M,
          cphase ((d : ℝ) * (((u : ℝ) - (u' : ℝ)) / (p : ℝ))))
          = ∑ u ∈ Finset.range M, cphase (((d : ℝ) * (u : ℝ)) / (p : ℝ)) *
              starRingEnd ℂ z := Finset.sum_congr rfl hinner
      _ = (∑ u ∈ Finset.range M, cphase (((d : ℝ) * (u : ℝ)) / (p : ℝ))) *
            starRingEnd ℂ z := by rw [Finset.sum_mul]
      _ = z * starRingEnd ℂ z := rfl
  rw [hpair]
  have hmulconj : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    have h := Complex.mul_conj' z
    -- `Complex.mul_conj' z : z * conj z = ↑(‖z‖^2)` likely
    simpa using h
  rw [hmulconj]
  have hM2 : (((M ^ 2 : ℕ) : ℂ)) = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hM2, hz_norm, ← Complex.ofReal_mul]
  congr 1
  field_simp [hMR.ne']

lemma pairSet_nonempty (m p : ℕ) : (pairSet m p).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), Finset.mem_range.mpr (Nat.succ_pos _)⟩

lemma pertOmega_nonempty (m : ℕ) (S : Finset ℕ) : (pertOmega m S).Nonempty := by
  refine ⟨fun _ => (0, 0), ?_⟩
  rw [pertOmega, Fintype.mem_piFinset]
  intro p
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), Finset.mem_range.mpr (Nat.succ_pos _)⟩

lemma card_pairSet (m p : ℕ) : (pairSet m p).card = (pertCap m p + 1) ^ 2 := by
  rw [pairSet, Finset.card_product, Finset.card_range]
  ring

lemma card_pertOmega (m : ℕ) (S : Finset ℕ) :
    (pertOmega m S).card = ∏ p : S, (pertCap m (p : ℕ) + 1) ^ 2 := by
  rw [pertOmega, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro p hp
  exact card_pairSet m (p : ℕ)

/-- Deterministic centre sum `∑ c_p/p`. -/
def pertMu (S : Finset ℕ) (c : ℕ → ℕ) : ℝ :=
  ∑ p : S, (c (p : ℕ) : ℝ) / ((p : ℕ) : ℝ)

/-- Randomized coefficient sum. -/
def pertX (m : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (ω : S → ℕ × ℕ) : ℝ :=
  ∑ p : S, ((c (p : ℕ) : ℝ) + ((ω p).1 : ℝ) - ((ω p).2 : ℝ)) /
    ((p : ℕ) : ℝ)

lemma pertX_sub_t0_eq (m : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (t0 : ℝ)
    (ω : S → ℕ × ℕ) :
    pertX m S c ω - t0 = (pertMu S c - t0) +
      ∑ p : S, (((ω p).1 : ℝ) - ((ω p).2 : ℝ)) / ((p : ℕ) : ℝ) := by
  have hsplit : pertX m S c ω = pertMu S c +
      ∑ p : S, (((ω p).1 : ℝ) - ((ω p).2 : ℝ)) / ((p : ℕ) : ℝ) := by
    dsimp [pertX, pertMu]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    field_simp
    ring
  rw [hsplit]
  ring

lemma sum_omega_cphase (m : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (t0 : ℝ) (d : ℤ)
    (hSpos : ∀ p ∈ S, 0 < p) :
    (∑ ω ∈ pertOmega m S, cphase ((d : ℝ) * (pertX m S c ω - t0))) =
      cphase ((d : ℝ) * (pertMu S c - t0)) *
        ∏ p : S, ((((pertCap m (p : ℕ) + 1) ^ 2 : ℕ) : ℂ) *
          ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1) d‖ ^ 2 : ℝ) : ℂ)) := by
  classical
  let g : S → (ℕ × ℕ) → ℂ := fun p q =>
    cphase ((d : ℝ) * (((q.1 : ℝ) - (q.2 : ℝ)) / ((p : ℕ) : ℝ)))
  have hterm : ∀ ω ∈ pertOmega m S,
      cphase ((d : ℝ) * (pertX m S c ω - t0)) =
        cphase ((d : ℝ) * (pertMu S c - t0)) * ∏ p : S, g p (ω p) := by
    intro ω hω
    rw [pertX_sub_t0_eq, mul_add, cphase_add]
    congr 1
    have h1 : (d : ℝ) * (∑ p : S,
        (((ω p).1 : ℝ) - ((ω p).2 : ℝ)) / ((p : ℕ) : ℝ)) =
        ∑ p : S, (d : ℝ) * ((((ω p).1 : ℝ) - ((ω p).2 : ℝ)) /
          ((p : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
    rw [h1]
    have h2 := cphase_sum (Finset.univ : Finset S)
      (fun p : S => (d : ℝ) * ((((ω p).1 : ℝ) - ((ω p).2 : ℝ)) /
        ((p : ℕ) : ℝ)))
    simpa [g] using h2
  calc
    (∑ ω ∈ pertOmega m S, cphase ((d : ℝ) * (pertX m S c ω - t0)))
        = ∑ ω ∈ pertOmega m S,
            cphase ((d : ℝ) * (pertMu S c - t0)) * ∏ p : S, g p (ω p) :=
          Finset.sum_congr rfl hterm
    _ = cphase ((d : ℝ) * (pertMu S c - t0)) *
          ∑ ω ∈ pertOmega m S, ∏ p : S, g p (ω p) := by
          rw [Finset.mul_sum]
    _ = cphase ((d : ℝ) * (pertMu S c - t0)) *
          ∏ p : S, ∑ q ∈ pairSet m (p : ℕ), g p q := by
          congr 1
          change (∑ ω ∈ Fintype.piFinset (fun p : S => pairSet m (p : ℕ)),
              ∏ p : S, g p (ω p)) = ∏ p : S, ∑ q ∈ pairSet m (p : ℕ), g p q
          exact (Finset.prod_univ_sum
            (t := fun p : S => pairSet m (p : ℕ)) (f := fun p q => g p q)).symm
    _ = cphase ((d : ℝ) * (pertMu S c - t0)) *
          ∏ p : S, ((((pertCap m (p : ℕ) + 1) ^ 2 : ℕ) : ℂ) *
            ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1) d‖ ^ 2 : ℝ) : ℂ)) := by
          congr 1
          apply Finset.prod_congr rfl
          intro p hp
          exact sum_pair_cphase (hSpos (p:ℕ) p.2) d

lemma avg_omega_cphase (m : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (t0 : ℝ) (d : ℤ)
    (hSpos : ∀ p ∈ S, 0 < p) :
    ((((pertOmega m S).card : ℝ)⁻¹ : ℝ) : ℂ) *
      (∑ ω ∈ pertOmega m S, cphase ((d : ℝ) * (pertX m S c ω - t0))) =
      cphase ((d : ℝ) * (pertMu S c - t0)) *
        ∏ p : S, ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1) d‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [sum_omega_cphase m S c t0 d hSpos]
  let P : ℕ := ∏ p : S, (pertCap m (p : ℕ) + 1) ^ 2
  have hcard : (pertOmega m S).card = P := by
    dsimp [P]; exact card_pertOmega m S
  have hcardpos : 0 < P := by
    dsimp [P]
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.succ_pos _) _
  have hPne : (P : ℝ) ≠ 0 := by exact_mod_cast hcardpos.ne'
  let F : S → ℂ := fun p =>
    ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1) d‖ ^ 2 : ℝ) : ℂ)
  have hprod_split :
      (∏ p : S, ((((pertCap m (p : ℕ) + 1) ^ 2 : ℕ) : ℂ) * F p)) =
        ((P : ℕ) : ℂ) * ∏ p : S, F p := by
    rw [Finset.prod_mul_distrib]
    congr 1
    dsimp [P]
    push_cast
    rfl
  rw [hprod_split]
  have hcardC : ((((pertOmega m S).card : ℝ)⁻¹ : ℝ) : ℂ) =
      (((P : ℕ) : ℂ)⁻¹) := by
    rw [hcard]
    push_cast
    rfl
  rw [hcardC]
  have hPnatne : ((P : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast hcardpos.ne'
  calc
    (((P : ℕ) : ℂ)⁻¹) *
        (cphase ((d : ℝ) * (pertMu S c - t0)) * (((P : ℕ) : ℂ) * ∏ p : S, F p))
        = ((((P : ℕ) : ℂ)⁻¹) * (((P : ℕ) : ℂ) * ∏ p : S, F p)) *
            cphase ((d : ℝ) * (pertMu S c - t0)) := by ring
    _ = (∏ p : S, F p) * cphase ((d : ℝ) * (pertMu S c - t0)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hPnatne, one_mul]
    _ = cphase ((d : ℝ) * (pertMu S c - t0)) * ∏ p : S, F p := by ring

lemma real_avg_re_eq {Ω : Type} (s : Finset Ω) (z : Ω → ℂ)
    (hs : 0 < s.card) :
    (1 / (s.card : ℝ)) * (∑ x ∈ s, (z x).re) =
      ((((s.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x ∈ s, z x).re := by
  have hCpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs
  have hre : (∑ x ∈ s, (z x).re) = (∑ x ∈ s, z x).re := by
    rw [Complex.re_sum]
  rw [hre]
  have hinv : ((((s.card : ℝ)⁻¹ : ℝ) : ℂ)) = ((1 / (s.card : ℝ) : ℝ) : ℂ) := by
    congr 1
    field_simp
  rw [hinv, show (∑ x ∈ s, z x) = ((∑ x ∈ s, z x).re : ℂ) +
      ((∑ x ∈ s, z x).im : ℂ) * Complex.I by
    apply Complex.ext <;> simp]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

lemma avg_re_cphase_eq (m : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (t0 : ℝ) (d : ℤ)
    (hSpos : ∀ p ∈ S, 0 < p) :
    (1 / ((pertOmega m S).card : ℝ)) *
      (∑ ω ∈ pertOmega m S,
        (cphase ((d : ℝ) * (pertX m S c ω - t0))).re) =
      (cphase ((d : ℝ) * (pertMu S c - t0)) *
        ∏ p : S, ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1) d‖ ^ 2 : ℝ) : ℂ)).re := by
  have hpos : 0 < (pertOmega m S).card := Finset.card_pos.mpr (pertOmega_nonempty m S)
  rw [real_avg_re_eq (pertOmega m S) (fun ω => cphase ((d : ℝ) * (pertX m S c ω - t0))) hpos]
  rw [avg_omega_cphase m S c t0 d hSpos]

lemma avg_omega_fejerK_eq (m : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (t0 : ℝ) (K : ℕ)
    (hSpos : ∀ p ∈ S, 0 < p) (hK : 0 < K) :
    (1 / ((pertOmega m S).card : ℝ)) *
      (∑ ω ∈ pertOmega m S, fejerK K (pertX m S c ω - t0)) =
      (1 / (K : ℝ)) *
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          (cphase (((((i : ℤ) - (j : ℤ)) : ℤ) : ℝ) * (pertMu S c - t0)) *
            ∏ p : S, ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1)
              ((i : ℤ) - (j : ℤ))‖ ^ 2 : ℝ) : ℂ)).re := by
  classical
  let Ω := pertOmega m S
  let C : ℝ := (Ω.card : ℝ)
  have hpos : 0 < Ω.card := Finset.card_pos.mpr (pertOmega_nonempty m S)
  have hCpos : (0 : ℝ) < C := by dsimp [C]; exact_mod_cast hpos
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let term : (S → ℕ × ℕ) → ℕ → ℕ → ℝ := fun ω i j =>
    (cphase ((((i : ℝ) - (j : ℝ)) * (pertX m S c ω - t0)))).re
  have hstep : ∀ ω : S → ℕ × ℕ,
      fejerK K (pertX m S c ω - t0) =
        (1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, term ω i j := by
    intro ω
    rw [fejerK_expand K (pertX m S c ω - t0)]
  have hswap : (∑ ω ∈ Ω, ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, term ω i j) =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, ∑ ω ∈ Ω, term ω i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  have hterm_eq : ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K,
      (1 / C) * (∑ ω ∈ Ω, term ω i j) =
        (cphase (((((i : ℤ) - (j : ℤ)) : ℤ) : ℝ) * (pertMu S c - t0)) *
          ∏ p : S, ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1)
            ((i : ℤ) - (j : ℤ))‖ ^ 2 : ℝ) : ℂ)).re := by
    intro i hi j hj
    have hcast : ((i : ℝ) - (j : ℝ)) = ((((i : ℤ) - (j : ℤ)) : ℤ) : ℝ) := by
      push_cast
      ring
    have hd : (1 / C) * (∑ ω ∈ Ω, term ω i j) =
        (1 / ((pertOmega m S).card : ℝ)) *
          (∑ ω ∈ pertOmega m S,
            (cphase (((((i : ℤ) - (j : ℤ)) : ℤ) : ℝ) *
              (pertX m S c ω - t0))).re) := by
      dsimp [term, Ω, C]
      congr 1
      apply Finset.sum_congr rfl
      intro ω hω
      rw [hcast]
    exact hd.trans (avg_re_cphase_eq m S c t0 ((i : ℤ) - (j : ℤ)) hSpos)
  calc
    (1 / ((pertOmega m S).card : ℝ)) *
      (∑ ω ∈ pertOmega m S, fejerK K (pertX m S c ω - t0))
        = (1 / C) * ∑ ω ∈ Ω,
            ((1 / (K : ℝ)) * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, term ω i j) := by
          dsimp [Ω, C]
          congr 1
          exact Finset.sum_congr rfl (fun ω hω => hstep ω)
    _ = (1 / C) * ((1 / (K : ℝ)) *
          ∑ ω ∈ Ω, ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, term ω i j) := by
          congr 1
          rw [Finset.mul_sum]
    _ = (1 / C) * ((1 / (K : ℝ)) *
          ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, ∑ ω ∈ Ω, term ω i j) := by
          rw [hswap]
    _ = (1 / (K : ℝ)) * ((1 / C) *
          ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, ∑ ω ∈ Ω, term ω i j) := by
          ring
    _ = (1 / (K : ℝ)) *
          ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            ((1 / C) * ∑ ω ∈ Ω, term ω i j) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
    _ = (1 / (K : ℝ)) *
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          (cphase (((((i : ℤ) - (j : ℤ)) : ℤ) : ℝ) * (pertMu S c - t0)) *
            ∏ p : S, ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1)
              ((i : ℤ) - (j : ℤ))‖ ^ 2 : ℝ) : ℂ)).re := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          exact hterm_eq i hi j hj

lemma cphase_re (y : ℝ) : (cphase y).re = Real.cos (2 * Real.pi * y) := by
  unfold cphase
  have harg : (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := rfl
  rw [harg]
  exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * y)

lemma factorSum_zero {p M : ℕ} (hM : 0 < M) : factorSum p M 0 = 1 := by
  unfold factorSum
  simp [cphase_zero]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  field_simp [hMpos.ne']
  exact div_self (by exact_mod_cast hMpos.ne')

lemma factorSum_neg (p M : ℕ) (d : ℤ) :
    factorSum p M (-d) = starRingEnd ℂ (factorSum p M d) := by
  classical
  unfold factorSum
  set sc : ℂ := (((1 : ℝ) / (M : ℝ) : ℝ) : ℂ)
  have hsc : starRingEnd ℂ sc = sc := by
    simp [sc]
  calc
    sc * ∑ u ∈ Finset.range M, cphase ((((-d : ℤ) : ℝ) * (u : ℝ)) / (p : ℝ))
        = sc * ∑ u ∈ Finset.range M,
            starRingEnd ℂ (cphase ((((d : ℤ) : ℝ) * (u : ℝ)) / (p : ℝ))) := by
          congr 1
          apply Finset.sum_congr rfl
          intro u hu
          rw [conj_cphase]
          congr 1
          push_cast
          ring
    _ = sc * starRingEnd ℂ (∑ u ∈ Finset.range M,
          cphase ((((d : ℤ) : ℝ) * (u : ℝ)) / (p : ℝ))) := by
          rw [map_sum]
    _ = starRingEnd ℂ (sc * ∑ u ∈ Finset.range M,
          cphase ((((d : ℤ) : ℝ) * (u : ℝ)) / (p : ℝ))) := by
          rw [map_mul, hsc]

lemma norm_factorSum_neg (p M : ℕ) (d : ℤ) :
    ‖factorSum p M (-d)‖ = ‖factorSum p M d‖ := by
  rw [factorSum_neg]
  change ‖star (factorSum p M d)‖ = ‖factorSum p M d‖
  exact norm_star _

lemma psi_even (m : ℕ) (S : Finset ℕ) (d : ℤ) :
    psi m S (-d) = psi m S d := by
  unfold psi
  apply Finset.prod_congr rfl
  intro p hp
  rw [norm_factorSum_neg]

lemma psi_zero_eq_one (m : ℕ) (S : Finset ℕ) :
    psi m S 0 = 1 := by
  unfold psi
  apply Finset.prod_eq_one
  intro p hp
  rw [factorSum_zero (Nat.succ_pos (pertCap m p))]
  norm_num

lemma prod_subtype_factorSum_eq_psi (m : ℕ) (S : Finset ℕ) (d : ℤ) :
    (∏ p : S, ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1) d‖ ^ 2 : ℝ) : ℂ)) =
      ((psi m S d : ℝ) : ℂ) := by
  classical
  have hattach : (∏ p : S, ‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1) d‖ ^ 2) =
      ∏ p ∈ S, ‖factorSum p (pertCap m p + 1) d‖ ^ 2 := by
    have h := (Finset.prod_attach S
      (fun p : ℕ => ‖factorSum p (pertCap m p + 1) d‖ ^ 2)).symm
    simpa [Finset.univ_eq_attach] using h.symm
  have hcast : (∏ p : S, ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1) d‖ ^ 2 : ℝ) : ℂ)) =
      ((∏ p : S, ‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1) d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
  rw [hcast, hattach]
  rfl

lemma psi_abs (m : ℕ) (S : Finset ℕ) (d : ℤ) :
    psi m S (|d| : ℤ) = psi m S d := by
  by_cases hd : 0 ≤ d
  · rw [abs_of_nonneg hd]
  · have hlt : d < 0 := lt_of_not_ge hd
    rw [abs_of_neg hlt, psi_even]

lemma cos_low_nonneg_real {m P : ℕ} {Δ : ℝ} (hPm : (800 : ℝ) * (m : ℝ) ≤ (P : ℝ))
    (hm : 0 < m) (hΔ : |Δ| ≤ 1 / (P : ℝ))
    {y : ℝ} (hy : |y| ≤ (100 : ℝ) * (m : ℝ)) :
    0 ≤ Real.cos (2 * Real.pi * (y * Δ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  have hyΔ : |y * Δ| ≤ 1 / 8 := by
    rw [abs_mul]
    have hmul := mul_le_mul hy hΔ (abs_nonneg Δ) (by positivity : (0 : ℝ) ≤ 100 * (m : ℝ))
    have hsimpl : (100 : ℝ) * (m : ℝ) * (1 / (P : ℝ)) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ hPpos (by norm_num)]
      nlinarith
    linarith
  have hangle : |2 * Real.pi * (y * Δ)| ≤ Real.pi / 2 := by
    have heq : 2 * Real.pi * (y * Δ) = (2 * Real.pi) * (y * Δ) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h1 : 2 * Real.pi * |y * Δ| ≤ 2 * Real.pi * (1 / 8) :=
      mul_le_mul_of_nonneg_left hyΔ (by positivity)
    have h2 : 2 * Real.pi * (1 / 8) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    linarith
  have habs := abs_le.mp hangle
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le habs.1 habs.2

lemma fejer_term_pointwise {m P : ℕ} {S : Finset ℕ} {Δ : ℝ}
    (hm : 0 < m) (hPm : (800 : ℝ) * (m : ℝ) ≤ (P : ℝ))
    (hΔ : |Δ| ≤ 1 / (P : ℝ)) {i j : ℕ} :
    let d : ℤ := (i : ℤ) - (j : ℤ)
    (cphase ((d : ℝ) * Δ) * ((psi m S d : ℝ) : ℂ)).re ≥
      (if i = j then (1 : ℝ) else 0) -
        (if ((100 : ℤ) * (m : ℤ) < |d|) then psi m S |d| else 0) := by
  intro d
  by_cases hij : i = j
  · subst j
    have hd0 : d = 0 := by dsimp [d]; omega
    have hpsi : psi m S d = 1 := by rw [hd0, psi_zero_eq_one]
    have hterm : (cphase ((d : ℝ) * Δ) * ((psi m S d : ℝ) : ℂ)).re = 1 := by
      have hc : cphase ((d : ℝ) * Δ) = 1 := by
        rw [hd0]
        simp [cphase_zero]
      rw [hc, hpsi]
      simp
    rw [hterm, if_pos rfl]
    have hnot : ¬ ((100 : ℤ) * (m : ℤ) < |d|) := by rw [hd0]; simp
    rw [if_neg hnot]
    norm_num
  · have hdiag0 : (if i = j then (1 : ℝ) else 0) = 0 := if_neg hij
    rw [hdiag0, zero_sub]
    by_cases hhigh : ((100 : ℤ) * (m : ℤ) < |d|)
    · rw [if_pos hhigh]
      have hterm_abs : |(cphase ((d : ℝ) * Δ) * ((psi m S d : ℝ) : ℂ)).re| ≤ psi m S |d| := by
        have hre_le := Complex.abs_re_le_norm (cphase ((d : ℝ) * Δ) * ((psi m S d : ℝ) : ℂ))
        have hnorm : ‖cphase ((d : ℝ) * Δ) * ((psi m S d : ℝ) : ℂ)‖ = psi m S d := by
          rw [norm_mul, cphase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (psi_nonneg m S d)]
        rw [hnorm] at hre_le
        have hre_le' : |(cphase ((d : ℝ) * Δ) * ((psi m S d : ℝ) : ℂ)).re| ≤
            psi m S |d| := by
          rw [psi_abs m S d]
          exact hre_le
        exact hre_le'
      have := neg_abs_le ((cphase ((d : ℝ) * Δ) * ((psi m S d : ℝ) : ℂ)).re)
      linarith
    · rw [if_neg hhigh]
      have hlowZ : |d| ≤ 100 * (m : ℤ) := by omega
      have hlowR : |(d : ℝ)| ≤ (100 : ℝ) * (m : ℝ) := by
        have hcast : ((|d| : ℤ) : ℝ) ≤ (100 : ℝ) * (m : ℝ) := by exact_mod_cast hlowZ
        simpa [Int.cast_abs] using hcast
      have hterm_eq : (cphase ((d : ℝ) * Δ) * ((psi m S d : ℝ) : ℂ)).re =
          Real.cos (2 * Real.pi * ((d : ℝ) * Δ)) * psi m S d := by
        rw [Complex.mul_re, cphase_re]
        simp [Complex.ofReal_re, Complex.ofReal_im]
      rw [hterm_eq]
      have hcos := cos_low_nonneg_real hPm hm hΔ (y := (d : ℝ)) hlowR
      have hpsi := psi_nonneg m S d
      nlinarith

lemma sum_ite_psi_le_freqRange {ι : Type} [DecidableEq ι] {m K : ℕ} {S : Finset ℕ}
    (s : Finset ι) (f : ι → ℤ)
    (hmap : ∀ j ∈ s, ((100 : ℤ) * (m : ℤ) < f j) → f j ∈ freqRange m K)
    (hinj : Set.InjOn f s) :
    (∑ j ∈ s, if ((100 : ℤ) * (m : ℤ) < f j) then psi m S (f j) else 0) ≤
      ∑ d ∈ freqRange m K, psi m S d := by
  classical
  let F := s.filter fun j => ((100 : ℤ) * (m : ℤ) < f j)
  have hsum : (∑ j ∈ s, if ((100 : ℤ) * (m : ℤ) < f j) then psi m S (f j) else 0) =
      ∑ j ∈ F, psi m S (f j) := by
    rw [Finset.sum_filter]
  rw [hsum]
  have hinjF : Set.InjOn f F := hinj.mono (Finset.filter_subset _ _)
  have himage : (∑ j ∈ F, psi m S (f j)) = ∑ d ∈ F.image f, psi m S d := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    exact hinjF ha hb hab
  rw [himage]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    have hd' := Finset.mem_image.mp hd
    obtain ⟨j, hjF, rfl⟩ := hd'
    have hj := Finset.mem_filter.mp hjF
    exact hmap j hj.1 hj.2
  · intro d hd hnot
    exact psi_nonneg m S d

lemma highsum_le {m P : ℕ} {S : Finset ℕ} (hKpos : 0 < Kcut Λ P m) :
    (∑ i ∈ Finset.range (Kcut Λ P m), ∑ j ∈ Finset.range (Kcut Λ P m),
      (if ((100 : ℤ) * (m : ℤ) < |(i : ℤ) - (j : ℤ)|)
        then psi m S |(i : ℤ) - (j : ℤ)| else 0))
    ≤ 2 * (Kcut Λ P m : ℝ) * (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) := by
  classical
  let K := Kcut Λ P m
  let Sfreq : ℝ := ∑ d ∈ freqRange m K, psi m S d
  have hSnonneg : 0 ≤ Sfreq := by
    dsimp [Sfreq]
    exact Finset.sum_nonneg (fun d hd => psi_nonneg m S d)
  have hinner : ∀ i ∈ Finset.range K,
      (∑ j ∈ Finset.range K,
        (if ((100 : ℤ) * (m : ℤ) < |(i : ℤ) - (j : ℤ)|)
          then psi m S |(i : ℤ) - (j : ℤ)| else 0)) ≤ 2 * Sfreq := by
    intro i hi
    have hiK : i < K := Finset.mem_range.mp hi
    have hsplit : ∀ j : ℕ,
        (if ((100 : ℤ) * (m : ℤ) < |(i : ℤ) - (j : ℤ)|)
          then psi m S |(i : ℤ) - (j : ℤ)| else 0) =
        (if ((100 : ℤ) * (m : ℤ) < (i : ℤ) - (j : ℤ))
          then psi m S ((i : ℤ) - (j : ℤ)) else 0) +
        (if ((100 : ℤ) * (m : ℤ) < (j : ℤ) - (i : ℤ))
          then psi m S ((j : ℤ) - (i : ℤ)) else 0) := by
      intro j
      by_cases hpos : ((100 : ℤ) * (m : ℤ) < (i : ℤ) - (j : ℤ))
      · have habs : |(i : ℤ) - (j : ℤ)| = (i : ℤ) - (j : ℤ) :=
          abs_of_pos (by omega)
        have hneg : ¬ ((100 : ℤ) * (m : ℤ) < (j : ℤ) - (i : ℤ)) := by omega
        rw [if_pos (by rw [habs]; exact hpos), if_pos hpos, if_neg hneg]
        rw [habs]
        ring
      · by_cases hneg : ((100 : ℤ) * (m : ℤ) < (j : ℤ) - (i : ℤ))
        · have hpos' : |(i : ℤ) - (j : ℤ)| = (j : ℤ) - (i : ℤ) := by
            rw [← neg_sub (j : ℤ) i, abs_neg]
            exact abs_of_pos (by omega)
          have hnegi : ¬ ((100 : ℤ) * (m : ℤ) < (i : ℤ) - (j : ℤ)) := hpos
          rw [if_pos (by rw [hpos']; exact hneg), if_neg hnegi, if_pos hneg]
          rw [hpos']
          ring
        · have hnotabs : ¬ ((100 : ℤ) * (m : ℤ) < |(i : ℤ) - (j : ℤ)|) := by
            intro h
            by_cases hd : 0 ≤ (i : ℤ) - (j : ℤ)
            · have : |(i : ℤ) - (j : ℤ)| = (i : ℤ) - (j : ℤ) := abs_of_nonneg hd
              rw [this] at h; exact hpos h
            · have hdn : (i : ℤ) - (j : ℤ) < 0 := lt_of_not_ge hd
              have : |(i : ℤ) - (j : ℤ)| = (j : ℤ) - (i : ℤ) := by
                rw [← neg_sub (j : ℤ) i, abs_neg]
                exact abs_of_pos (by omega)
              rw [this] at h; exact hneg h
          rw [if_neg hnotabs, if_neg hpos, if_neg hneg]
          ring
    have hsum_split : (∑ j ∈ Finset.range K,
        (if ((100 : ℤ) * (m : ℤ) < |(i : ℤ) - (j : ℤ)|)
          then psi m S |(i : ℤ) - (j : ℤ)| else 0)) =
        (∑ j ∈ Finset.range K,
          if ((100 : ℤ) * (m : ℤ) < (i : ℤ) - (j : ℤ))
          then psi m S ((i : ℤ) - (j : ℤ)) else 0) +
        (∑ j ∈ Finset.range K,
          if ((100 : ℤ) * (m : ℤ) < (j : ℤ) - (i : ℤ))
          then psi m S ((j : ℤ) - (i : ℤ)) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      exact hsplit j
    have hmap1 : ∀ j ∈ Finset.range K,
        ((100 : ℤ) * (m : ℤ) < (i : ℤ) - (j : ℤ)) →
          (i : ℤ) - (j : ℤ) ∈ freqRange m K := by
      intro j hj hlt
      have hjK : j < K := Finset.mem_range.mp hj
      rw [freqRange, Finset.mem_Icc]
      constructor <;> omega
    have hinj1 : Set.InjOn (fun j : ℕ => (i : ℤ) - (j : ℤ)) (Finset.range K) := by
      intro a ha b hb hab
      dsimp only at hab
      have hcast : (a : ℤ) = (b : ℤ) := by
        have h2 := congrArg (fun z : ℤ => (i : ℤ) - z) hab
        omega
      exact_mod_cast hcast
    have hbound1 := sum_ite_psi_le_freqRange (S := S) (s := Finset.range K)
      (fun j : ℕ => (i : ℤ) - (j : ℤ)) hmap1 hinj1
    have hmap2 : ∀ j ∈ Finset.range K,
        ((100 : ℤ) * (m : ℤ) < (j : ℤ) - (i : ℤ)) →
          (j : ℤ) - (i : ℤ) ∈ freqRange m K := by
      intro j hj hlt
      have hjK : j < K := Finset.mem_range.mp hj
      rw [freqRange, Finset.mem_Icc]
      constructor <;> omega
    have hinj2 : Set.InjOn (fun j : ℕ => (j : ℤ) - (i : ℤ)) (Finset.range K) := by
      intro a ha b hb hab
      dsimp only at hab
      have hcast : (a : ℤ) = (b : ℤ) := by
        have h2 := congrArg (fun z : ℤ => z + (i : ℤ)) hab
        omega
      exact_mod_cast hcast
    have hbound2 := sum_ite_psi_le_freqRange (S := S) (s := Finset.range K)
      (fun j : ℕ => (j : ℤ) - (i : ℤ)) hmap2 hinj2
    rw [hsum_split]
    have hSfreq_eq : (∑ d ∈ freqRange m K, psi m S d) = Sfreq := rfl
    linarith [hbound1, hbound2]
  calc
    (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
      (if ((100 : ℤ) * (m : ℤ) < |(i : ℤ) - (j : ℤ)|)
        then psi m S |(i : ℤ) - (j : ℤ)| else 0))
        ≤ ∑ i ∈ Finset.range K, 2 * Sfreq := Finset.sum_le_sum hinner
    _ = (K : ℝ) * (2 * Sfreq) := by simp
    _ = 2 * (Kcut Λ P m : ℝ) * (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) := by
          dsimp [K, Sfreq]; ring

lemma prod_attach_factorSum_eq_psi (m : ℕ) (S : Finset ℕ) (d : ℤ) :
    (∏ p ∈ S.attach, ((‖factorSum (p : ℕ) (pertCap m (p : ℕ) + 1) d‖ ^ 2 : ℝ) : ℂ)) =
      ((psi m S d : ℝ) : ℂ) := by
  rw [← Complex.ofReal_prod]
  congr 1
  have hreal := Finset.prod_attach S
    (fun p : ℕ => ‖factorSum p (pertCap m p + 1) d‖ ^ 2)
  dsimp [psi]
  rw [hreal]

lemma avg_fejerK_ge_half {m P : ℕ} {Λ : ℝ} {S : Finset ℕ} {c : ℕ → ℕ} {t0 : ℝ}
    (hm : 0 < m) (hΛ : 0 < Λ) (hmΛ : Λ ≤ (m : ℝ))
    (hPm : (800 : ℝ) * (m : ℝ) ≤ (P : ℝ))
    (hSpos : ∀ p ∈ S, 0 < p)
    (hDelta : |pertMu S c - t0| ≤ 1 / (P : ℝ))
    (hsum : (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤
      (1 / ((pertOmega m S).card : ℝ)) *
        (∑ ω ∈ pertOmega m S,
          fejerK (Kcut Λ P m) (pertX m S c ω - t0)) := by
  classical
  let K := Kcut Λ P m
  let Δ := pertMu S c - t0
  let dOf : ℕ → ℕ → ℤ := fun i j => (i : ℤ) - (j : ℤ)
  let term : ℕ → ℕ → ℝ := fun i j =>
    (cphase ((dOf i j : ℝ) * Δ) * ((psi m S (dOf i j) : ℝ) : ℂ)).re
  let diag : ℕ → ℕ → ℝ := fun i j => if i = j then 1 else 0
  let high : ℕ → ℕ → ℝ := fun i j =>
    if ((100 : ℤ) * (m : ℤ) < |dOf i j|) then psi m S |dOf i j| else 0
  have hKpos : 0 < K := by
    dsimp [K, Kcut]
    apply Nat.floor_pos.mpr
    dsimp [Usmall]
    have hP2 : (1 : ℝ) < (P : ℝ) := by
      have : (800 : ℝ) * (m : ℝ) ≤ (P : ℝ) := hPm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hus : (1 : ℝ) ≤ (m : ℝ) / Λ := by
      rw [le_div_iff₀ hΛ]; simpa using hmΛ
    have hUge1 : (1 : ℝ) ≤ (P : ℝ) ^ (3 * (1 : ℝ)) := by
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := le_of_lt hP2
      calc
        (1 : ℝ) ≤ (P : ℝ) := hP1
        _ = (P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (P : ℝ) ^ (3 * (1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hP2.le (by norm_num)
    refine le_trans hUge1 ?_
    apply Real.rpow_le_rpow_of_exponent_le hP2.le
    nlinarith
  -- rewrite the averaged Fejer expression using `psi`
  have hEeq := avg_omega_fejerK_eq m S c t0 K hSpos hKpos
  have hEeq' : (1 / ((pertOmega m S).card : ℝ)) *
      (∑ ω ∈ pertOmega m S, fejerK K (pertX m S c ω - t0)) =
      (1 / (K : ℝ)) *
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, term i j := by
    rw [hEeq]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [term, dOf, Δ]
    rw [prod_attach_factorSum_eq_psi]
  have hpoint : ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K,
      diag i j - high i j ≤ term i j := by
    intro i hi j hj
    have := fejer_term_pointwise (m := m) (P := P) (S := S) (Δ := Δ) hm hPm hDelta (i := i) (j := j)
    simpa [diag, high, term, dOf, Δ] using this
  have hdiag_sum : (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, diag i j) = (K : ℝ) := by
    have hinner : ∀ i ∈ Finset.range K,
        (∑ j ∈ Finset.range K, diag i j) = (1 : ℝ) := by
      intro i hi
      dsimp [diag]
      rw [Finset.sum_ite_eq]
      simp [hi]
    calc
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, diag i j)
          = ∑ i ∈ Finset.range K, (1 : ℝ) := Finset.sum_congr rfl hinner
      _ = (K : ℝ) := by simp
  have hsum_diag_high : (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (diag i j - high i j)) =
      (K : ℝ) - (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, high i j) := by
    calc
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (diag i j - high i j))
          = ∑ i ∈ Finset.range K,
              ((∑ j ∈ Finset.range K, diag i j) -
                (∑ j ∈ Finset.range K, high i j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_sub_distrib]
      _ = (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, diag i j) -
            (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, high i j) := by
            rw [Finset.sum_sub_distrib]
      _ = (K : ℝ) - (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, high i j) := by
            rw [hdiag_sum]
  have hterm_ge : (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (diag i j - high i j)) ≤
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, term i j) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hpoint i hi j hj
  have hhigh := highsum_le (m := m) (P := P) (S := S) hKpos
  have hKnonneg : (0 : ℝ) ≤ (K : ℝ) := by positivity
  have hsum_ge : (K : ℝ) - 2 * (K : ℝ) *
      (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) ≤
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, term i j) := by
    have hh : (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, high i j) ≤
        2 * (K : ℝ) * (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) := by
      simpa [K, high, dOf] using hhigh
    rw [hsum_diag_high] at hterm_ge
    linarith
  have h1 : (1 / (K : ℝ)) * ((K : ℝ) - 2 * (K : ℝ) *
      (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d)) ≤
      (1 / (K : ℝ)) * (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, term i j) :=
    mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have hleft : (1 / (K : ℝ)) * ((K : ℝ) - 2 * (K : ℝ) *
      (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d)) =
      1 - 2 * (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) := by
    field_simp [hKne]
  have hge : 1 - 2 * (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) ≤
      (1 / (K : ℝ)) * (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, term i j) := by
    linarith
  have hR : (1 / 2 : ℝ) ≤ 1 - 2 * (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) := by
    linarith
  calc
    (1 / 2 : ℝ) ≤ 1 - 2 * (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) := hR
    _ ≤ (1 / (K : ℝ)) * (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, term i j) := hge
    _ = (1 / ((pertOmega m S).card : ℝ)) *
        (∑ ω ∈ pertOmega m S, fejerK K (pertX m S c ω - t0)) := hEeq'.symm

lemma exists_coeff_of_freqSum_le {m P : ℕ} {Λ : ℝ} {S : Finset ℕ}
    (hm : 0 < m) (hΛ : 0 < Λ) (hmΛ : 4 * Λ ≤ (m : ℝ))
    (hSpos : ∀ p ∈ S, 0 < p) (hPle : ∀ p ∈ S, (P : ℝ) ≤ (p : ℝ))
    (hScard_pos : 0 < S.card) (hScard_le : S.card ≤ m)
    (hSclose : (9 / 10 : ℝ) * (m : ℝ) ≤ (S.card : ℝ))
    (hPm : (800 : ℝ) * (m : ℝ) ≤ (P : ℝ))
    (hsum : (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) ≤ 1 / 4) :
    ∀ τ : ℝ, 1 / 2 ≤ τ → τ ≤ 3 / 2 →
      ∃ a : ℕ → ℕ,
        (∀ p ∈ S, a p ≤ ⌊2 * (p : ℝ) / (m : ℝ)⌋₊) ∧
        τ - (P : ℝ) ^ (-(m : ℝ) / Λ) < recipSumNat S a ∧
        recipSumNat S a < τ := by
  classical
  intro τ hτ1 hτ2
  let V : ℝ := (P : ℝ) ^ ((m : ℝ) / Λ)
  let m' : ℕ := S.card
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hPmR : (800 : ℝ) * (m : ℝ) ≤ (P : ℝ) := hPm
  have hm'pos : 0 < m' := hScard_pos
  have hm'R : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'pos
  have hm'leR : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hScard_le
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  have hPge2 : (2 : ℝ) ≤ (P : ℝ) := by linarith
  have hu4 : (4 : ℝ) ≤ (m : ℝ) / Λ := by
    rw [le_div_iff₀ hΛ]
    linarith [hmΛ]
  have hVge16 : (16 : ℝ) ≤ V := by
    dsimp [V]
    have hP4 : (P : ℝ) ^ (4 : ℝ) ≤ (P : ℝ) ^ ((m : ℝ) / Λ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hu4
    have h4 : (2 : ℝ) ^ (4 : ℝ) ≤ (P : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hPge2 (by norm_num)
    have h24 : (2 : ℝ) ^ (4 : ℝ) = (16 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h24] at h4
    exact h4.trans hP4
  have hVge2 : (2 : ℝ) ≤ V := by linarith
  have ht0_ge : (1 / 4 : ℝ) ≤ τ - 1 / (2 * V) := by
    have h1 : 1 / (2 * V) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hVge2]
    linarith
  have ht0_le : τ - 1 / (2 * V) ≤ 3 / 2 := by
    have h1 : 0 ≤ 1 / (2 * V) := by positivity
    linarith
  let t0 : ℝ := τ - 1 / (2 * V)
  have hcenter_exists := exists_directed_centers S hSpos (P : ℝ) hPpos hPle t0
    (by linarith) m' hm'pos
  obtain ⟨c, hcenter, hsumcenter⟩ := hcenter_exists
  have hmu_eq : pertMu S c = ∑ p ∈ S, (c p : ℝ) / (p : ℝ) := by
    dsimp [pertMu]
    rw [← Finset.sum_attach S (fun p : ℕ => (c p : ℝ) / (p : ℝ))]
  have ht0sum : (∑ p ∈ S, (t0 * (p : ℝ) / (m' : ℝ)) / (p : ℝ)) = t0 := by
    have hconst : ∀ p ∈ S, (t0 * (p : ℝ) / (m' : ℝ)) / (p : ℝ) = t0 / (m' : ℝ) := by
      intro p hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hSpos p hp
      field_simp [hp0.ne', hm'R.ne']
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℝ) = (m' : ℝ) := rfl
    rw [hcard]
    field_simp [hm'R.ne']
  have hDelta : |pertMu S c - t0| ≤ 1 / (P : ℝ) := by
    have h := hsumcenter
    rw [ht0sum, ← hmu_eq] at h
    exact h
  have havg := avg_fejerK_ge_half (m := m) (P := P) (Λ := Λ) (S := S)
    (c := c) (t0 := t0) hm hΛ (by linarith [hmΛ]) hPmR hSpos hDelta hsum
  -- properties of the perturbation support
  have hcoord_bound : ∀ (p : S) (ω : S → ℕ × ℕ) (hω : ω ∈ pertOmega m S),
      (ω p).1 ≤ pertCap m (p : ℕ) ∧ (ω p).2 ≤ pertCap m (p : ℕ) := by
    intro p ω hω
    have hmem := (Fintype.mem_piFinset.mp hω) p
    have hr := Finset.mem_product.mp hmem
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hr.1),
      Nat.le_of_lt_succ (Finset.mem_range.mp hr.2)⟩
  have hXdiff_le : ∀ ω ∈ pertOmega m S,
      |pertX m S c ω - t0 - (pertMu S c - t0)| ≤ 1 / 8 := by
    intro ω hω
    have hXeq := pertX_sub_t0_eq m S c t0 ω
    have hdiff : pertX m S c ω - t0 - (pertMu S c - t0) =
        ∑ p : S, (((ω p).1 : ℝ) - ((ω p).2 : ℝ)) / ((p : ℕ) : ℝ) := by
      rw [hXeq]; ring
    rw [hdiff]
    have hterm : ∀ p : S,
        |(((ω p).1 : ℝ) - ((ω p).2 : ℝ)) / ((p : ℕ) : ℝ)| ≤ 1 / (8 * (m : ℝ)) := by
      intro p
      have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hSpos p p.2
      have hb := hcoord_bound p ω hω
      have h1 : |((ω p).1 : ℝ) - ((ω p).2 : ℝ)| ≤ (pertCap m (p : ℕ) : ℝ) := by
        rw [abs_le]
        constructor
        · have : (0 : ℝ) ≤ ((ω p).1 : ℝ) := by positivity
          have : (0 : ℝ) ≤ ((ω p).2 : ℝ) := by positivity
          have hcapnn : (0 : ℝ) ≤ (pertCap m (p:ℕ) : ℝ) := by positivity
          -- from bounds
          have : ((ω p).1 : ℝ) ≤ (pertCap m (p:ℕ) : ℝ) := by exact_mod_cast hb.1
          have : ((ω p).2 : ℝ) ≤ (pertCap m (p:ℕ) : ℝ) := by exact_mod_cast hb.2
          nlinarith
        · have h1' : ((ω p).1 : ℝ) ≤ (pertCap m (p:ℕ) : ℝ) := by exact_mod_cast hb.1
          have h2' : ((ω p).2 : ℝ) ≤ (pertCap m (p:ℕ) : ℝ) := by exact_mod_cast hb.2
          have h0 : (0 : ℝ) ≤ (pertCap m (p:ℕ) : ℝ) := by positivity
          nlinarith
      have hcap_le : (pertCap m (p:ℕ) : ℝ) ≤ ((p:ℝ) / (8 * (m:ℝ))) :=
        Nat.floor_le (by positivity)
      calc
        |(((ω p).1 : ℝ) - ((ω p).2 : ℝ)) / ((p : ℕ) : ℝ)|
            = |((ω p).1 : ℝ) - ((ω p).2 : ℝ)| / ((p : ℕ) : ℝ) := by
              rw [abs_div, abs_of_pos hp0]
        _ ≤ (pertCap m (p:ℕ) : ℝ) / ((p : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right h1 hp0.le
        _ ≤ ((p:ℝ) / (8 * (m:ℝ))) / ((p : ℕ) : ℝ) := by
              apply div_le_div_of_nonneg_right hcap_le hp0.le
        _ = 1 / (8 * (m : ℝ)) := by
              field_simp [hp0.ne', hmR.ne']
    calc
      |(∑ p : S, (((ω p).1 : ℝ) - ((ω p).2 : ℝ)) / ((p : ℕ) : ℝ))|
          ≤ ∑ p : S, |(((ω p).1 : ℝ) - ((ω p).2 : ℝ)) / ((p : ℕ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : S, (1 / (8 * (m : ℝ))) := Finset.sum_le_sum (fun p hp => hterm p)
      _ = (m' : ℝ) * (1 / (8 * (m : ℝ))) := by simp [m']
      _ ≤ (m : ℝ) * (1 / (8 * (m : ℝ))) := by
            apply mul_le_mul_of_nonneg_right hm'leR (by positivity)
      _ = 1 / 8 := by field_simp [hmR.ne']
  have hsupport : ∀ ω ∈ pertOmega m S, |pertX m S c ω - t0| ≤ 1 / 2 := by
    intro ω hω
    have h1 := hXdiff_le ω hω
    have h2 : |pertX m S c ω - t0| = |(pertMu S c - t0) +
        (pertX m S c ω - t0 - (pertMu S c - t0))| := by congr 1; ring
    rw [h2]
    have htri := abs_add_le (pertMu S c - t0)
      (pertX m S c ω - t0 - (pertMu S c - t0))
    have hP1 : 1 / (P : ℝ) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hPpos (by norm_num)]
      nlinarith [hPmR, hm1R]
    linarith
  -- upper bound via Fejer tail, contradiction if no good point
  have hKpos : 0 < Kcut Λ P m := by
    have hKpos' : 0 < Kcut Λ P m := by
      -- same as in avg_fejerK_ge_half
      apply Nat.floor_pos.mpr
      dsimp [Usmall]
      have hPgt1 : (1 : ℝ) < (P : ℝ) := by linarith
      have hus : (1 : ℝ) ≤ (m : ℝ) / Λ := by
        rw [le_div_iff₀ hΛ]; linarith [hmΛ]
      have hUge1 : (1 : ℝ) ≤ (P : ℝ) ^ (3 * (1 : ℝ)) := by
        have hP1 : (1 : ℝ) ≤ (P : ℝ) := le_of_lt hPgt1
        calc
          (1 : ℝ) ≤ (P : ℝ) := hP1
          _ = (P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (P : ℝ) ^ (3 * (1 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hPgt1.le (by norm_num)
      refine le_trans hUge1 ?_
      apply Real.rpow_le_rpow_of_exponent_le hPgt1.le
      nlinarith
    exact hKpos'
  have hUsmall_eq : Usmall Λ P m = V ^ 3 := by
    have hPnonneg : (0 : ℝ) ≤ (P : ℝ) := hPpos.le
    dsimp [Usmall, V]
    rw [show (P : ℝ) ^ (3 * ((m : ℝ) / Λ)) =
        (P : ℝ) ^ (((m : ℝ) / Λ) * (3 : ℝ)) by congr 1; ring]
    rw [Real.rpow_mul hPnonneg]
    rw [show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hK_le : (Kcut Λ P m : ℝ) ≤ V ^ 3 := by
    have hKle' : (Kcut Λ P m : ℝ) ≤ Usmall Λ P m := by
      dsimp [Kcut]
      exact Nat.floor_le (by dsimp [Usmall]; positivity)
    rwa [hUsmall_eq] at hKle'
  have hK_gt_two : 2 * V ^ 2 < (Kcut Λ P m : ℝ) := by
    have hfloor : Usmall Λ P m < (Kcut Λ P m : ℝ) + 1 := by
      dsimp [Kcut]
      exact Nat.lt_floor_add_one _
    rw [hUsmall_eq] at hfloor
    have hV2 : (2 : ℝ) ≤ V := hVge2
    have hcube : 2 * V ^ 2 + 1 ≤ V ^ 3 := by nlinarith [hV2]
    linarith
  have hratio : V ^ 2 / (Kcut Λ P m : ℝ) < 1 / 2 := by
    have hKposR : (0 : ℝ) < (Kcut Λ P m : ℝ) := by exact_mod_cast hKpos
    rw [div_lt_iff₀ hKposR]
    linarith
  -- show existence of good ω
  have hgood_exists : ∃ ω ∈ pertOmega m S,
      τ - 1 / V < pertX m S c ω ∧ pertX m S c ω < τ := by
    by_contra hnone
    have hnone' : ∀ ω : S → ℕ × ℕ, ω ∈ pertOmega m S →
        ¬ (τ - 1 / V < pertX m S c ω ∧ pertX m S c ω < τ) := by
      intro ω hω h
      exact hnone ⟨ω, hω, h⟩
    have hbound_each : ∀ ω ∈ pertOmega m S,
        fejerK (Kcut Λ P m) (pertX m S c ω - t0) ≤ V ^ 2 / (Kcut Λ P m : ℝ) := by
      intro ω hω
      have hnotinterval : ¬ (τ - 1 / V < pertX m S c ω ∧ pertX m S c ω < τ) :=
        hnone' ω hω
      have hy1 : |pertX m S c ω - t0| ≤ 1 / 2 := hsupport ω hω
      have hy_ne : pertX m S c ω - t0 ≠ 0 := by
        intro hzero
        have heq : pertX m S c ω = t0 := by linarith
        have hVpos : (0 : ℝ) < V := by linarith
        have hhalf : 1 / (2 * V) = (1 / V) / 2 := by field_simp
        have hinside : τ - 1 / V < pertX m S c ω ∧ pertX m S c ω < τ := by
          constructor
          · rw [heq]; dsimp [t0]
            have h2 : 1 / V = 2 * ((1 / V) / 2) := by ring
            rw [hhalf]
            have hpos : 0 < (1 / V) / 2 := by positivity
            linarith [hτ1]
          · rw [heq]; dsimp [t0]
            have hpos : 0 < 1 / (2 * V) := by positivity
            linarith [hτ2]
        exact hnotinterval hinside
      have hy_ge : 1 / (2 * V) ≤ abs (pertX m S c ω - t0) := by
        have hout : pertX m S c ω ≤ τ - 1 / V ∨ τ ≤ pertX m S c ω := by
          by_cases h1 : pertX m S c ω ≤ τ - 1 / V
          · left; exact h1
          · right
            by_contra h2
            have h2' : pertX m S c ω < τ := lt_of_not_ge h2
            exact hnotinterval ⟨lt_of_not_ge h1, h2'⟩
        have hVpos : (0 : ℝ) < V := by linarith
        have hhalf : 1 / (2 * V) = (1 / V) / 2 := by field_simp
        cases hout with
        | inl hle =>
            have hle' : pertX m S c ω - t0 ≤ -(1 / (2 * V)) := by
              dsimp [t0]; rw [hhalf]; linarith
            have : |pertX m S c ω - t0| = -(pertX m S c ω - t0) :=
              abs_of_nonpos (by
                have hpos : 0 < 1 / (2 * V) := by positivity
                linarith [hle', hpos])
            rw [this]; linarith
        | inr hge =>
            have hge' : 1 / (2 * V) ≤ pertX m S c ω - t0 := by
              dsimp [t0]; rw [hhalf]; linarith
            have : |pertX m S c ω - t0| = pertX m S c ω - t0 :=
              abs_of_nonneg (by
                have hpos : 0 < 1 / (2 * V) := by positivity
                linarith [hge', hpos])
            rw [this]; exact hge'
      have hKpos : 0 < Kcut Λ P m := hKpos
      have hle := fejerK_le_inv_four_sq hKpos hy1 hy_ne
      have hy_sq : (1 / (2 * V)) ^ 2 ≤ (pertX m S c ω - t0) ^ 2 := by
        have hnonneg : (0 : ℝ) ≤ 1 / (2 * V) := by positivity
        have := pow_le_pow_left₀ hnonneg hy_ge 2
        simpa [abs_sq] using this
      have hKposR : (0 : ℝ) < (Kcut Λ P m : ℝ) := by exact_mod_cast hKpos
      have hsq_pos : 0 < (pertX m S c ω - t0) ^ 2 := by
        have : (pertX m S c ω - t0) ≠ 0 := hy_ne
        positivity
      have h1 : 1 / (4 * (Kcut Λ P m : ℝ) * (pertX m S c ω - t0) ^ 2) ≤
          V ^ 2 / (Kcut Λ P m : ℝ) := by
        have hden : 4 * (Kcut Λ P m : ℝ) * (pertX m S c ω - t0) ^ 2 ≥
            (Kcut Λ P m : ℝ) * (1 / V ^ 2) := by
          have hV2pos : 0 < V ^ 2 := by positivity
          have hfour : 1 / V ^ 2 ≤ 4 * (pertX m S c ω - t0) ^ 2 := by
            have h := hy_sq
            have hV2 : (1 / (2 * V)) ^ 2 = 1 / (4 * V ^ 2) := by field_simp; ring
            rw [hV2] at h
            have h4 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)
            have hleft : 4 * (1 / (4 * V ^ 2)) = 1 / V ^ 2 := by
              field_simp [hV2pos.ne']
            linarith [h4, hleft]
          have := mul_le_mul_of_nonneg_left hfour hKposR.le
          nlinarith [this]
        have hdenpos : 0 < (Kcut Λ P m : ℝ) * (1 / V ^ 2) := by positivity
        calc
          1 / (4 * (Kcut Λ P m : ℝ) * (pertX m S c ω - t0) ^ 2)
              ≤ 1 / ((Kcut Λ P m : ℝ) * (1 / V ^ 2)) :=
                one_div_le_one_div_of_le hdenpos hden
          _ = V ^ 2 / (Kcut Λ P m : ℝ) := by field_simp
      exact hle.trans h1
    have havg_le : (1 / ((pertOmega m S).card : ℝ)) *
        (∑ ω ∈ pertOmega m S, fejerK (Kcut Λ P m) (pertX m S c ω - t0)) ≤
        V ^ 2 / (Kcut Λ P m : ℝ) := by
      have hpos : 0 < (pertOmega m S).card := Finset.card_pos.mpr (pertOmega_nonempty m S)
      have hcardR : (0 : ℝ) < ((pertOmega m S).card : ℝ) := by exact_mod_cast hpos
      have hsum_le : (∑ ω ∈ pertOmega m S, fejerK (Kcut Λ P m) (pertX m S c ω - t0)) ≤
          ((pertOmega m S).card : ℝ) * (V ^ 2 / (Kcut Λ P m : ℝ)) := by
        calc
          (∑ ω ∈ pertOmega m S, fejerK (Kcut Λ P m) (pertX m S c ω - t0))
              ≤ ∑ _ω ∈ pertOmega m S, (V ^ 2 / (Kcut Λ P m : ℝ)) :=
                Finset.sum_le_sum hbound_each
          _ = ((pertOmega m S).card : ℝ) * (V ^ 2 / (Kcut Λ P m : ℝ)) := by simp
      calc
        (1 / ((pertOmega m S).card : ℝ)) *
            (∑ ω ∈ pertOmega m S, fejerK (Kcut Λ P m) (pertX m S c ω - t0))
            ≤ (1 / ((pertOmega m S).card : ℝ)) *
                (((pertOmega m S).card : ℝ) * (V ^ 2 / (Kcut Λ P m : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = V ^ 2 / (Kcut Λ P m : ℝ) := by field_simp [hcardR.ne']
    linarith [havg, havg_le, hratio]
  obtain ⟨ω, hωmem, hXlo, hXhi⟩ := hgood_exists
  -- construct coefficients
  let a : ℕ → ℕ := fun p =>
    if hp : p ∈ S then c p + (ω ⟨p, hp⟩).1 - (ω ⟨p, hp⟩).2 else 0
  have hcap_le_c : ∀ p ∈ S, (pertCap m p : ℝ) ≤ (c p : ℝ) := by
    intro p hp
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hSpos p hp
    have hpm_ge800 : (800 : ℝ) ≤ (p : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmR]
      have hpp : (P : ℝ) ≤ (p : ℝ) := hPle p hp
      linarith [hPmR, hpp]
    have hfloor : (pertCap m p : ℝ) ≤ (p : ℝ) / (8 * (m : ℝ)) :=
      Nat.floor_le (by positivity)
    have hlow_c : (1 / 4 : ℝ) * ((p : ℝ) / (m' : ℝ)) - 1 ≤ (c p : ℝ) := by
      have hc := abs_le.mp (hcenter p hp)
      have hceq : t0 * ((p : ℝ) / (m' : ℝ)) = t0 * (p : ℝ) / (m' : ℝ) := by ring
      have h1 : t0 * ((p : ℝ) / (m' : ℝ)) - 1 ≤ (c p : ℝ) := by
        rw [hceq]
        linarith [hc.1]
      have h2 : (1 / 4 : ℝ) * ((p : ℝ) / (m' : ℝ)) ≤ t0 * ((p : ℝ) / (m' : ℝ)) := by
        have hpdiv : (0 : ℝ) ≤ (p : ℝ) / (m' : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right ht0_ge hpdiv
      exact (sub_le_sub_right h2 1).trans h1
    have hratio_le : (p : ℝ) / (m : ℝ) ≤ (p : ℝ) / (m' : ℝ) := by
      rw [div_le_div_iff₀ hmR hm'R]
      nlinarith [hm'leR, hpR]
    have hupper_rhs : (p : ℝ) / (8 * (m : ℝ)) ≤ (1 / 4 : ℝ) * ((p : ℝ) / (m' : ℝ)) - 1 := by
      have h1 : (p : ℝ) / (8 * (m : ℝ)) = (1 / 8 : ℝ) * ((p : ℝ) / (m : ℝ)) := by
        field_simp
      have h2 : (1 / 8 : ℝ) * ((p : ℝ) / (m : ℝ)) ≤
          (1 / 4 : ℝ) * ((p : ℝ) / (m : ℝ)) - 1 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left hratio_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      exact (h1.trans_le h2).trans (sub_le_sub_right h3 1)
    exact hfloor.trans (hupper_rhs.trans hlow_c)
  have ha_props : ∀ (p : ℕ) (hp : p ∈ S),
      (a p : ℝ) = (c p : ℝ) + ((ω ⟨p, hp⟩).1 : ℝ) - ((ω ⟨p, hp⟩).2 : ℝ) := by
    intro p hp
    dsimp [a]
    rw [dif_pos hp]
    have hcoordp := hcoord_bound ⟨p, hp⟩ ω hωmem
    have hu2_le_cap : ((ω ⟨p, hp⟩).2 : ℝ) ≤ (pertCap m (p : ℕ) : ℝ) := by
      exact_mod_cast hcoordp.2
    have hle_c : ((ω ⟨p, hp⟩).2 : ℝ) ≤ (c p : ℝ) :=
      hu2_le_cap.trans (hcap_le_c p hp)
    have hle_nat : (ω ⟨p, hp⟩).2 ≤ c p + (ω ⟨p, hp⟩).1 := by
      have h1 : ((ω ⟨p, hp⟩).2 : ℝ) ≤ ((c p + (ω ⟨p, hp⟩).1 : ℕ) : ℝ) := by
        push_cast
        have hu1nn : (0 : ℝ) ≤ ((ω ⟨p, hp⟩).1 : ℝ) := by positivity
        linarith
      exact_mod_cast h1
    rw [Nat.cast_sub hle_nat]
    push_cast
    ring
  have ha_upper : ∀ p ∈ S, (a p : ℝ) ≤ 2 * (p : ℝ) / (m : ℝ) := by
    intro p hp
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hSpos p hp
    have haeq := ha_props p hp
    have hcoordp := hcoord_bound ⟨p, hp⟩ ω hωmem
    have hc_upper : (c p : ℝ) ≤ t0 * (p : ℝ) / (m' : ℝ) + 1 := by
      have hc := abs_le.mp (hcenter p hp)
      linarith [hc.2]
    have hu1_le : ((ω ⟨p, hp⟩).1 : ℝ) ≤ (pertCap m p : ℝ) := by
      exact_mod_cast hcoordp.1
    have hcap_le : (pertCap m p : ℝ) ≤ (p : ℝ) / (8 * (m : ℝ)) :=
      Nat.floor_le (by positivity)
    have hpm_ge800 : (800 : ℝ) ≤ (p : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmR]
      have hpp : (P : ℝ) ≤ (p : ℝ) := hPle p hp
      linarith [hPmR, hpp]
    have h_inv_m' : (1 : ℝ) / (m' : ℝ) ≤ 10 / (9 * (m : ℝ)) := by
      rw [div_le_div_iff₀ hm'R (by positivity)]
      nlinarith [hSclose, hmR]
    have h_t0_ratio : t0 * (p : ℝ) / (m' : ℝ) ≤ (5 / (3 * (m : ℝ))) * (p : ℝ) := by
      have h1 : t0 * ((1 : ℝ) / (m' : ℝ)) ≤ (3 / 2 : ℝ) * (10 / (9 * (m : ℝ))) := by
        have ht0nonneg : (0 : ℝ) ≤ t0 := by linarith
        exact mul_le_mul ht0_le h_inv_m' (by positivity) (by norm_num)
      have h2 : t0 * (p : ℝ) / (m' : ℝ) = (t0 * ((1 : ℝ) / (m' : ℝ))) * (p : ℝ) := by
        field_simp [hm'R.ne']
      rw [h2]
      have hpnonneg : (0 : ℝ) ≤ (p : ℝ) := hpR.le
      calc
        (t0 * ((1 : ℝ) / (m' : ℝ))) * (p : ℝ)
            ≤ ((3 / 2 : ℝ) * (10 / (9 * (m : ℝ)))) * (p : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hpnonneg
        _ = (5 / (3 * (m : ℝ))) * (p : ℝ) := by field_simp; ring
    have hmain : (5 / (3 * (m : ℝ))) * (p : ℝ) + 1 + (p : ℝ) / (8 * (m : ℝ)) ≤
        2 * (p : ℝ) / (m : ℝ) := by
      let r := (p : ℝ) / (m : ℝ)
      have hr : (800 : ℝ) ≤ r := hpm_ge800
      have hrew1 : (5 / (3 * (m : ℝ))) * (p : ℝ) = (5 / 3 : ℝ) * r := by
        dsimp [r]; field_simp
      have hrew2 : (p : ℝ) / (8 * (m : ℝ)) = (1 / 8 : ℝ) * r := by
        dsimp [r]; field_simp
      have hrew3 : 2 * (p : ℝ) / (m : ℝ) = 2 * r := by
        dsimp [r]; field_simp
      rw [hrew1, hrew2, hrew3]
      have h1 : (1 : ℝ) ≤ (5 / 24 : ℝ) * r := by nlinarith
      nlinarith
    have hupper : (a p : ℝ) ≤ 2 * (p : ℝ) / (m : ℝ) := by
      rw [haeq]
      have hu2nn : (0 : ℝ) ≤ ((ω ⟨p, hp⟩).2 : ℝ) := by positivity
      linarith
    exact hupper
  have ha_caps : ∀ p ∈ S, a p ≤ ⌊2 * (p : ℝ) / (m : ℝ)⌋₊ := by
    intro p hp
    apply Nat.le_floor
    exact ha_upper p hp
  have hrecip_eq : recipSumNat S a = pertX m S c ω := by
    dsimp [recipSumNat]
    rw [← Finset.sum_attach S (fun p : ℕ => (a p : ℝ) / (p : ℝ))]
    have hXatt : pertX m S c ω =
        ∑ p ∈ S.attach, ((c (p : ℕ) : ℝ) + ((ω p).1 : ℝ) - ((ω p).2 : ℝ)) /
          ((p : ℕ) : ℝ) := by
      dsimp [pertX]
    rw [hXatt]
    apply Finset.sum_congr rfl
    intro p hp
    have hpS : (p : ℕ) ∈ S := p.2
    have hcast := ha_props (p : ℕ) hpS
    have hcast' : (a (p : ℕ) : ℝ) =
        (c (p : ℕ) : ℝ) + ((ω p).1 : ℝ) - ((ω p).2 : ℝ) := by
      simpa using hcast
    rw [hcast']
  have hneg_eq : (P : ℝ) ^ (-(m : ℝ) / Λ) = 1 / V := by
    dsimp [V]
    rw [show -(m : ℝ) / Λ = -((m : ℝ) / Λ) by ring, Real.rpow_neg hPpos.le, one_div]
  refine ⟨a, ha_caps, ?_, ?_⟩
  · rw [hrecip_eq, hneg_eq]
    exact hXlo
  · rw [hrecip_eq]
    exact hXhi

end

end P312III
