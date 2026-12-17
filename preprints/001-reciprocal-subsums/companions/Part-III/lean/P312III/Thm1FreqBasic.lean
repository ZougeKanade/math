import P312III.Thm1Base
import P312III.InjAverage

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- Average single-prime bound when at most `k` primes are near a multiple. -/
lemma avg_factorSum_sq_le {m H k : ℕ} (hm : 0 < m) (hH : 4 * m ≤ H)
    (hHpos : 0 < H) {E : Finset ℕ} (hprime : ∀ p ∈ E, p.Prime)
    (hNpos : 0 < E.card) (d : ℤ)
    (hcard : (E.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)).card ≤ k) :
    (1 / (E.card : ℝ)) * ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2 ≤
      (k : ℝ) / (E.card : ℝ) + (4 * (m : ℝ) / (H : ℝ)) ^ 2 := by
  classical
  let c : ℝ := (4 * (m : ℝ) / (H : ℝ)) ^ 2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  let near := E.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)
  let far := E.filter fun p => ¬ |(cres p d : ℝ)| ≤ (H : ℝ)
  have hsplit : (∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2) =
      (∑ p ∈ near, ‖factorSum p (pertCap m p + 1) d‖ ^ 2) +
      (∑ p ∈ far, ‖factorSum p (pertCap m p + 1) d‖ ^ 2) := by
    have hpart := Finset.sum_filter_add_sum_filter_not E
      (fun p => |(cres p d : ℝ)| ≤ (H : ℝ))
      (fun p => ‖factorSum p (pertCap m p + 1) d‖ ^ 2)
    simpa [near, far] using hpart.symm
  have hnear : (∑ p ∈ near, ‖factorSum p (pertCap m p + 1) d‖ ^ 2) ≤
      (k : ℝ) := by
    calc
      (∑ p ∈ near, ‖factorSum p (pertCap m p + 1) d‖ ^ 2)
          ≤ ∑ _p ∈ near, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
            have hp0 : 0 < p := (hprime p hpE).pos
            simpa using factorSum_pert_sq_le_one m p hp0 d
      _ = (near.card : ℝ) := by simp
      _ ≤ (k : ℝ) := by
            have hcard' : near.card ≤ k := by simpa [near] using hcard
            exact_mod_cast hcard'
  have hfar : (∑ p ∈ far, ‖factorSum p (pertCap m p + 1) d‖ ^ 2) ≤
      (E.card : ℝ) * c := by
    calc
      (∑ p ∈ far, ‖factorSum p (pertCap m p + 1) d‖ ^ 2)
          ≤ ∑ _p ∈ far, c := by
            apply Finset.sum_le_sum
            intro p hp
            have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
            have hpfar : ¬ |(cres p d : ℝ)| ≤ (H : ℝ) := (Finset.mem_filter.mp hp).2
            have hp0 : 0 < p := (hprime p hpE).pos
            have hdec : (H : ℝ) < |(cres p d : ℝ)| := lt_of_not_ge hpfar
            have hHposR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
            have hrpos : 0 < |(cres p d : ℝ)| := lt_trans hHposR hdec
            have hdne : cres p d ≠ 0 := by
              intro h0
              rw [h0] at hrpos
              simp at hrpos
            have hsq := factorSum_pert_sq_le hm hp0 d hdne
            have hdec' : (H : ℝ) ≤ |((cres p d : ℤ) : ℝ)| := hdec.le
            have hratio : 4 * (m : ℝ) / |((cres p d : ℤ) : ℝ)| ≤
                4 * (m : ℝ) / (H : ℝ) := by
              apply div_le_div_of_nonneg_left (by positivity) hHposR hdec'
            have hratio_nonneg : 0 ≤ 4 * (m : ℝ) / |((cres p d : ℤ) : ℝ)| := by positivity
            have hsq2 := pow_le_pow_left₀ hratio_nonneg hratio 2
            have hsq' : ‖factorSum p (pertCap m p + 1) d‖ ^ 2 ≤
                (4 * (m : ℝ) / |((cres p d : ℤ) : ℝ)|) ^ 2 := by
              simpa using hsq
            exact hsq'.trans hsq2
      _ = (far.card : ℝ) * c := by simp
      _ ≤ (E.card : ℝ) * c := by
            apply mul_le_mul_of_nonneg_right _ hc0
            have hfar_sub : far ⊆ E := Finset.filter_subset _ _
            have h := Finset.card_le_card hfar_sub
            exact_mod_cast h
  have hsum_le : (∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2) ≤
      (k : ℝ) + (E.card : ℝ) * c := by
    rw [hsplit]
    linarith
  have hNnonneg : 0 ≤ (E.card : ℝ) := Nat.cast_nonneg _
  have hNposR : 0 < (E.card : ℝ) := by exact_mod_cast hNpos
  calc
    (1 / (E.card : ℝ)) * ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2
        ≤ (1 / (E.card : ℝ)) * ((k : ℝ) + (E.card : ℝ) * c) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (k : ℝ) / (E.card : ℝ) + c := by field_simp
    _ = (k : ℝ) / (E.card : ℝ) + (4 * (m : ℝ) / (H : ℝ)) ^ 2 := rfl

/-- Injection average of the product of single-prime squared norms. -/
lemma inj_avg_prod_factorSum_le (E : Finset ℕ) {m m' : ℕ}
    (hprime : ∀ p ∈ E, p.Prime) (hNpos : 0 < E.card)
    (h2m : 2 * m' ≤ E.card) (d : ℤ) :
    (1 / ((injSamples E m').card : ℝ)) *
        (∑ f ∈ injSamples E m',
          ∏ i : Fin m', ‖factorSum (f i) (pertCap m (f i) + 1) d‖ ^ 2) ≤
      (2 * ((1 / (E.card : ℝ)) *
        ∑ p ∈ E, ‖factorSum p (pertCap m p + 1) d‖ ^ 2)) ^ m' := by
  have hw : ∀ p ∈ E, 0 ≤ ‖factorSum p (pertCap m p + 1) d‖ ^ 2 :=
    fun p hp => sq_nonneg _
  have h := inj_avg_prod_le E m'
    (fun p => ‖factorSum p (pertCap m p + 1) d‖ ^ 2) hw hNpos h2m
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

lemma psi_image_eq_prod {m m' : ℕ} {E : Finset ℕ} {f : Fin m' → ℕ}
    (hf : f ∈ injSamples E m') (d : ℤ) :
    psi m (Finset.univ.image f) d =
      ∏ i : Fin m', ‖factorSum (f i) (pertCap m (f i) + 1) d‖ ^ 2 := by
  unfold psi
  have hinj : Function.Injective f := (mem_injSamples_iff.mp hf).2
  rw [Finset.prod_image]
  intro a ha b hb hab
  exact hinj hab

/-- Every nonzero integer of size at most `B` has at most `hc` distinct prime
divisors from `E`, when all primes of `E` are at least `P` and `B ≤ exp(hc log P)`. -/
lemma prime_divisor_card_le {E : Finset ℕ} {P : ℕ} (hP2 : 2 ≤ P)
    (hprime : ∀ p ∈ E, p.Prime) (hPle : ∀ p ∈ E, P ≤ p)
    {n : ℤ} (hn : n ≠ 0) {B : ℝ} {hc : ℕ}
    (hnB : |(n : ℝ)| ≤ B)
    (hBP : B ≤ Real.exp ((hc : ℝ) * Real.log (P : ℝ))) :
    (E.filter fun (p : ℕ) => (p : ℤ) ∣ n).card ≤ hc := by
  classical
  have hPPos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  let q : ℕ := n.natAbs
  have hqpos : 0 < q := Int.natAbs_pos.mpr hn
  have hqR : (q : ℝ) = |(n : ℝ)| := by
    dsimp [q]
    have hqZ : ((n.natAbs : ℕ) : ℤ) = |n| := by
      simpa using (Int.natCast_natAbs n)
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hqZ
    simpa [Int.cast_abs] using hcast
  have hqu : (q : ℝ) ≤ Real.exp ((hc : ℝ) * Real.log (P : ℝ)) := by
    rw [hqR]
    exact hnB.trans hBP
  let s : Finset ℕ := E.filter fun p => (p : ℤ) ∣ n
  have hs : ∀ p ∈ s, p.Prime ∧ p ∣ q := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hdvdq : p ∣ q := by
      have hcast : ((p : ℕ) : ℤ) ∣ n := hp'.2
      have hnat := Int.natCast_dvd.mp hcast
      simpa [q] using hnat
    exact ⟨hprime p hp'.1, hdvdq⟩
  have hlogPpos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < P by omega))
  have hcard : (s.card : ℝ) ≤ ((hc : ℝ) * Real.log (P : ℝ)) / Real.log (P : ℝ) := by
    apply P312.large_prime_divisors (q := q) (u := (hc : ℝ) * Real.log (P : ℝ))
      (y := Real.log (P : ℝ)) hqpos hqu hlogPpos s
    intro p hp
    rcases hs p hp with ⟨hpp, hpd⟩
    refine ⟨hpp, hpd, ?_⟩
    have hpP : P ≤ p := hPle p (Finset.mem_filter.mp hp).1
    have hpP' : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP
    simpa [Real.exp_log hPPos] using hpP'
  have hratio : ((hc : ℝ) * Real.log (P : ℝ)) / Real.log (P : ℝ) = hc := by
    field_simp [hlogPpos.ne']
  have hcard' : (s.card : ℝ) ≤ (hc : ℝ) := by simpa [hratio] using hcard
  exact_mod_cast hcard'

/-- For a fixed `k`-element sample `S`, the number of frequencies `d ∈ [0,U]`
near multiples of at least `k` primes of `S` is at most
`|S|^k (2H+1)^k`, provided `U < P^k`. -/
lemma large_freq_count_le {S : Finset ℕ} {P U H k : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hP2 : 2 ≤ P) (hPle : ∀ p ∈ S, P ≤ p)
    (hprod : U < P ^ k) :
    ((Finset.Icc (0 : ℤ) (U : ℤ)).filter fun d =>
        k ≤ (S.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)).card).card
      ≤ S.card ^ k * (2 * H + 1) ^ k := by
  classical
  let Bad : Finset ℤ := (Finset.Icc (0 : ℤ) (U : ℤ)).filter fun d =>
    k ≤ (S.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)).card
  let Wset : Finset (Finset ℕ) := S.powersetCard k
  let X : Finset ℕ → Finset ℤ := fun W =>
    (Finset.Icc (0 : ℤ) (U : ℤ)).filter fun d =>
      ∀ p ∈ W, |(cres p d : ℝ)| ≤ (H : ℝ)
  have hcover : Bad ⊆ Wset.biUnion X := by
    intro d hd
    have hd' := Finset.mem_filter.mp hd
    have hnear : k ≤ (S.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)).card := hd'.2
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hnear
    have hWmem : W ∈ Wset := by
      change W ∈ S.powersetCard k
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.Subset.trans hWsub (Finset.filter_subset _ _), hWcard⟩
    refine Finset.mem_biUnion.mpr ⟨W, hWmem, ?_⟩
    change d ∈ (Finset.Icc (0 : ℤ) (U : ℤ)).filter
      (fun d => ∀ p ∈ W, |(cres p d : ℝ)| ≤ (H : ℝ))
    rw [Finset.mem_filter]
    refine ⟨hd'.1, ?_⟩
    intro p hpW
    exact (Finset.mem_filter.mp (hWsub hpW)).2
  have hXcard : ∀ W ∈ Wset, (X W).card ≤ (2 * H + 1) ^ k := by
    intro W hW
    have hWmem := (Finset.mem_powersetCard.mp hW)
    have hWsub : W ⊆ S := hWmem.1
    have hWk : W.card = k := hWmem.2
    let Y : Finset (W → ℤ) :=
      Fintype.piFinset fun _ : W =>
        Finset.Icc (-((H : ℕ) : ℤ)) ((H : ℕ) : ℤ)
    let res : ℤ → (W → ℤ) := fun d p => cres (p : ℕ) d
    have hres_mem : ∀ d ∈ X W, res d ∈ Y := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      change res d ∈ Fintype.piFinset
        (fun _ : W => Finset.Icc (-((H : ℕ) : ℤ)) ((H : ℕ) : ℤ))
      rw [Fintype.mem_piFinset]
      intro p
      have hpW : (p : ℕ) ∈ W := p.2
      have hpclose : |(cres (p : ℕ) d : ℝ)| ≤ (H : ℝ) := hd'.2 p hpW
      have hpabs : |cres (p : ℕ) d| ≤ (H : ℤ) := by
        have hreal_abs : ((|cres (p : ℕ) d| : ℤ) : ℝ) ≤ (H : ℝ) := by
          simpa [Int.cast_abs] using hpclose
        exact_mod_cast hreal_abs
      rw [Finset.mem_Icc]
      exact abs_le.mp hpabs
    have hres_inj : Set.InjOn res (X W : Set ℤ) := by
      intro d1 hd1 d2 hd2 heq
      by_contra hne
      have hd1' := Finset.mem_filter.mp hd1
      have hd2' := Finset.mem_filter.mp hd2
      have hd1Icc := Finset.mem_Icc.mp hd1'.1
      have hd2Icc := Finset.mem_Icc.mp hd2'.1
      let z : ℤ := d1 - d2
      have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
      let q : ℕ := z.natAbs
      have hqpos : 0 < q := Int.natAbs_pos.mpr hz_ne
      have hdvd : ∀ p ∈ W, p ∣ q := by
        intro p hpW
        have hpS : p ∈ S := hWsub hpW
        have hpprime : p.Prime := hprime p hpS
        have hres_eq : cres p d1 = cres p d2 := by
          have h := congrFun heq ⟨p, hpW⟩
          simpa [res] using h
        have hdvdZ : (p : ℤ) ∣ z := by
          have h1 := cres_dvd p d1
          have h2 := cres_dvd p d2
          have hsub : (p : ℤ) ∣ d1 - cres p d1 - (d2 - cres p d2) := dvd_sub h1 h2
          have hz_eq : d1 - cres p d1 - (d2 - cres p d2) = z := by
            dsimp [z]
            rw [hres_eq]
            ring
          rwa [hz_eq] at hsub
        exact Int.natCast_dvd.mp (by simpa [q] using hdvdZ)
      have hproddvd : (∏ p ∈ W, p) ∣ q := by
        apply Finset.prod_primes_dvd q
        · intro p hpW
          exact (hprime p (hWsub hpW)).prime
        · intro p hpW
          exact hdvd p hpW
      have hprodpos : 0 < ∏ p ∈ W, p := by
        apply Finset.prod_pos
        intro p hpW
        exact (hprime p (hWsub hpW)).pos
      have hle : (∏ p ∈ W, p) ≤ q := Nat.le_of_dvd hqpos hproddvd
      have hprodP : P ^ k ≤ ∏ p ∈ W, p := by
        rw [← hWk]
        calc
          P ^ W.card = ∏ _p ∈ W, P := by simp
          _ ≤ ∏ p ∈ W, p := by
                apply Finset.prod_le_prod
                intro p hpW
                exact hPle p (hWsub hpW)
      have hqle : q ≤ U := by
        have hqabs : (q : ℤ) = |z| := by
          dsimp [q]
          exact Int.natCast_natAbs z
        have hzabs : |z| ≤ (U : ℤ) := by
          dsimp [z]
          rw [abs_le]
          constructor <;> omega
        omega
      omega
    have hcard_image : (X W).card = ((X W).image res).card := by
      rw [Finset.card_image_of_injOn hres_inj]
    have himage_le : ((X W).image res).card ≤ Y.card := by
      apply Finset.card_le_card
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨d, hd, rfl⟩ := hv
      exact hres_mem d hd
    have hYcard : Y.card = (2 * H + 1) ^ k := by
      dsimp [Y]
      rw [Fintype.card_piFinset]
      have hIcc : (Finset.Icc (-((H : ℕ) : ℤ)) ((H : ℕ) : ℤ)).card = 2 * H + 1 := by
        rw [Int.card_Icc]
        omega
      calc
        (∏ _i : W, (Finset.Icc (-((H : ℕ) : ℤ)) ((H : ℕ) : ℤ)).card)
            = ∏ _i : W, (2 * H + 1) := by
              apply Finset.prod_congr rfl
              intro i hi
              exact hIcc
        _ = (2 * H + 1) ^ W.card := by simp
        _ = (2 * H + 1) ^ k := by rw [hWk]
    calc
      (X W).card = ((X W).image res).card := hcard_image
      _ ≤ Y.card := himage_le
      _ ≤ (2 * H + 1) ^ k := by rw [hYcard]
  have hBad_le_union : Bad.card ≤
      ∑ W ∈ Wset, (X W).card := by
    calc
      Bad.card ≤ (Wset.biUnion X).card := Finset.card_le_card hcover
      _ ≤ ∑ W ∈ Wset, (X W).card := Finset.card_biUnion_le
  have hsum_le : (∑ W ∈ Wset, (X W).card) ≤ Wset.card * (2 * H + 1) ^ k := by
    calc
      (∑ W ∈ Wset, (X W).card) ≤ ∑ _W ∈ Wset, (2 * H + 1) ^ k := by
        apply Finset.sum_le_sum
        intro W hW
        exact hXcard W hW
      _ = Wset.card * (2 * H + 1) ^ k := by simp
  have hWsetcard : Wset.card = S.card.choose k := by
    change (S.powersetCard k).card = S.card.choose k
    rw [Finset.card_powersetCard]
  have hchoose : S.card.choose k ≤ S.card ^ k := Nat.choose_le_pow S.card k
  calc
    ((Finset.Icc (0 : ℤ) (U : ℤ)).filter fun d =>
        k ≤ (S.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)).card).card
        = Bad.card := rfl
    _ ≤ ∑ W ∈ Wset, (X W).card := hBad_le_union
    _ ≤ Wset.card * (2 * H + 1) ^ k := hsum_le
    _ = S.card.choose k * (2 * H + 1) ^ k := by rw [hWsetcard]
    _ ≤ S.card ^ k * (2 * H + 1) ^ k := by
          apply Nat.mul_le_mul_right
          exact hchoose

end

end P312III