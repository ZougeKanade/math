import P312III.Thm1Fejer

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

lemma mem_orderings_iff {E : Finset ℕ} {l : List ℕ} :
    l ∈ orderings E ↔ l.Nodup ∧ l.toFinset = E := by
  classical
  let base := E.sort (· ≤ ·)
  have hbase_nodup : base.Nodup := Finset.sort_nodup E (· ≤ ·)
  have hbase_to : base.toFinset = E := Finset.sort_toFinset E (· ≤ ·)
  have hperm_nodup : base.permutations.Nodup := List.nodup_permutations base hbase_nodup
  open scoped List in
  constructor
  · intro hl
    have hmem : l ∈ base.permutations := by
      have : l ∈ base.permutations.toFinset := hl
      simpa using this
    have hperm : l ~ base := (List.mem_permutations).mp hmem
    refine ⟨hperm.nodup_iff.mpr hbase_nodup, ?_⟩
    have hto : l.toFinset = base.toFinset := by
      exact List.toFinset_eq_of_perm _ _ hperm
    rw [hto, hbase_to]
  · rintro ⟨hnodup, hto⟩
    have hperm : l ~ base := by
      apply List.perm_of_nodup_nodup_toFinset_eq hnodup hbase_nodup
      rw [hto, hbase_to]
    have hmem : l ∈ base.permutations := (List.mem_permutations).mpr hperm
    have : l ∈ base.permutations.toFinset := by simpa using hmem
    exact this

lemma length_eq_of_mem_orderings {E : Finset ℕ} {l : List ℕ}
    (hl : l ∈ orderings E) : l.length = E.card := by
  have h := (mem_orderings_iff.mp hl)
  rw [← h.2, List.toFinset_card_of_nodup h.1]

lemma orderings_card (E : Finset ℕ) :
    (orderings E).card = E.card.factorial := by
  classical
  let base := E.sort (· ≤ ·)
  have hbase_nodup : base.Nodup := Finset.sort_nodup E (· ≤ ·)
  have hnodup : base.permutations.Nodup := List.nodup_permutations base hbase_nodup
  have hcard : (orderings E).card = base.permutations.length := by
    unfold orderings
    exact List.toFinset_card_of_nodup hnodup
  rw [hcard, List.length_permutations, Finset.length_sort]

lemma orderings_nonempty {E : Finset ℕ} (hE : 0 < E.card) : (orderings E).Nonempty := by
  have hcard : 0 < (orderings E).card := by
    rw [orderings_card]
    exact Nat.factorial_pos _
  exact Finset.card_pos.mp hcard

/-- List of an `N`-tuple. -/
def tupleList (N : ℕ) (f : Fin N → ℕ) : List ℕ := List.ofFn f

lemma tupleList_injective (N : ℕ) : Function.Injective (tupleList N) :=
  List.ofFn_injective

lemma toFinset_tupleList {N : ℕ} {f : Fin N → ℕ} :
    (tupleList N f).toFinset = Finset.univ.image f := by
  ext a
  simp [tupleList, List.mem_ofFn']

lemma tupleList_mem_orderings {E : Finset ℕ} {N : ℕ} (hN : E.card = N)
    {f : Fin N → ℕ} (hf : f ∈ injSamples E N) :
    tupleList N f ∈ orderings E := by
  rw [mem_orderings_iff]
  have hmem := mem_injSamples_iff.mp hf
  have hinj : Function.Injective f := hmem.2
  refine ⟨List.nodup_ofFn.mpr hinj, ?_⟩
  rw [toFinset_tupleList]
  have hsub : Finset.univ.image f ⊆ E := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hmem.1 i
  apply Finset.eq_of_subset_of_card_le hsub
  have hcard_image : (Finset.univ.image f).card = N := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  rw [hcard_image, hN]

/-- The inverse direction: an ordering of `E` yields an injective `N`-tuple. -/
lemma exists_tuple_of_mem_orderings {E : Finset ℕ} {N : ℕ} (hN : E.card = N)
    {l : List ℕ} (hl : l ∈ orderings E) :
    ∃ f ∈ injSamples E N, tupleList N f = l := by
  classical
  have hlen : l.length = N := by
    rw [length_eq_of_mem_orderings hl, hN]
  let f : Fin N → ℕ := fun i => l.get ⟨i.1, by rw [hlen]; exact i.2⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hl_nodup := (mem_orderings_iff.mp hl).1
    have hidx : (⟨i.1, by rw [hlen]; exact i.2⟩ : Fin l.length) =
        ⟨j.1, by rw [hlen]; exact j.2⟩ := by
      apply hl_nodup.get_inj_iff.mp
      exact hij
    exact Fin.ext (congrArg (fun k : Fin l.length => k.1) hidx)
  have hf_mem : f ∈ injSamples E N := by
    rw [mem_injSamples_iff]
    refine ⟨?_, hf_inj⟩
    intro i
    have hto : l.toFinset = E := (mem_orderings_iff.mp hl).2
    have : f i ∈ l.toFinset := by
      dsimp [f]
      have hget : ∀ (k : Fin l.length), l.get k ∈ l.toFinset := by
        intro k
        exact List.mem_toFinset.mpr (List.get_mem l k)
      exact hget _
    rwa [hto] at this
  refine ⟨f, hf_mem, ?_⟩
  dsimp [tupleList]
  rw [List.ofFn_congr (m := N) (n := l.length) hlen.symm f]
  have hfun : (fun i : Fin l.length => f (Fin.cast hlen i)) = l.get := by
    funext i
    apply congrArg l.get
    apply Fin.ext
    rfl
  rw [hfun, List.ofFn_get]

lemma card_powersetCard_containing {E R : Finset ℕ} {T m' : ℕ}
    (hRsub : R ⊆ E) (hRcard : R.card = m') (hm'T : m' ≤ T) (hTE : T ≤ E.card) :
    ((E.powersetCard T).filter fun E0 => R ⊆ E0).card =
      (E.card - m').choose (T - m') := by
  classical
  have hcard_sdiff : (E \ R).card = E.card - m' := by
    rw [Finset.card_sdiff_of_subset hRsub, hRcard]
  have hbij : ((E.powersetCard T).filter fun E0 => R ⊆ E0).card =
      ((E \ R).powersetCard (T - m')).card := by
    refine Finset.card_bij (fun E0 _ => E0 \ R) ?_ ?_ ?_
    · intro E0 hE0
      have hE0' := Finset.mem_filter.mp hE0
      have hPow := Finset.mem_powersetCard.mp hE0'.1
      obtain ⟨hsubE, hcardT⟩ := hPow
      have hRsubE0 := hE0'.2
      rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        have hx' := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hsubE hx'.1, hx'.2⟩
      · rw [Finset.card_sdiff_of_subset hRsubE0, hcardT, hRcard]
    · intro E0 h0 E1 h1 heq
      have h0' := Finset.mem_filter.mp h0
      have h1' := Finset.mem_filter.mp h1
      ext x
      by_cases hxR : x ∈ R
      · have hx0 : x ∈ E0 := h0'.2 hxR
        have hx1 : x ∈ E1 := h1'.2 hxR
        simp [hx0, hx1]
      · have hx0 : x ∈ E0 ↔ x ∈ E0 \ R := by
          rw [Finset.mem_sdiff]
          constructor
          · intro hx; exact ⟨hx, hxR⟩
          · intro hx; exact hx.1
        have hx1 : x ∈ E1 ↔ x ∈ E1 \ R := by
          rw [Finset.mem_sdiff]
          constructor
          · intro hx; exact ⟨hx, hxR⟩
          · intro hx; exact hx.1
        rw [hx0, hx1, heq]
    · intro X hX
      rw [Finset.mem_powersetCard] at hX
      obtain ⟨hXsub, hXcard⟩ := hX
      refine ⟨R ∪ X, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, Finset.subset_union_left⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact hRsub h
          · exact (Finset.mem_sdiff.mp (hXsub h)).1
        · rw [Finset.card_union_of_disjoint]
          · rw [hRcard, hXcard]
            omega
          · rw [Finset.disjoint_left]
            intro x hxR hxX
            exact (Finset.mem_sdiff.mp (hXsub hxX)).2 hxR
      · ext x
        constructor
        · intro h
          have h' := Finset.mem_sdiff.mp h
          rcases Finset.mem_union.mp h'.1 with hxR | hxX
          · exact absurd hxR h'.2
          · exact hxX
        · intro hxX
          have hxnotR : x ∉ R := by
            intro hxR
            exact (Finset.mem_sdiff.mp (hXsub hxX)).2 hxR
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right R hxX, hxnotR⟩
  rw [hbij, Finset.card_powersetCard, hcard_sdiff]

lemma sum_powerset_injSamples_swap {E : Finset ℕ} {T m' : ℕ}
    (hm'T : m' ≤ T) (hTE : T ≤ E.card) (F : (Fin m' → ℕ) → ℝ) :
    (∑ E0 ∈ E.powersetCard T, ∑ f ∈ injSamples E0 m', F f) =
      ∑ f ∈ injSamples E m',
        ((E.card - m').choose (T - m') : ℝ) * F f := by
  classical
  let Pow := E.powersetCard T
  have hinner : ∀ E0 ∈ Pow,
      (∑ f ∈ injSamples E0 m', F f) =
        ∑ f ∈ injSamples E m',
          (if (Finset.univ.image f ⊆ E0) then F f else 0) := by
    intro E0 hE0
    have hE0sub : E0 ⊆ E := (Finset.mem_powersetCard.mp hE0).1
    have hset : injSamples E0 m' =
        (injSamples E m').filter (fun f => Finset.univ.image f ⊆ E0) := by
      ext f
      constructor
      · intro hf
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [mem_injSamples_iff] at hf ⊢
          refine ⟨fun i => hE0sub (hf.1 i), hf.2⟩
        · intro a ha
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          exact (mem_injSamples_iff.mp hf).1 i
      · intro hf
        rw [Finset.mem_filter] at hf
        rw [mem_injSamples_iff] at hf ⊢
        refine ⟨?_, hf.1.2⟩
        intro i
        have hmem : f i ∈ Finset.univ.image f :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        exact hf.2 hmem
    rw [hset, Finset.sum_filter]
  calc
    (∑ E0 ∈ E.powersetCard T, ∑ f ∈ injSamples E0 m', F f)
        = ∑ E0 ∈ Pow, ∑ f ∈ injSamples E m',
            (if (Finset.univ.image f ⊆ E0) then F f else 0) :=
          Finset.sum_congr rfl hinner
    _ = ∑ f ∈ injSamples E m', ∑ E0 ∈ Pow,
            (if (Finset.univ.image f ⊆ E0) then F f else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ f ∈ injSamples E m',
          ((E.card - m').choose (T - m') : ℝ) * F f := by
          apply Finset.sum_congr rfl
          intro f hf
          have hf_mem := mem_injSamples_iff.mp hf
          have hRsub : Finset.univ.image f ⊆ E := by
            intro a ha
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
            exact hf_mem.1 i
          have hRcard : (Finset.univ.image f).card = m' := by
            rw [Finset.card_image_of_injective _ hf_mem.2]
            simp
          have hfilter : Pow.filter (fun E0 => Finset.univ.image f ⊆ E0) =
              (E.powersetCard T).filter (fun E0 => Finset.univ.image f ⊆ E0) := rfl
          have hcard := card_powersetCard_containing hRsub hRcard hm'T hTE
          calc
            (∑ E0 ∈ Pow, if (Finset.univ.image f ⊆ E0) then F f else 0)
                = (∑ E0 ∈ Pow.filter (fun E0 => Finset.univ.image f ⊆ E0), F f) := by
                  rw [Finset.sum_filter]
            _ = ((Pow.filter (fun E0 => Finset.univ.image f ⊆ E0)).card : ℝ) * F f := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((E.card - m').choose (T - m') : ℝ) * F f := by
                  rw [hfilter, hcard]

lemma choose_descFactorial_identity {N T m' : ℕ} (hm'T : m' ≤ T) (hTE : T ≤ N) :
    N.choose T * T.descFactorial m' =
      (N - m').choose (T - m') * N.descFactorial m' := by
  rw [Nat.descFactorial_eq_factorial_mul_choose T m',
    Nat.descFactorial_eq_factorial_mul_choose N m']
  have hmul := Nat.choose_mul (n := N) (k := T) (s := m') hm'T
  calc
    N.choose T * (Nat.factorial m' * T.choose m')
        = Nat.factorial m' * (N.choose T * T.choose m') := by ring
    _ = Nat.factorial m' * (N.choose m' * (N - m').choose (T - m')) := by rw [hmul]
    _ = (N - m').choose (T - m') * (Nat.factorial m' * N.choose m') := by ring

lemma count_containing_choose_identity {N T m' : ℕ} (hm'T : m' ≤ T) (hTE : T ≤ N) :
    ((N.choose T : ℕ) * (T.descFactorial m') : ℝ) =
      (((N - m').choose (T - m') : ℕ) : ℝ) * (N.descFactorial m' : ℝ) := by
  exact_mod_cast choose_descFactorial_identity hm'T hTE

lemma avg_freqSum_full_le {C0 Λ : ℝ} {m P T m' : ℕ} {E : Finset ℕ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m)
    (hmC : (2 ^ (100 : ℕ) * C0 ^ 2 : ℝ) ≤ (m : ℝ))
    (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E, p.Prime) (hPle : ∀ p ∈ E, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E.card : ℝ))
    (hTge : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (T : ℝ))
    (hTle : (T : ℝ) ≤ 2 * (m : ℝ) ^ 2) (hTN : T ≤ E.card)
    (h2m : 2 * m' ≤ T) (hmlo : (3 / 4 : ℝ) * (m : ℝ) ≤ (m' : ℝ))
    (hm'le : m' ≤ m)
    (hcardD : ∀ E0 : Finset ℕ, (∀ p ∈ E0, p.Prime) →
      (∀ p ∈ E0, P ≤ p) →
      (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ) →
      ∀ j, j ≤ P312III.j0 m →
        ((smallD Λ m P j E0).card : ℝ) ≤
          Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ)))) :
    (1 / ((injSamples E m').card : ℝ)) *
      (∑ f ∈ injSamples E m',
        ∑ d ∈ freqRange m (Kcut Λ P m), psi m (Finset.univ.image f) d)
      ≤ Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
  classical
  let val : (Fin m' → ℕ) → ℝ := fun f =>
    ∑ d ∈ freqRange m (Kcut Λ P m), psi m (Finset.univ.image f) d
  have hE0bound : ∀ E0 ∈ E.powersetCard T,
      (∑ f ∈ injSamples E0 m', val f) ≤
        (T.descFactorial m' : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
    intro E0 hE0
    have hE0p := Finset.mem_powersetCard.mp hE0
    have hE0sub : E0 ⊆ E := hE0p.1
    have hE0card : E0.card = T := hE0p.2
    have hprime0 : ∀ p ∈ E0, p.Prime := fun p hp => hprime p (hE0sub hp)
    have hPle0 : ∀ p ∈ E0, P ≤ p := fun p hp => hPle p (hE0sub hp)
    have hNbig0 : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ) := by
      rw [hE0card]; exact hTge
    have hT0 : (E0.card : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      rw [hE0card]; exact hTle
    have hcardD0 : ∀ j, j ≤ P312III.j0 m →
        ((smallD Λ m P j E0).card : ℝ) ≤
          Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ))) :=
      hcardD E0 hprime0 hPle0 hNbig0
    have h2m0 : 2 * m' ≤ E0.card := by rw [hE0card]; exact h2m
    have he := expected_freqSum_le (C0 := C0) (Λ := Λ) (m := m) (P := P)
      (m' := m') (E0 := E0) hC0 hΛ hmΛ hm hmC hPbig hprime0 hPle0 hNbig0
      hT0 h2m0 hmlo hm'le hcardD0
    have hpos : (0 : ℝ) < (T.descFactorial m' : ℝ) := by
      have hposN : 0 < T.descFactorial m' := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        have hm'T : m' ≤ T := by omega
        exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos hm'T)
      exact_mod_cast hposN
    have hcard_eq : ((injSamples E0 m').card : ℝ) = (T.descFactorial m' : ℝ) := by
      rw [injSamples_card, hE0card]
    rw [hcard_eq] at he
    calc
      (∑ f ∈ injSamples E0 m', val f)
          = (1 / (T.descFactorial m' : ℝ))⁻¹ *
              ((1 / (T.descFactorial m' : ℝ)) * ∑ f ∈ injSamples E0 m', val f) := by
            field_simp [hpos.ne']
      _ ≤ (1 / (T.descFactorial m' : ℝ))⁻¹ *
            Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
            apply mul_le_mul_of_nonneg_left he (by positivity)
      _ = (T.descFactorial m' : ℝ) *
            Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
            field_simp [hpos.ne']
  have hsum_bound :
      (∑ E0 ∈ E.powersetCard T, ∑ f ∈ injSamples E0 m', val f) ≤
        ((E.card.choose T : ℕ) : ℝ) * ((T.descFactorial m' : ℝ) *
          Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) := by
    calc
      (∑ E0 ∈ E.powersetCard T, ∑ f ∈ injSamples E0 m', val f)
          ≤ ∑ _E0 ∈ E.powersetCard T,
              ((T.descFactorial m' : ℝ) *
                Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) :=
            Finset.sum_le_sum hE0bound
      _ = ((E.powersetCard T).card : ℝ) * ((T.descFactorial m' : ℝ) *
            Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) := by simp
      _ = ((E.card.choose T : ℕ) : ℝ) * ((T.descFactorial m' : ℝ) *
            Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) := by
            rw [Finset.card_powersetCard]
  have hswap := sum_powerset_injSamples_swap (E := E) (T := T) (m' := m')
    (by omega) hTN val
  have hm'T : m' ≤ T := by omega
  have hCpos : (0 : ℝ) < (((E.card - m').choose (T - m') : ℕ) : ℝ) := by
    have hle : T - m' ≤ E.card - m' := by omega
    exact_mod_cast (Nat.choose_pos hle)
  have hdesc_pos : (0 : ℝ) < (E.card.descFactorial m' : ℝ) := by
    have hle : m' ≤ E.card := by omega
    have hposN : 0 < E.card.descFactorial m' := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos hle)
    exact_mod_cast hposN
  have hmain := hsum_bound
  rw [hswap] at hmain
  -- hmain: Cnm * Sum ≤ C_ET * (descT * exp)
  have hexp_pos : 0 ≤ Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := Real.exp_nonneg _
  have hRHS : ((E.card.choose T : ℕ) : ℝ) * ((T.descFactorial m' : ℝ) *
        Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) =
      ((((E.card - m').choose (T - m') : ℕ) : ℝ) *
        (E.card.descFactorial m' : ℝ)) *
        Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
    rw [← count_containing_choose_identity hm'T hTN]
    ring
  rw [hRHS] at hmain
  have hsum_le : (∑ f ∈ injSamples E m', val f) ≤
      (E.card.descFactorial m' : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
    let Cnm : ℝ := (((E.card - m').choose (T - m') : ℕ) : ℝ)
    have hCnmpos : (0 : ℝ) < Cnm := by dsimp [Cnm]; exact hCpos
    have hmain' : Cnm * (∑ f ∈ injSamples E m', val f) ≤
        (Cnm * (E.card.descFactorial m' : ℝ)) *
          Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
      rw [Finset.mul_sum]
      simpa [Cnm] using hmain
    calc
      (∑ f ∈ injSamples E m', val f)
          = (1 / Cnm) * (Cnm * (∑ f ∈ injSamples E m', val f)) := by
            field_simp [hCnmpos.ne']
      _ ≤ (1 / Cnm) * ((Cnm * (E.card.descFactorial m' : ℝ)) *
            Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hmain' (by positivity)
      _ = (E.card.descFactorial m' : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
            field_simp [hCnmpos.ne']
  have hcard_eq : ((injSamples E m').card : ℝ) = (E.card.descFactorial m' : ℝ) := by
    rw [injSamples_card]
  rw [hcard_eq]
  calc
    (1 / (E.card.descFactorial m' : ℝ)) *
        (∑ f ∈ injSamples E m', val f)
        ≤ (1 / (E.card.descFactorial m' : ℝ)) *
            ((E.card.descFactorial m' : ℝ) *
              Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
          field_simp [hdesc_pos.ne']

/-- Restriction of an `N`-tuple to an indexed subset of positions. -/
def resAt {N m' : ℕ} (e : Fin m' → Fin N) (t : Fin N → ℕ) : Fin m' → ℕ :=
  fun i => t (e i)

lemma fiber_resAt_card_le {E : Finset ℕ} {N m' : ℕ} (hEN : E.card = N)
    (e : Fin m' → Fin N) (he : Function.Injective e)
    {f : Fin m' → ℕ} (hf : f ∈ injSamples E m') :
    ((injSamples E N).filter (fun t => resAt e t = f)).card ≤ (N - m').factorial := by
  classical
  have hfmem := mem_injSamples_iff.mp hf
  have hm'N : m' ≤ N := by
    have := Fintype.card_le_of_injective e he
    simpa using this
  let Rng : Finset ℕ := Finset.univ.image f
  have hRng_sub : Rng ⊆ E := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hfmem.1 i
  have hRng_card : Rng.card = m' := by
    rw [Finset.card_image_of_injective _ hfmem.2]
    simp
  let E' : Finset ℕ := E \ Rng
  have hE'_card : E'.card = N - m' := by
    dsimp [E']
    rw [Finset.card_sdiff_of_subset hRng_sub, hEN, hRng_card]
  let C : Finset (Fin N) := Finset.univ \ Finset.univ.image e
  have hC_card : C.card = N - m' := by
    have himg_sub : Finset.univ.image e ⊆ (Finset.univ : Finset (Fin N)) :=
      Finset.subset_univ _
    have himg_card : (Finset.univ.image e).card = m' := by
      rw [Finset.card_image_of_injective _ he]
      simp
    dsimp [C]
    rw [Finset.card_sdiff_of_subset himg_sub, himg_card]
    simp
  let Fiber := (injSamples E N).filter (fun t => resAt e t = f)
  let ψ : {t : Fin N → ℕ // t ∈ Fiber} → ({x : Fin N // x ∈ C} ↪ {y : ℕ // y ∈ E'}) := fun t =>
    { toFun := fun x => by
        refine ⟨t.1 x.1, ?_⟩
        have htmem := mem_injSamples_iff.mp (Finset.mem_filter.mp t.2).1
        have ht_eq : resAt e t.1 = f := (Finset.mem_filter.mp t.2).2
        dsimp [E']
        rw [Finset.mem_sdiff]
        refine ⟨htmem.1 x.1, ?_⟩
        intro hxRng
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxRng
        have hxC : x.1 ∉ Finset.univ.image e := by
          have hxm := Finset.mem_sdiff.mp x.2
          exact hxm.2
        apply hxC
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        have hres := congrFun ht_eq i
        change t.1 (e i) = f i at hres
        exact htmem.2 (hres.trans hi)
      inj' := by
        intro x x' hxx
        have htmem := mem_injSamples_iff.mp (Finset.mem_filter.mp t.2).1
        have hval : t.1 x.1 = t.1 x'.1 := by
          have := congrArg Subtype.val hxx
          exact this
        exact Subtype.ext (htmem.2 hval) }
  have hψ_inj : Function.Injective ψ := by
    intro t t' htt'
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ C
    · have hval : t.1 p = t'.1 p := by
        have := congrFun (congrArg (fun emb => emb.toFun) htt') ⟨p, hp⟩
        exact congrArg Subtype.val this
      exact hval
    · have hp_img : p ∈ Finset.univ.image e := by
        by_contra h
        apply hp
        dsimp [C]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, h⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp_img
      have ht_eq : resAt e t.1 = f := (Finset.mem_filter.mp t.2).2
      have ht'_eq : resAt e t'.1 = f := (Finset.mem_filter.mp t'.2).2
      have h1 : t.1 (e i) = f i := congrFun ht_eq i
      have h2 : t'.1 (e i) = f i := congrFun ht'_eq i
      exact h1.trans h2.symm
  have hcard_fiber : Fintype.card {t : Fin N → ℕ // t ∈ Fiber} = Fiber.card := by
    simpa using (Fintype.card_coe Fiber)
  have hcard_le : Fintype.card {t : Fin N → ℕ // t ∈ Fiber} ≤
      Fintype.card ({x : Fin N // x ∈ C} ↪ {y : ℕ // y ∈ E'}) :=
    Fintype.card_le_of_injective ψ hψ_inj
  have hcard_target : Fintype.card ({x : Fin N // x ∈ C} ↪ {y : ℕ // y ∈ E'}) =
      (N - m').factorial := by
    have h1 := Fintype.card_embedding_eq (α := {x : Fin N // x ∈ C})
      (β := {y : ℕ // y ∈ E'})
    have hcardC : Fintype.card {x : Fin N // x ∈ C} = N - m' := by
      rw [Fintype.card_coe, hC_card]
    have hcardE : Fintype.card {y : ℕ // y ∈ E'} = N - m' := by
      rw [Fintype.card_coe, hE'_card]
    rw [h1, hcardC, hcardE, Nat.descFactorial_self]
  rw [← hcard_fiber, ← hcard_target]
  exact hcard_le

lemma factorial_ge_div_three_pow {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / 3) ^ n ≤ (Nat.factorial n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      push_cast
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hstep : ((n + 1 : ℝ) / (n : ℝ)) ^ n ≤ 3 := by
        have hbase : 1 + 1 / (n : ℝ) = (n + 1 : ℝ) / n := by
          field_simp [hnpos.ne']
        have hle : (n + 1 : ℝ) / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
          rw [← hbase]
          simpa [add_comm] using Real.add_one_le_exp (1 / (n : ℝ))
        have hpow : ((n + 1 : ℝ) / (n : ℝ)) ^ n ≤
            (Real.exp (1 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) hle n
        have hexp : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp [hnpos.ne']
        have hlt : Real.exp 1 < 3 := Real.exp_one_lt_three
        linarith
      have hmul : ((n + 1 : ℝ) / (3 : ℝ)) ^ (n + 1) =
          ((n + 1 : ℝ) / (n : ℝ)) ^ n * ((n : ℝ) / 3) ^ n *
            ((n + 1 : ℝ) / 3) := by
        rw [pow_succ]
        have hsplit : ((n + 1 : ℝ) / 3) ^ n =
            ((n + 1 : ℝ) / (n : ℝ)) ^ n * ((n : ℝ) / 3) ^ n := by
          rw [← mul_pow]
          congr 1
          field_simp [hnpos.ne']
        rw [hsplit, mul_assoc]
      calc
        ((n + 1 : ℝ) / 3) ^ (n + 1)
            = ((n + 1 : ℝ) / (n : ℝ)) ^ n * ((n : ℝ) / 3) ^ n *
                ((n + 1 : ℝ) / 3) := hmul
        _ ≤ 3 * (Nat.factorial n : ℝ) * ((n + 1 : ℝ) / 3) := by
              gcongr
        _ = ((n + 1 : ℝ) * (Nat.factorial n : ℝ)) := by ring
        _ = (Nat.factorial (n + 1) : ℝ) := by
              rw [Nat.factorial_succ]
              push_cast
              ring

lemma choose_le_three_mul_div {m d : ℕ} (hd : 1 ≤ d) :
    (m.choose d : ℝ) ≤ (3 * (m : ℝ) / (d : ℝ)) ^ d := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hfac := factorial_ge_div_three_pow hd
  have hfacpos : (0 : ℝ) < ((d : ℝ) / 3) ^ d := by positivity
  have hfacR : (((Nat.factorial d : ℕ) : ℝ)) = (Nat.factorial d : ℝ) := rfl
  have h1 : (m.choose d : ℝ) ≤ (m : ℝ) ^ d / (Nat.factorial d : ℝ) :=
    Nat.choose_le_pow_div d m
  have h2 : (m : ℝ) ^ d / (Nat.factorial d : ℝ) ≤
      (m : ℝ) ^ d / ((d : ℝ) / 3) ^ d := by
    apply div_le_div_of_nonneg_left (by positivity) hfacpos
    exact hfac
  calc
    (m.choose d : ℝ) ≤ (m : ℝ) ^ d / (Nat.factorial d : ℝ) := h1
    _ ≤ (m : ℝ) ^ d / ((d : ℝ) / 3) ^ d := h2
    _ = (3 * (m : ℝ) / (d : ℝ)) ^ d := by
          rw [← div_pow]
          congr 1
          field_simp [hdpos.ne']

lemma choose_sum_le_exp {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hk_half : 2 * k ≤ m)
    (hkge : (m : ℝ) / 200000 ≤ (k : ℝ))
    (hmlog : Real.log ((m + 1 : ℕ) : ℝ) +
      (k : ℝ) * Real.log 600000 ≤ (m : ℝ) / 1000) :
    ((∑ d ∈ Finset.range (k + 1), m.choose d : ℕ) : ℝ) ≤
      Real.exp ((m : ℝ) / 1000) := by
  classical
  have hle_nat : (∑ d ∈ Finset.range (k + 1), m.choose d) ≤
      (k + 1) * m.choose k := by
    have hterm : ∀ d ∈ Finset.range (k + 1), m.choose d ≤ m.choose k := by
      intro d hd
      have hd_le_k : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hmono : ∀ t, d + t ≤ k → m.choose d ≤ m.choose (d + t) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
            intro hle
            have h1 := ih (by omega)
            have h2 := Nat.choose_le_succ_of_lt_half_left (n := m) (r := d + t)
              (by omega : d + t < m / 2)
            have heq : d + (t + 1) = (d + t) + 1 := by omega
            rw [heq]
            exact h1.trans h2
      have h := hmono (k - d) (by omega)
      simpa [Nat.add_sub_of_le hd_le_k] using h
    calc
      (∑ d ∈ Finset.range (k + 1), m.choose d)
          ≤ ∑ _d ∈ Finset.range (k + 1), m.choose k :=
            Finset.sum_le_sum hterm
      _ = (k + 1) * m.choose k := by simp
  have hchoose_k : (m.choose k : ℝ) ≤ ((600000 : ℕ) : ℝ) ^ k := by
    have hk1 : 1 ≤ k := hk
    have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hchoose := choose_le_three_mul_div (m := m) hk1
    have hmdiv : 3 * (m : ℝ) / (k : ℝ) ≤ (600000 : ℝ) := by
      rw [div_le_iff₀ hkposR]
      have : (m : ℝ) ≤ 200000 * (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hkge (by norm_num : (0 : ℝ) ≤ 200000)
        linarith
      nlinarith [hkposR]
    have hpow : (3 * (m : ℝ) / (k : ℝ)) ^ k ≤ (600000 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hmdiv k
    have := hchoose.trans hpow
    simpa [Nat.cast_pow, Nat.cast_ofNat] using this
  have hchoose_k_nat : m.choose k ≤ (600000 : ℕ) ^ k := by
    exact_mod_cast hchoose_k
  have hle_nat' : (∑ d ∈ Finset.range (k + 1), m.choose d) ≤
      (k + 1) * (600000 : ℕ) ^ k :=
    hle_nat.trans (Nat.mul_le_mul_left _ hchoose_k_nat)
  have hk1 : (k + 1 : ℕ) ≤ (m + 1 : ℕ) := by omega
  have hk1R : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk1
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpowR : (((600000 : ℕ) ^ k : ℕ) : ℝ) = (600000 : ℝ) ^ k := by push_cast; rfl
  have hlogpos : (0 : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ m + 1 by omega)
  have h1 : ((∑ d ∈ Finset.range (k + 1), m.choose d : ℕ) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * (600000 : ℝ) ^ k := by
    have hcast : ((∑ d ∈ Finset.range (k + 1), m.choose d : ℕ) : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * ((600000 : ℕ) : ℝ) ^ k := by
      exact_mod_cast hle_nat'
    rw [show ((600000 : ℕ) : ℝ) = (600000 : ℝ) by norm_num] at hcast
    exact hcast.trans (mul_le_mul_of_nonneg_right hk1R (by positivity))
  have h2 : ((m + 1 : ℕ) : ℝ) ≤ Real.exp (Real.log ((m + 1 : ℕ) : ℝ)) := by
    rw [Real.exp_log hmpos]
  have h3 : (600000 : ℝ) ^ k ≤ Real.exp ((k : ℝ) * Real.log 600000) := by
    rw [show (600000 : ℝ) ^ k = (600000 : ℝ) ^ (k : ℝ) by rw [Real.rpow_natCast]]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 600000)]
    rw [mul_comm (Real.log 600000) (k : ℝ)]
  calc
    ((∑ d ∈ Finset.range (k + 1), m.choose d : ℕ) : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) * (600000 : ℝ) ^ k := h1
    _ ≤ Real.exp (Real.log ((m + 1 : ℕ) : ℝ)) *
          Real.exp ((k : ℝ) * Real.log 600000) :=
        mul_le_mul h2 h3 (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (Real.log ((m + 1 : ℕ) : ℝ) +
          (k : ℝ) * Real.log 600000) := by rw [← Real.exp_add]
    _ ≤ Real.exp ((m : ℝ) / 1000) := Real.exp_le_exp.mpr hmlog

lemma bad_injSamples_le {C0 Λ : ℝ} {m P N T m' : ℕ} {E : Finset ℕ}
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m)
    (hmC : (2 ^ (100 : ℕ) * C0 ^ 2 : ℝ) ≤ (m : ℝ))
    (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E, p.Prime) (hPle : ∀ p ∈ E, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E.card : ℝ))
    (hEN : E.card = N)
    (hTge : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (T : ℝ))
    (hTle : (T : ℝ) ≤ 2 * (m : ℝ) ^ 2) (hTN : T ≤ E.card)
    (h2m : 2 * m' ≤ T) (hmlo : (3 / 4 : ℝ) * (m : ℝ) ≤ (m' : ℝ))
    (hm'le : m' ≤ m)
    (hcardD : ∀ E0 : Finset ℕ, (∀ p ∈ E0, p.Prime) →
      (∀ p ∈ E0, P ≤ p) →
      (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ) →
      ∀ j, j ≤ P312III.j0 m →
        ((smallD Λ m P j E0).card : ℝ) ≤
          Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ)))) :
    (((injSamples E m').filter fun f =>
      (1 / 4 : ℝ) < ∑ d ∈ freqRange m (Kcut Λ P m),
        psi m (Finset.univ.image f) d).card : ℝ) ≤
      4 * (N.descFactorial m' : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
  classical
  let val : (Fin m' → ℕ) → ℝ := fun f =>
    ∑ d ∈ freqRange m (Kcut Λ P m), psi m (Finset.univ.image f) d
  let B := (injSamples E m').filter fun f => (1 / 4 : ℝ) < val f
  have hval_nonneg : ∀ f, 0 ≤ val f := by
    intro f
    dsimp [val]
    exact Finset.sum_nonneg (fun d hd => psi_nonneg m (Finset.univ.image f) d)
  have hBsub : B ⊆ injSamples E m' := Finset.filter_subset _ _
  have hsum_lower : (B.card : ℝ) * (1 / 4 : ℝ) ≤ ∑ f ∈ B, val f := by
    calc
      (B.card : ℝ) * (1 / 4 : ℝ) = ∑ _f ∈ B, (1 / 4 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ f ∈ B, val f := by
            apply Finset.sum_le_sum
            intro f hf
            exact le_of_lt (Finset.mem_filter.mp hf).2
  have hsum_le_total : (∑ f ∈ B, val f) ≤ ∑ f ∈ injSamples E m', val f :=
    Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun f hf hfB => hval_nonneg f)
  have hTleN : T ≤ N := by rw [← hEN]; exact hTN
  have hdesc_pos : (0 : ℝ) < (N.descFactorial m' : ℝ) := by
    have hle : m' ≤ N := by omega
    have hposN : 0 < N.descFactorial m' := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos hle)
    exact_mod_cast hposN
  have havg := avg_freqSum_full_le (C0 := C0) (Λ := Λ) (m := m) (P := P)
    (T := T) (m' := m') (E := E) hC0 hΛ hmΛ hm hmC hPbig hprime hPle hNbig
    hTge hTle hTN h2m hmlo hm'le hcardD
  have hcard_inj : ((injSamples E m').card : ℝ) = (N.descFactorial m' : ℝ) := by
    rw [injSamples_card, hEN]
  rw [hcard_inj] at havg
  have htotal_le : (∑ f ∈ injSamples E m', val f) ≤
      (N.descFactorial m' : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
    have havg_val : (1 / (N.descFactorial m' : ℝ)) *
        (∑ f ∈ injSamples E m', val f) ≤
        Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := havg
    have hmul := mul_le_mul_of_nonneg_left havg_val (le_of_lt hdesc_pos)
    have hcancel : (N.descFactorial m' : ℝ) *
        ((1 / (N.descFactorial m' : ℝ)) * ∑ f ∈ injSamples E m', val f) =
        ∑ f ∈ injSamples E m', val f := by
      rw [← mul_assoc, mul_one_div_cancel hdesc_pos.ne', one_mul]
    rwa [hcancel] at hmul
  have hfinal : (B.card : ℝ) * (1 / 4 : ℝ) ≤
      (N.descFactorial m' : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) :=
    (hsum_lower.trans hsum_le_total).trans htotal_le
  nlinarith [hfinal]

lemma mem_take_tupleList_iff {N m : ℕ} (hmN : m ≤ N) (t : Fin N → ℕ) {p : ℕ} :
    p ∈ ((tupleList N t).take m).toFinset ↔
      ∃ i : Fin m, t (Fin.castLE hmN i) = p := by
  classical
  let l := tupleList N t
  have hlen : l.length = N := by simp [l, tupleList]
  rw [List.mem_toFinset]
  constructor
  · intro hp
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
    have htake_len : (l.take m).length = m := by
      rw [List.length_take, hlen]
      omega
    have hklt : k < m := by rw [← htake_len]; exact hk
    rw [List.getElem_take] at hget
    have hget' : (List.ofFn t)[k]'(by simp [List.length_ofFn]; omega) = p := by
      simpa [tupleList] using hget
    rw [List.getElem_ofFn] at hget'
    refine ⟨⟨k, hklt⟩, ?_⟩
    simpa [Fin.castLE] using hget'
  · rintro ⟨i, rfl⟩
    rw [List.mem_iff_getElem]
    have hlen_take : (l.take m).length = m := by
      rw [List.length_take, hlen]
      omega
    refine ⟨i.1, by rw [hlen_take]; exact i.2, ?_⟩
    rw [List.getElem_take]
    change (List.ofFn t)[i.1]'(by simp [List.length_ofFn]; exact lt_of_lt_of_le i.2 hmN) =
      t (Fin.castLE hmN i)
    rw [List.getElem_ofFn]
    rfl

lemma take_toFinset_subset_of_mem_orderings {E : Finset ℕ} {l : List ℕ} {m : ℕ}
    (hl : l ∈ orderings E) : (l.take m).toFinset ⊆ E := by
  intro p hp
  rw [List.mem_toFinset] at hp
  rw [← (mem_orderings_iff.mp hl).2, List.mem_toFinset]
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
  rw [List.mem_iff_getElem]
  have hk' : k < (l.take m).length := hk
  have hklt : k < l.length := by
    rw [List.length_take] at hk'
    exact lt_of_lt_of_le hk' (min_le_right _ _)
  refine ⟨k, hklt, ?_⟩
  rw [← hget, List.getElem_take]

lemma descFactorial_mul_factorial {N m' : ℕ} (h : m' ≤ N) :
    N.descFactorial m' * (N - m').factorial = N.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  calc
    Nat.factorial m' * N.choose m' * (N - m').factorial
        = N.choose m' * Nat.factorial m' * (N - m').factorial := by
          rw [mul_comm (Nat.factorial m')]
    _ = N.factorial := Nat.choose_mul_factorial_mul_factorial (n := N) (k := m') h

/-- Position embedding induced by a set of retained positions. -/
def posEmbed {N m : ℕ} (hmN : m ≤ N) (R : Finset (Fin m)) : Fin R.card → Fin N :=
  fun i => Fin.castLE hmN (R.orderEmbOfFin rfl i)

lemma posEmbed_injective {N m : ℕ} (hmN : m ≤ N) (R : Finset (Fin m)) :
    Function.Injective (posEmbed hmN R) := by
  intro a b hab
  have hval : (R.orderEmbOfFin rfl a).1 = (R.orderEmbOfFin rfl b).1 := by
    have h2 := congrArg (fun x : Fin N => x.1) hab
    simpa [posEmbed] using h2
  exact (R.orderEmbOfFin rfl).injective (Fin.ext hval)

lemma bad_tuple_in_cover {C0 Λ : ℝ} {m P N k : ℕ} {E : Finset ℕ} {eps : ℝ}
    (hEN : E.card = N) (hmN : m ≤ N) (hm : 0 < m)
    (hΛpos : 0 < Λ) (hmΛ4 : 4 * Λ ≤ (m : ℝ))
    (hPm : (800 : ℝ) * (m : ℝ) ≤ (P : ℝ))
    (hprime : ∀ p ∈ E, p.Prime) (hPle : ∀ p ∈ E, P ≤ p)
    (hε0 : 0 ≤ eps) (hε1 : eps ≤ 1 / 10)
    (hk : k = Nat.floor (eps * (m : ℝ)))
    (t : Fin N → ℕ) (ht : t ∈ injSamples E N)
    (hnot : ¬ GoodAt (P : ℝ) (1 / Λ) m eps (tupleList N t)) :
    ∃ D : Finset (Fin m), D.card ≤ k ∧
      resAt (posEmbed hmN (Finset.univ \ D)) t ∈
        (injSamples E (Finset.univ \ D).card).filter (fun f =>
          (1 / 4 : ℝ) < ∑ d ∈ freqRange m (Kcut Λ P m),
            psi m (Finset.univ.image f) d) := by
  classical
  let l := tupleList N t
  have htm := mem_injSamples_iff.mp ht
  have hlmem : l ∈ orderings E := tupleList_mem_orderings hEN ht
  have hl_nodup : l.Nodup := (mem_orderings_iff.mp hlmem).1
  have hl_len : l.length = N := by
    rw [length_eq_of_mem_orderings hlmem, hEN]
  have htake_len : (l.take m).length = m := by
    rw [List.length_take, hl_len]
    omega
  have htake_card : ((l.take m).toFinset).card = m := by
    rw [List.toFinset_card_of_nodup (hl_nodup.take)]
    exact htake_len
  have htake_sub_E : (l.take m).toFinset ⊆ E := take_toFinset_subset_of_mem_orderings hlmem
  have hfreq_exists : ∃ S : Finset ℕ,
      deletionOK m eps l S ∧
        (1 / 4 : ℝ) < ∑ d ∈ freqRange m (Kcut Λ P m), psi m S d := by
    by_contra hnone
    apply hnot
    intro S hdel τ hτ1 hτ2
    have hle : (∑ d ∈ freqRange m (Kcut Λ P m), psi m S d) ≤ 1 / 4 := by
      by_contra hgt
      exact hnone ⟨S, hdel, lt_of_not_ge hgt⟩
    have hSsub : S ⊆ (l.take m).toFinset := hdel.1
    have hSsubE : S ⊆ E := fun p hp => htake_sub_E (hSsub hp)
    have hScard_le : S.card ≤ m := by
      have h := Finset.card_le_card hSsub
      rwa [htake_card] at h
    have hSge : (9 / 10 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) := by
      have hdiff := hdel.2
      rw [htake_card] at hdiff
      have hmR : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have hεm : eps * (m : ℝ) ≤ (1 / 10) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hε1 hmR
      linarith
    have hSpos_card : 0 < S.card := by
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have : (0 : ℝ) < (S.card : ℝ) := by nlinarith
      exact_mod_cast this
    have hSpos : ∀ p ∈ S, 0 < p := by
      intro p hp
      exact (hprime p (hSsubE hp)).pos
    have hPleR : ∀ p ∈ S, (P : ℝ) ≤ (p : ℝ) := by
      intro p hp
      exact_mod_cast hPle p (hSsubE hp)
    obtain ⟨a, ha1, ha2, ha3⟩ := exists_coeff_of_freqSum_le
      (m := m) (P := P) (Λ := Λ) (S := S) hm hΛpos hmΛ4 hSpos hPleR
      hSpos_card hScard_le hSge hPm hle τ hτ1 hτ2
    refine ⟨a, ha1, ?_, ha3⟩
    rw [show -((m : ℝ)) / Λ = -((1 / Λ) * (m : ℝ)) by ring] at ha2
    exact ha2
  obtain ⟨S, hdel, hbadS⟩ := hfreq_exists
  let R : Finset (Fin m) := Finset.univ.filter fun i : Fin m =>
    t (Fin.castLE hmN i) ∈ S
  have hSsub := hdel.1
  have hSsubE : S ⊆ E := fun p hp => htake_sub_E (hSsub hp)
  have hScard_le : S.card ≤ m := by
    have h := Finset.card_le_card hSsub
    rwa [htake_card] at h
  have hfinj : Function.Injective (fun i : Fin m => t (Fin.castLE hmN i)) := by
    intro a b hab
    have hcast : Fin.castLE hmN a = Fin.castLE hmN b := htm.2 hab
    exact Fin.ext (by simpa using congrArg (fun x : Fin N => x.1) hcast)
  have hR_image : R.image (fun i : Fin m => t (Fin.castLE hmN i)) = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hiR).2
    · intro hpS
      have hp_take : p ∈ (l.take m).toFinset := hSsub hpS
      obtain ⟨i, hi⟩ := (mem_take_tupleList_iff hmN t).mp (by simpa [l] using hp_take)
      have hiR : i ∈ R := by
        dsimp [R]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi]; exact hpS⟩
      exact Finset.mem_image.mpr ⟨i, hiR, hi⟩
  have hRcard : R.card = S.card := by
    rw [← hR_image, Finset.card_image_of_injective _ hfinj]
  let D : Finset (Fin m) := Finset.univ \ R
  have hDcard : D.card = m - S.card := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R)]
    simp [hRcard]
  have hDle : D.card ≤ k := by
    rw [hDcard, hk]
    apply Nat.le_floor
    have hcast : ((m - S.card : ℕ) : ℝ) = (m : ℝ) - (S.card : ℝ) := by
      rw [Nat.cast_sub hScard_le]
    rw [hcast]
    have hdiff := hdel.2
    rw [htake_card] at hdiff
    exact hdiff
  refine ⟨D, hDle, ?_⟩
  have hR_eq : Finset.univ \ D = R := by
    dsimp [D]
    ext i
    by_cases hi : i ∈ R <;> simp [hi]
  rw [hR_eq]
  have hf_inj : resAt (posEmbed hmN R) t ∈ injSamples E R.card := by
    rw [mem_injSamples_iff]
    constructor
    · intro i
      have hiR : R.orderEmbOfFin rfl i ∈ R := R.orderEmbOfFin_mem rfl i
      have hvalS : t (Fin.castLE hmN (R.orderEmbOfFin rfl i)) ∈ S :=
        (Finset.mem_filter.mp hiR).2
      exact hSsubE hvalS
    · intro i j hij
      exact posEmbed_injective hmN R (htm.2 hij)
  have himg_f : Finset.univ.image (resAt (posEmbed hmN R) t) = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      have hiR : R.orderEmbOfFin rfl i ∈ R := R.orderEmbOfFin_mem rfl i
      exact (Finset.mem_filter.mp hiR).2
    · intro hpS
      have hp_take : p ∈ (l.take m).toFinset := hSsub hpS
      obtain ⟨i, hi⟩ := (mem_take_tupleList_iff hmN t).mp (by simpa [l] using hp_take)
      have hiR : i ∈ R := by
        dsimp [R]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi]; exact hpS⟩
      have hrange : i ∈ Set.range (R.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hiR
      obtain ⟨j, hj⟩ := hrange
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      change t (Fin.castLE hmN (R.orderEmbOfFin rfl j)) = p
      rw [hj, hi]
  refine Finset.mem_filter.mpr ⟨hf_inj, ?_⟩
  rw [himg_f]
  exact hbadS

lemma bad_preimage_card_le {C0 Λ : ℝ} {m P N T k : ℕ} {E : Finset ℕ} {eps : ℝ}
    {D : Finset (Fin m)}
    (hEN : E.card = N) (hmN : m ≤ N)
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m)
    (hmC : (2 ^ 100 * C0 ^ 2 : ℝ) ≤ (m : ℝ))
    (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hprime : ∀ p ∈ E, p.Prime) (hPle : ∀ p ∈ E, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E.card : ℝ))
    (hTge : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (T : ℝ))
    (hTle : (T : ℝ) ≤ 2 * (m : ℝ) ^ 2) (hTN : T ≤ E.card)
    (h2mT : 2 * m ≤ T)
    (hε1 : eps ≤ 1 / 10)
    (hDle : D.card ≤ k)
    (hk_le : (k : ℝ) ≤ eps * (m : ℝ))
    (hcardD : ∀ E0 : Finset ℕ, (∀ p ∈ E0, p.Prime) →
      (∀ p ∈ E0, P ≤ p) →
      (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ) →
      ∀ j, j ≤ P312III.j0 m →
        ((smallD Λ m P j E0).card : ℝ) ≤
          Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ)))) :
    ((((injSamples E N).filter fun t =>
        resAt (posEmbed hmN (Finset.univ \ D)) t ∈
          (injSamples E (Finset.univ \ D).card).filter fun f =>
            (1 / 4 : ℝ) < ∑ d ∈ freqRange m (Kcut Λ P m),
              psi m (Finset.univ.image f) d).card : ℕ) : ℝ) ≤
      4 * (N.factorial : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
  classical
  let R : Finset (Fin m) := Finset.univ \ D
  let m' : ℕ := R.card
  let e : Fin m' → Fin N := posEmbed hmN R
  let F : Finset (Fin m' → ℕ) := (injSamples E m').filter fun f =>
    (1 / 4 : ℝ) < ∑ d ∈ freqRange m (Kcut Λ P m), psi m (Finset.univ.image f) d
  let Pre : Finset (Fin N → ℕ) := (injSamples E N).filter fun t => resAt e t ∈ F
  have hDsub : D ⊆ Finset.univ := Finset.subset_univ D
  have hDle_m : D.card ≤ m := by
    have h := Finset.card_le_card hDsub
    simpa using h
  have hm'_card : m' = m - D.card := by
    dsimp [m', R]
    rw [Finset.card_sdiff_of_subset hDsub]
    simp
  have hm'le_m : m' ≤ m := by
    rw [hm'_card]
    exact Nat.sub_le _ _
  have hm'N : m' ≤ N := le_trans hm'le_m hmN
  have hmlo : (3 / 4 : ℝ) * (m : ℝ) ≤ (m' : ℝ) := by
    have hm'R : (m' : ℝ) = (m : ℝ) - (D.card : ℝ) := by
      rw [hm'_card, Nat.cast_sub hDle_m]
    have hkR : (D.card : ℝ) ≤ eps * (m : ℝ) := by
      have h1 : (D.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hDle
      exact h1.trans hk_le
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hεm : eps * (m : ℝ) ≤ (1 / 10) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hε1 (le_of_lt hmR)
    nlinarith
  have h2m' : 2 * m' ≤ T := by
    have : m' ≤ m := hm'le_m
    omega
  have hF_le := bad_injSamples_le (C0 := C0) (Λ := Λ) (m := m) (P := P)
    (N := N) (T := T) (m' := m') (E := E) hC0 hΛ hmΛ hm hmC hPbig hprime
    hPle hNbig hEN hTge hTle hTN h2m' hmlo hm'le_m hcardD
  have hFcardR : (F.card : ℝ) ≤
      4 * (N.descFactorial m' : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := hF_le
  have hsub : Pre ⊆ F.biUnion (fun f =>
      (injSamples E N).filter fun t => resAt e t = f) := by
    intro t ht
    have ht' : t ∈ injSamples E N ∧ resAt e t ∈ F := by
      simpa [Pre] using ht
    exact Finset.mem_biUnion.mpr ⟨resAt e t, ht'.2,
      Finset.mem_filter.mpr ⟨ht'.1, rfl⟩⟩
  have hcard_pre_nat : Pre.card ≤
      ∑ f ∈ F, ((injSamples E N).filter fun t => resAt e t = f).card := by
    calc
      Pre.card ≤ (F.biUnion (fun f =>
          (injSamples E N).filter fun t => resAt e t = f)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ f ∈ F, ((injSamples E N).filter fun t => resAt e t = f).card :=
            Finset.card_biUnion_le
  have hfiber : ∀ f ∈ F,
      ((injSamples E N).filter fun t => resAt e t = f).card ≤ (N - m').factorial := by
    intro f hf
    have hf_inj : f ∈ injSamples E m' := (Finset.mem_filter.mp hf).1
    exact fiber_resAt_card_le (E := E) (N := N) (m' := m') hEN e
      (posEmbed_injective hmN R) hf_inj
  have hsum_fiber_nat :
      (∑ f ∈ F, ((injSamples E N).filter fun t => resAt e t = f).card) ≤
        F.card * (N - m').factorial := by
    calc
      (∑ f ∈ F, ((injSamples E N).filter fun t => resAt e t = f).card)
          ≤ ∑ _f ∈ F, (N - m').factorial := Finset.sum_le_sum hfiber
      _ = F.card * (N - m').factorial := by simp
  have hPre_le : (Pre.card : ℝ) ≤ (F.card : ℝ) * ((N - m').factorial : ℝ) := by
    have h1 : (Pre.card : ℝ) ≤
        ((∑ f ∈ F, ((injSamples E N).filter fun t => resAt e t = f).card : ℕ) : ℝ) := by
      exact_mod_cast hcard_pre_nat
    have h2 : ((∑ f ∈ F, ((injSamples E N).filter fun t => resAt e t = f).card : ℕ) : ℝ) ≤
        (F.card : ℝ) * ((N - m').factorial : ℝ) := by
      exact_mod_cast hsum_fiber_nat
    exact h1.trans h2
  have hfac_nonneg : (0 : ℝ) ≤ ((N - m').factorial : ℝ) := by positivity
  have hprod : (N.descFactorial m' : ℝ) * ((N - m').factorial : ℝ) =
      (N.factorial : ℝ) := by
    rw [← Nat.cast_mul, descFactorial_mul_factorial hm'N]
  have hfinal : (Pre.card : ℝ) ≤
      4 * (N.factorial : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
    calc
      (Pre.card : ℝ) ≤ (F.card : ℝ) * ((N - m').factorial : ℝ) := hPre_le
      _ ≤ (4 * (N.descFactorial m' : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) *
            ((N - m').factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hFcardR hfac_nonneg
      _ = 4 * ((N.descFactorial m' : ℝ) * ((N - m').factorial : ℝ)) *
            Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by ring
      _ = 4 * (N.factorial : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
          rw [hprod]
  simpa [Pre, F, e, m', R] using hfinal

lemma card_finsets_le_floor {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun D : Finset (Fin m) => D.card ≤ k)).card =
      ∑ d ∈ Finset.range (k + 1), m.choose d := by
  classical
  have hdisj : ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun d => (Finset.univ : Finset (Fin m)).powersetCard d) := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr ?_
    intro D hDa hDb
    rw [Finset.mem_powersetCard] at hDa hDb
    exact hab (hDa.2.symm.trans hDb.2)
  have hunion : (Finset.univ.filter (fun D : Finset (Fin m) => D.card ≤ k)) =
      (Finset.range (k + 1)).biUnion
        (fun d => (Finset.univ : Finset (Fin m)).powersetCard d) := by
    ext D
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro hD
      refine ⟨D.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hD.2), ?_⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ D, rfl⟩
    · rintro ⟨d, hd, hDd⟩
      rw [Finset.mem_powersetCard] at hDd
      have hd' : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      exact ⟨Finset.mem_univ D, by omega⟩
  rw [hunion, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.card_powersetCard]
  simp

lemma bad_orderings_le {C0 Λ : ℝ} {m P N T k : ℕ} {E : Finset ℕ} {eps : ℝ}
    (hEN : E.card = N) (hmN : m ≤ N)
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m) (hmΛ4 : 4 * Λ ≤ (m : ℝ))
    (hmC : (2 ^ 100 * C0 ^ 2 : ℝ) ≤ (m : ℝ))
    (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hP800 : (800 : ℝ) * (m : ℝ) ≤ (P : ℝ))
    (hprime : ∀ p ∈ E, p.Prime) (hPle : ∀ p ∈ E, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E.card : ℝ))
    (hTge : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (T : ℝ))
    (hTle : (T : ℝ) ≤ 2 * (m : ℝ) ^ 2) (hTN : T ≤ E.card)
    (h2mT : 2 * m ≤ T)
    (hε0 : 0 ≤ eps) (hε1 : eps ≤ 1 / 10)
    (hkdef : k = Nat.floor (eps * (m : ℝ)))
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hk2 : 2 * k ≤ m)
    (hkge : (m : ℝ) / 200000 ≤ (k : ℝ))
    (hmlog : Real.log ((m + 1 : ℕ) : ℝ) + (k : ℝ) * Real.log 600000 ≤ (m : ℝ) / 1000)
    (hcardD : ∀ E0 : Finset ℕ, (∀ p ∈ E0, p.Prime) →
      (∀ p ∈ E0, P ≤ p) →
      (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ) →
      ∀ j, j ≤ P312III.j0 m →
        ((smallD Λ m P j E0).card : ℝ) ≤
          Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ)))) :
    failureProb E (P : ℝ) (1 / Λ) m eps ≤
      4 * Real.exp (-(9 / 1000 : ℝ) * (m : ℝ)) := by
  classical
  have hΛpos : 0 < Λ := by
    have h10 : (0 : ℝ) < 10 ^ 30 := by norm_num
    have hC0pos : 0 < C0 := by linarith
    have hC0sq : 0 < C0 ^ 2 := sq_pos_of_pos hC0pos
    have : 0 < 10 ^ 30 * C0 ^ 2 := mul_pos h10 hC0sq
    linarith
  let BadL : Finset (List ℕ) :=
    (orderings E).filter fun l => ¬ GoodAt (P : ℝ) (1 / Λ) m eps l
  let BadT : Finset (Fin N → ℕ) := (injSamples E N).filter fun t =>
    ¬ GoodAt (P : ℝ) (1 / Λ) m eps (tupleList N t)
  have hBadL_card : BadL.card = BadT.card := by
    have himg : BadL = BadT.image (tupleList N) := by
      ext l
      constructor
      · intro hl
        have hl' := Finset.mem_filter.mp hl
        obtain ⟨f, hf, hfl⟩ := exists_tuple_of_mem_orderings hEN hl'.1
        refine Finset.mem_image.mpr ⟨f, ?_, hfl⟩
        rw [Finset.mem_filter]
        refine ⟨hf, ?_⟩
        rw [hfl]
        exact hl'.2
      · intro hl
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hl
        have hf' := Finset.mem_filter.mp hf
        rw [Finset.mem_filter]
        refine ⟨tupleList_mem_orderings hEN hf'.1, ?_⟩
        simpa using hf'.2
    rw [himg, Finset.card_image_of_injective _ (tupleList_injective N)]
  let Ds : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun D : Finset (Fin m) => D.card ≤ k)
  let Pre : Finset (Fin m) → Finset (Fin N → ℕ) := fun D =>
    (injSamples E N).filter fun t =>
      resAt (posEmbed hmN (Finset.univ \ D)) t ∈
        (injSamples E (Finset.univ \ D).card).filter fun f =>
          (1 / 4 : ℝ) < ∑ d ∈ freqRange m (Kcut Λ P m),
            psi m (Finset.univ.image f) d
  have hBadT_sub : BadT ⊆ Ds.biUnion Pre := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨D, hDle, hDmem⟩ := bad_tuple_in_cover
      (C0 := C0) (Λ := Λ) (m := m) (P := P) (N := N) (k := k)
      (E := E) (eps := eps) hEN hmN hm hΛpos hmΛ4 hP800 hprime hPle
      hε0 hε1 hkdef t ht'.1 ht'.2
    refine Finset.mem_biUnion.mpr ⟨D, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ D, hDle⟩
    · exact Finset.mem_filter.mpr ⟨ht'.1, hDmem⟩
  have hBadT_card_nat : BadT.card ≤ ∑ D ∈ Ds, (Pre D).card := by
    calc
      BadT.card ≤ (Ds.biUnion Pre).card := Finset.card_le_card hBadT_sub
      _ ≤ ∑ D ∈ Ds, (Pre D).card := Finset.card_biUnion_le
  have hPre_bound : ∀ D ∈ Ds, ((Pre D).card : ℝ) ≤
      4 * (N.factorial : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by
    intro D hD
    have hDle : D.card ≤ k := (Finset.mem_filter.mp hD).2
    have hk_le : (k : ℝ) ≤ eps * (m : ℝ) := by
      rw [hkdef]
      exact Nat.floor_le (mul_nonneg hε0 (Nat.cast_nonneg m))
    have h := bad_preimage_card_le (C0 := C0) (Λ := Λ) (m := m) (P := P)
      (N := N) (T := T) (k := k) (E := E) (eps := eps) (D := D)
      hEN hmN hC0 hΛ hmΛ hm hmC hPbig hprime hPle hNbig hTge hTle hTN
      h2mT hε1 hDle hk_le hcardD
    simpa [Pre] using h
  have hsum_le : ((∑ D ∈ Ds, (Pre D).card : ℕ) : ℝ) ≤
      (Ds.card : ℝ) * (4 * (N.factorial : ℝ) * Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) := by
    calc
      ((∑ D ∈ Ds, (Pre D).card : ℕ) : ℝ)
          = ∑ D ∈ Ds, ((Pre D).card : ℝ) := by simp
      _ ≤ ∑ _D ∈ Ds, (4 * (N.factorial : ℝ) *
            Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) :=
          Finset.sum_le_sum hPre_bound
      _ = (Ds.card : ℝ) * (4 * (N.factorial : ℝ) *
            Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hDs_nat : Ds.card = ∑ d ∈ Finset.range (k + 1), m.choose d := by
    simpa [Ds] using card_finsets_le_floor (m := m) (k := k) hkm
  have hDs_real : (Ds.card : ℝ) ≤ Real.exp ((m : ℝ) / 1000) := by
    rw [hDs_nat]
    exact choose_sum_le_exp hk1 hkm hk2 hkge hmlog
  have hsum_le_exp : ((∑ D ∈ Ds, (Pre D).card : ℕ) : ℝ) ≤
      4 * (N.factorial : ℝ) * Real.exp (-(9 / 1000 : ℝ) * (m : ℝ)) := by
    have hnonneg : (0 : ℝ) ≤ 4 * (N.factorial : ℝ) *
        Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) := by positivity
    calc
      ((∑ D ∈ Ds, (Pre D).card : ℕ) : ℝ)
          ≤ (Ds.card : ℝ) * (4 * (N.factorial : ℝ) *
              Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) := hsum_le
      _ ≤ Real.exp ((m : ℝ) / 1000) * (4 * (N.factorial : ℝ) *
              Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hDs_real hnonneg
      _ = 4 * (N.factorial : ℝ) * (Real.exp ((m : ℝ) / 1000) *
              Real.exp (-(1 / 100 : ℝ) * (m : ℝ))) := by ring
      _ = 4 * (N.factorial : ℝ) * Real.exp (-(9 / 1000 : ℝ) * (m : ℝ)) := by
          have hexp : Real.exp ((m : ℝ) / 1000) *
              Real.exp (-(1 / 100 : ℝ) * (m : ℝ)) =
                Real.exp (-(9 / 1000 : ℝ) * (m : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp]
  have hBadT_real : (BadT.card : ℝ) ≤
      4 * (N.factorial : ℝ) * Real.exp (-(9 / 1000 : ℝ) * (m : ℝ)) := by
    have hcast : (BadT.card : ℝ) ≤ ((∑ D ∈ Ds, (Pre D).card : ℕ) : ℝ) := by
      exact_mod_cast hBadT_card_nat
    exact hcast.trans hsum_le_exp
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by
    have hpos : 0 < N.factorial := Nat.factorial_pos N
    exact_mod_cast hpos
  have horder_card : ((orderings E).card : ℝ) = (N.factorial : ℝ) := by
    rw [orderings_card, hEN]
  have hBadL_real : (BadL.card : ℝ) ≤
      4 * (N.factorial : ℝ) * Real.exp (-(9 / 1000 : ℝ) * (m : ℝ)) := by
    rw [hBadL_card]
    exact hBadT_real
  have hfailure : failureProb E (P : ℝ) (1 / Λ) m eps =
      (BadL.card : ℝ) / (N.factorial : ℝ) := by
    dsimp [failureProb, BadL]
    rw [horder_card]
  rw [hfailure]
  calc
    (BadL.card : ℝ) / (N.factorial : ℝ)
        ≤ (4 * (N.factorial : ℝ) * Real.exp (-(9 / 1000 : ℝ) * (m : ℝ))) /
            (N.factorial : ℝ) :=
          div_le_div_of_nonneg_right hBadL_real (le_of_lt hfac_pos)
    _ = 4 * Real.exp (-(9 / 1000 : ℝ) * (m : ℝ)) := by
          field_simp [hfac_pos.ne']

lemma four_exp_neg_le {m : ℕ} (hm : 250 ≤ m) :
    4 * Real.exp (-(9 / 1000 : ℝ) * (m : ℝ)) ≤
      Real.exp (-(1 / 1000 : ℝ) * (m : ℝ)) := by
  have hmR : (250 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hexp1 2
    have h4 : ((2 : ℝ) ^ 2) = 4 := by norm_num
    rw [h4] at hsq
    have hsq2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rwa [hsq2] at hsq
  have hx : (2 : ℝ) ≤ (m : ℝ) / 125 := by linarith
  have h4_le : (4 : ℝ) ≤ Real.exp ((m : ℝ) / 125) :=
    hexp2.trans (Real.exp_le_exp.mpr hx)
  calc
    4 * Real.exp (-(9 / 1000 : ℝ) * (m : ℝ))
        ≤ Real.exp ((m : ℝ) / 125) * Real.exp (-(9 / 1000 : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right h4_le (Real.exp_nonneg _)
    _ = Real.exp ((m : ℝ) / 125 + -(9 / 1000 : ℝ) * (m : ℝ)) := by
          rw [← Real.exp_add]
    _ = Real.exp (-(1 / 1000 : ℝ) * (m : ℝ)) := by
          congr 1
          ring

lemma failureProb_le_exp {C0 Λ : ℝ} {m P N T k : ℕ} {E : Finset ℕ} {eps : ℝ}
    (hEN : E.card = N) (hmN : m ≤ N)
    (hC0 : 1 ≤ C0) (hΛ : 10 ^ 30 * C0 ^ 2 ≤ Λ)
    (hmΛ : Λ ≤ (m : ℝ)) (hm : 0 < m) (hmΛ4 : 4 * Λ ≤ (m : ℝ))
    (hmC : (2 ^ 100 * C0 ^ 2 : ℝ) ≤ (m : ℝ))
    (hPbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (P : ℝ))
    (hP800 : (800 : ℝ) * (m : ℝ) ≤ (P : ℝ))
    (hprime : ∀ p ∈ E, p.Prime) (hPle : ∀ p ∈ E, P ≤ p)
    (hNbig : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E.card : ℝ))
    (hTge : (m : ℝ) ^ 2 / C0 ^ 2 ≤ (T : ℝ))
    (hTle : (T : ℝ) ≤ 2 * (m : ℝ) ^ 2) (hTN : T ≤ E.card)
    (h2mT : 2 * m ≤ T)
    (hε0 : 0 ≤ eps) (hε1 : eps ≤ 1 / 10)
    (hkdef : k = Nat.floor (eps * (m : ℝ)))
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hk2 : 2 * k ≤ m)
    (hkge : (m : ℝ) / 200000 ≤ (k : ℝ))
    (hmlog : Real.log ((m + 1 : ℕ) : ℝ) + (k : ℝ) * Real.log 600000 ≤ (m : ℝ) / 1000)
    (hcardD : ∀ E0 : Finset ℕ, (∀ p ∈ E0, p.Prime) →
      (∀ p ∈ E0, P ≤ p) →
      (m : ℝ) ^ 2 / C0 ^ 2 ≤ (E0.card : ℝ) →
      ∀ j, j ≤ P312III.j0 m →
        ((smallD Λ m P j E0).card : ℝ) ≤
          Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ))))
    (hm250 : 250 ≤ m) :
    failureProb E (P : ℝ) (1 / Λ) m eps ≤
      Real.exp (-(1 / 1000 : ℝ) * (m : ℝ)) := by
  have h := bad_orderings_le (C0 := C0) (Λ := Λ) (m := m) (P := P)
    (N := N) (T := T) (k := k) (E := E) (eps := eps)
    hEN hmN hC0 hΛ hmΛ hm hmΛ4 hmC hPbig hP800 hprime hPle hNbig
    hTge hTle hTN h2mT hε0 hε1 hkdef hk1 hkm hk2 hkge hmlog hcardD
  exact h.trans (four_exp_neg_le hm250)

lemma log_600000_le_twenty : Real.log 600000 ≤ 20 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 600000)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  calc
    (600000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20
    _ = Real.exp 20 := by
      rw [← Real.exp_nat_mul]
      norm_num

lemma exp_neg_thousand_pow (n : ℕ) :
    (Real.exp (-(1 / 1000 : ℝ))) ^ n = Real.exp (-(1 / 1000 : ℝ) * (n : ℝ)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma sum_Icc_exp_neg_le (m0 B : ℕ) :
    (∑ m ∈ Finset.Icc m0 B, Real.exp (-(1 / 1000 : ℝ) * (m : ℝ))) ≤
      Real.exp (-(1 / 1000 : ℝ) * (m0 : ℝ)) /
        (1 - Real.exp (-(1 / 1000 : ℝ))) := by
  classical
  let r : ℝ := Real.exp (-(1 / 1000 : ℝ))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    norm_num
  have hsumm : Summable (fun j : ℕ => r ^ j) :=
    summable_geometric_of_lt_one (le_of_lt hr0) hr1
  have htsum : (∑' j : ℕ, r ^ j) = (1 - r)⁻¹ :=
    tsum_geometric_of_lt_one (le_of_lt hr0) hr1
  have hden_nonneg : (0 : ℝ) ≤ 1 - r := by linarith
  by_cases hB : m0 ≤ B
  · have hIcc : Finset.Icc m0 B =
        Finset.image (fun j : ℕ => m0 + j) (Finset.range (B - m0 + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hm
        refine ⟨m - m0, ?_, ?_⟩ <;> omega
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (by
      intro a _ b _ hab
      exact Nat.add_left_cancel hab)]
    have hterm : ∀ j ∈ Finset.range (B - m0 + 1),
        Real.exp (-(1 / 1000 : ℝ) * ((m0 + j : ℕ) : ℝ)) = r ^ m0 * r ^ j := by
      intro j hj
      dsimp [r]
      rw [← exp_neg_thousand_pow (m0 + j), pow_add]
    calc
      (∑ j ∈ Finset.range (B - m0 + 1),
          Real.exp (-(1 / 1000 : ℝ) * ((m0 + j : ℕ) : ℝ)))
          = ∑ j ∈ Finset.range (B - m0 + 1), r ^ m0 * r ^ j :=
            Finset.sum_congr rfl hterm
      _ = r ^ m0 * ∑ j ∈ Finset.range (B - m0 + 1), r ^ j := by
            rw [Finset.mul_sum]
      _ ≤ r ^ m0 * ∑' j : ℕ, r ^ j := by
            apply mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Summable.sum_le_tsum (Finset.range (B - m0 + 1))
              (fun j _ => by positivity) hsumm
      _ = r ^ m0 * (1 - r)⁻¹ := by rw [htsum]
      _ = Real.exp (-(1 / 1000 : ℝ) * (m0 : ℝ)) /
            (1 - Real.exp (-(1 / 1000 : ℝ))) := by
            dsimp [r]
            rw [exp_neg_thousand_pow m0]
            exact (div_eq_mul_inv _ _).symm
  · have hempty : Finset.Icc m0 B = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    exact div_nonneg (Real.exp_nonneg _) hden_nonneg

lemma eventually_choose_floor_ok :
    ∀ᶠ m : ℕ in atTop,
      let k := Nat.floor ((1 / 100000 : ℝ) * (m : ℝ))
      1 ≤ k ∧ k ≤ m ∧ 2 * k ≤ m ∧ (m : ℝ) / 200000 ≤ (k : ℝ) ∧
        Real.log ((m + 1 : ℕ) : ℝ) + (k : ℝ) * Real.log 600000 ≤
          (m : ℝ) / 1000 := by
  have h1 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ (1 / 100000 : ℝ) * (m : ℝ) := by
    have hge := eventually_nat_cast_ge (100000 : ℝ)
    filter_upwards [hge] with m hm
    nlinarith
  have hm200k : ∀ᶠ m : ℕ in atTop, (200000 : ℝ) ≤ (m : ℝ) :=
    eventually_nat_cast_ge 200000
  have hm1 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ (m : ℝ) :=
    eventually_nat_cast_ge 1
  have hm_nonneg : ∀ᶠ m : ℕ in atTop, (0 : ℝ) ≤ (m : ℝ) := by
    filter_upwards with m
    exact Nat.cast_nonneg m
  have hlog_real : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (1 / 5000 : ℝ) * x := by
    have hb := Real.isLittleO_log_id_atTop.bound (c := (1 / 5000 : ℝ)) (by norm_num)
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx' : Real.log x ≤ (1 / 5000 : ℝ) * x := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
        abs_of_pos (by linarith : (0 : ℝ) < x)] using hx
    exact hx'
  have hlog_nat : ∀ᶠ m : ℕ in atTop,
      Real.log ((m : ℝ) + 1) ≤ (1 / 5000 : ℝ) * ((m : ℝ) + 1) := by
    have hu : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact hu.eventually hlog_real
  filter_upwards [h1, hm200k, hm1, hm_nonneg, hlog_nat] with m h1m h200m h1mR h0m hlogm
  dsimp only
  let k := Nat.floor ((1 / 100000 : ℝ) * (m : ℝ))
  have hnonneg : (0 : ℝ) ≤ (1 / 100000 : ℝ) * (m : ℝ) := by positivity
  have hfloor_le : (k : ℝ) ≤ (1 / 100000 : ℝ) * (m : ℝ) := Nat.floor_le hnonneg
  have hk1 : 1 ≤ k := by
    apply Nat.le_floor
    exact h1m
  have hkm : k ≤ m := by
    have hkR : (k : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast hkR
  have hk2 : 2 * k ≤ m := by
    have hkR : (2 * k : ℝ) ≤ (m : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hkR
  have hkge : (m : ℝ) / 200000 ≤ (k : ℝ) := by
    have hgt : (1 / 100000 : ℝ) * (m : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  have hmlog : Real.log ((m + 1 : ℕ) : ℝ) + (k : ℝ) * Real.log 600000 ≤
      (m : ℝ) / 1000 := by
    have hlog600 : Real.log 600000 ≤ 20 := log_600000_le_twenty
    have hlog600_nonneg : 0 ≤ Real.log 600000 := Real.log_nonneg (by norm_num)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hlogm' : Real.log ((m : ℝ) + 1) ≤ (2 / 5000 : ℝ) * (m : ℝ) := by
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := h1mR
      nlinarith
    have hlog_ge : Real.log ((m + 1 : ℕ) : ℝ) ≤ (2 / 5000 : ℝ) * (m : ℝ) := by
      rw [hcast]
      exact hlogm'
    have hklog : (k : ℝ) * Real.log 600000 ≤ (m : ℝ) / 5000 := by
      calc
        (k : ℝ) * Real.log 600000
            ≤ ((1 / 100000 : ℝ) * (m : ℝ)) * Real.log 600000 :=
              mul_le_mul_of_nonneg_right hfloor_le hlog600_nonneg
        _ ≤ ((1 / 100000 : ℝ) * (m : ℝ)) * 20 := by
              apply mul_le_mul_of_nonneg_left hlog600 (by positivity)
        _ = (m : ℝ) / 5000 := by ring
    linarith
  exact ⟨hk1, hkm, hk2, hkge, hmlog⟩

def Thm1ScaleOK (A Λ : ℝ) (m : ℕ) : Prop :=
  1000 ≤ m ∧
  Λ ≤ (m : ℝ) ∧
  4 * Λ ≤ (m : ℝ) ∧
  (800 : ℝ) * A ^ 2 ≤ (m : ℝ) ∧
  (2 : ℝ) * A ^ 2 ≤ (m : ℝ) ∧
  (2 ^ 100 * A ^ 2 : ℝ) ≤ (m : ℝ) ∧
  (1 ≤ Nat.floor ((1 / 100000 : ℝ) * (m : ℝ)) ∧
    Nat.floor ((1 / 100000 : ℝ) * (m : ℝ)) ≤ m ∧
    2 * Nat.floor ((1 / 100000 : ℝ) * (m : ℝ)) ≤ m ∧
    (m : ℝ) / 200000 ≤ (Nat.floor ((1 / 100000 : ℝ) * (m : ℝ)) : ℝ) ∧
    Real.log ((m + 1 : ℕ) : ℝ) +
        (Nat.floor ((1 / 100000 : ℝ) * (m : ℝ)) : ℝ) * Real.log 600000 ≤
      (m : ℝ) / 1000) ∧
  (∀ (P : ℕ) (E0 : Finset ℕ) (j : ℕ),
    2 ≤ P → (m : ℝ) ^ 2 / A ^ 2 ≤ (P : ℝ) →
    (∀ p ∈ E0, p.Prime) → (∀ p ∈ E0, P ≤ p) →
    (m : ℝ) ^ 2 / A ^ 2 ≤ (E0.card : ℝ) →
    j ≤ j0 m →
    ((smallD Λ m P j E0).card : ℝ) ≤
      Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ))))

lemma eventually_scale_ok {A Λ : ℝ} (hA : 1 ≤ A)
    (hΛ : 10 ^ 30 * A ^ 2 ≤ Λ) :
    ∀ᶠ m : ℕ in atTop, Thm1ScaleOK A Λ m := by
  have hsmall := small_eligible_eventually A Λ hA hΛ
  have hchoose := eventually_choose_floor_ok
  have h1000 : ∀ᶠ m : ℕ in atTop, 1000 ≤ m := eventually_ge_atTop 1000
  have hΛm : ∀ᶠ m : ℕ in atTop, Λ ≤ (m : ℝ) := eventually_nat_cast_ge Λ
  have h4Λm : ∀ᶠ m : ℕ in atTop, 4 * Λ ≤ (m : ℝ) := eventually_nat_cast_ge (4 * Λ)
  have h800 : ∀ᶠ m : ℕ in atTop, (800 : ℝ) * A ^ 2 ≤ (m : ℝ) :=
    eventually_nat_cast_ge ((800 : ℝ) * A ^ 2)
  have h2A : ∀ᶠ m : ℕ in atTop, (2 : ℝ) * A ^ 2 ≤ (m : ℝ) :=
    eventually_nat_cast_ge ((2 : ℝ) * A ^ 2)
  have hbigA : ∀ᶠ m : ℕ in atTop, (2 ^ 100 * A ^ 2 : ℝ) ≤ (m : ℝ) :=
    eventually_nat_cast_ge ((2 ^ 100 * A ^ 2 : ℝ))
  filter_upwards [h1000, hΛm, h4Λm, h800, h2A, hbigA, hchoose, hsmall] with m
    h1000m hΛm' h4Λm' h800m h2Am hbigAm hchoosem hsmallm
  refine ⟨h1000m, hΛm', h4Λm', h800m, h2Am, hbigAm, hchoosem, ?_⟩
  intro P E0 j hP2 hPbig hprime hPle hNbig hj
  have hmpos : 0 < m := by omega
  have hz : (2 : ℝ) ^ j ≤ (m : ℝ) ^ ((1 : ℝ) / 100) := z_rpow_le_of_j_le_j0 hmpos hj
  have helig := hsmallm P hP2 hPbig E0 hprime hPle hNbig j hz
  have hsub := smallD_subset_eligible Λ (m := m) (P := P) (j := j) (E := E0)
  have hcardR : ((smallD Λ m P j E0).card : ℝ) ≤
      ((eligibleFin E0 (Hsmall m j) (Usmall Λ P m) (rhoSmall j)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcardR.trans helig

lemma thm1_core {A Λ : ℝ} (hA : 1 ≤ A) (hΛ : 10 ^ 30 * A ^ 2 ≤ Λ)
    {m0 : ℕ}
    (hscale : ∀ m : ℕ, m0 ≤ m → Thm1ScaleOK A Λ m)
    (hgeom : Real.exp (-(1 / 1000 : ℝ) * (m0 : ℝ)) /
        (1 - Real.exp (-(1 / 1000 : ℝ))) < 1) :
    ∀ (N : ℕ) (E : Finset ℕ) (P : ℕ),
      E.card = N → (∀ p ∈ E, p.Prime) → P ∈ E → (∀ p ∈ E, P ≤ p) →
      (N : ℝ) ≤ (P : ℝ) →
      (∀ m : ℕ, m0 ≤ m → (m : ℝ) ≤ A * Real.sqrt (N : ℝ) →
          failureProb E (P : ℝ) (1 / Λ) m (1 / 100000) ≤
            Real.exp (-(1 / 1000 : ℝ) * (m : ℝ))) ∧
      (∃ l : List ℕ, l.Nodup ∧ l.toFinset = E ∧ l.length = N ∧
          ∀ m : ℕ, m0 ≤ m → (m : ℝ) ≤ A * Real.sqrt (N : ℝ) →
            GoodAt (P : ℝ) (1 / Λ) m (1 / 100000) l) := by
  intro N E P hEN hprime hPmem hPle hNP
  classical
  have hApos : 0 < A := by linarith
  have hΛpos : 0 < Λ := by
    have h10 : (0 : ℝ) < 10 ^ 30 := by norm_num
    have hA2 : 0 < A ^ 2 := sq_pos_of_pos hApos
    have : 0 < 10 ^ 30 * A ^ 2 := mul_pos h10 hA2
    linarith
  have hbase_bounds : ∀ m : ℕ, m0 ≤ m → (m : ℝ) ≤ A * Real.sqrt (N : ℝ) →
      (m : ℝ) ^ 2 / A ^ 2 ≤ (N : ℝ) ∧ m ≤ N ∧ 0 < m ∧
        (m : ℝ) ≤ (m : ℝ) ^ 2 / A ^ 2 := by
    intro m hm0m hmA
    have hsc := hscale m hm0m
    dsimp [Thm1ScaleOK] at hsc
    rcases hsc with ⟨h1000, hΛm, h4Λm, h800A, h2A, hbigA, hkpart, hsmall⟩
    have hmpos : 0 < m := by omega
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hmRnonneg : (0 : ℝ) ≤ (m : ℝ) := le_of_lt hmR
    have hsq : (m : ℝ) ^ 2 ≤ (A * Real.sqrt (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hmRnonneg hmA 2
    have hsqrt : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg N)
    have hdiv : (m : ℝ) ^ 2 / A ^ 2 ≤ (N : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hApos)]
      nlinarith [hsq, hsqrt]
    have hm_le_div : (m : ℝ) ≤ (m : ℝ) ^ 2 / A ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hApos)]
      have hA2_le_m : A ^ 2 ≤ (m : ℝ) := by nlinarith [h2A, sq_nonneg A]
      have hmul : (A ^ 2) * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hA2_le_m hmRnonneg
      nlinarith [hmul]
    have hm_le_N_R : (m : ℝ) ≤ (N : ℝ) := le_trans hm_le_div hdiv
    have hm_le_N : m ≤ N := by exact_mod_cast hm_le_N_R
    exact ⟨hdiv, hm_le_N, hmpos, hm_le_div⟩
  have hfail : ∀ m : ℕ, m0 ≤ m → (m : ℝ) ≤ A * Real.sqrt (N : ℝ) →
      failureProb E (P : ℝ) (1 / Λ) m (1 / 100000) ≤
        Real.exp (-(1 / 1000 : ℝ) * (m : ℝ)) := by
    intro m hm0m hmA
    let k := Nat.floor ((1 / 100000 : ℝ) * (m : ℝ))
    let T := Tcard A m
    have hsc := hscale m hm0m
    dsimp [Thm1ScaleOK] at hsc
    rcases hsc with ⟨h1000, hΛm, h4Λm, h800A, h2A, hbigA, hkpart, hsmall⟩
    rcases hbase_bounds m hm0m hmA with ⟨hdivN, hmN, hmpos, hm_le_div⟩
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hk1 : 1 ≤ k := hkpart.1
    have hkm : k ≤ m := hkpart.2.1
    have hk2 : 2 * k ≤ m := hkpart.2.2.1
    have hkge : (m : ℝ) / 200000 ≤ (k : ℝ) := hkpart.2.2.2.1
    have hmlog : Real.log ((m + 1 : ℕ) : ℝ) + (k : ℝ) * Real.log 600000 ≤
        (m : ℝ) / 1000 := hkpart.2.2.2.2
    have hNbigE : (m : ℝ) ^ 2 / A ^ 2 ≤ (E.card : ℝ) := by
      rw [hEN]
      exact hdivN
    have hPbig : (m : ℝ) ^ 2 / A ^ 2 ≤ (P : ℝ) := le_trans hdivN hNP
    have hTge : (m : ℝ) ^ 2 / A ^ 2 ≤ (T : ℝ) := le_Tcard A m
    have hTle : (T : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      have hnat := Tcard_le_two_m_sq (C0 := A) hA (by omega : 1 ≤ m)
      have hcast : ((2 * m ^ 2 : ℕ) : ℝ) = 2 * (m : ℝ) ^ 2 := by
        push_cast
        ring
      rw [← hcast]
      exact_mod_cast hnat
    have hTN_E : T ≤ E.card := by
      rw [hEN]
      dsimp [T, Tcard]
      rw [Nat.ceil_le]
      exact hdivN
    have h2m_div : (2 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 / A ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hApos)]
      have hmul : (2 * A ^ 2) * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right h2A (le_of_lt hmR)
      nlinarith [hmul]
    have h2mT : 2 * m ≤ T := by
      have hR : ((2 * m : ℕ) : ℝ) ≤ (T : ℝ) := by
        push_cast
        exact le_trans h2m_div hTge
      exact_mod_cast hR
    have h800le : (800 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 / A ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hApos)]
      have hmul : ((800 : ℝ) * A ^ 2) * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right h800A (le_of_lt hmR)
      nlinarith [hmul]
    have hP800 : (800 : ℝ) * (m : ℝ) ≤ (P : ℝ) := le_trans h800le hPbig
    have hcardD : ∀ E0 : Finset ℕ, (∀ p ∈ E0, p.Prime) →
        (∀ p ∈ E0, P ≤ p) →
        (m : ℝ) ^ 2 / A ^ 2 ≤ (E0.card : ℝ) →
        ∀ j, j ≤ P312III.j0 m →
          ((smallD Λ m P j E0).card : ℝ) ≤
            Real.exp (1000 * ((m : ℝ) / Λ) * (1 + (j : ℝ))) := by
      intro E0 hprime0 hPle0 hNbig0 j hj
      exact hsmall P E0 j (hprime P hPmem).two_le hPbig hprime0 hPle0 hNbig0 hj
    have hres := failureProb_le_exp (C0 := A) (Λ := Λ) (m := m) (P := P)
      (N := N) (T := T) (k := k) (E := E) (eps := (1 / 100000 : ℝ))
      hEN hmN hA hΛ hΛm hmpos h4Λm hbigA hPbig hP800 hprime hPle hNbigE
      hTge hTle hTN_E h2mT (by norm_num) (by norm_num) rfl hk1 hkm hk2 hkge
      hmlog hcardD (by omega : 250 ≤ m)
    simpa [k, T] using hres
  have hord_pos : (0 : ℝ) < ((orderings E).card : ℝ) := by
    rw [orderings_card, hEN]
    have hpos : 0 < N.factorial := Nat.factorial_pos N
    exact_mod_cast hpos
  let I : Finset ℕ := Finset.Icc m0 (Nat.floor (A * Real.sqrt (N : ℝ)))
  let Bad : ℕ → Finset (List ℕ) := fun m =>
    (orderings E).filter (fun l => ¬ GoodAt (P : ℝ) (1 / Λ) m (1 / 100000) l)
  have hBound_m : ∀ m ∈ I, ((Bad m).card : ℝ) ≤
      ((orderings E).card : ℝ) * Real.exp (-(1 / 1000 : ℝ) * (m : ℝ)) := by
    intro m hmI
    rw [Finset.mem_Icc] at hmI
    have hm0m : m0 ≤ m := hmI.1
    have hmfloor : m ≤ Nat.floor (A * Real.sqrt (N : ℝ)) := hmI.2
    have hx_nonneg : (0 : ℝ) ≤ A * Real.sqrt (N : ℝ) :=
      mul_nonneg (le_of_lt hApos) (Real.sqrt_nonneg _)
    have hmA : (m : ℝ) ≤ A * Real.sqrt (N : ℝ) := by
      have h1 : (m : ℝ) ≤ (Nat.floor (A * Real.sqrt (N : ℝ)) : ℝ) := by
        exact_mod_cast hmfloor
      exact h1.trans (Nat.floor_le hx_nonneg)
    have hprob := hfail m hm0m hmA
    have hdiv_eq : failureProb E (P : ℝ) (1 / Λ) m (1 / 100000) =
        ((Bad m).card : ℝ) / ((orderings E).card : ℝ) := by
      dsimp [failureProb, Bad]
    rw [hdiv_eq] at hprob
    have hmul := (div_le_iff₀ hord_pos).mp hprob
    calc
      ((Bad m).card : ℝ)
          ≤ Real.exp (-(1 / 1000 : ℝ) * (m : ℝ)) * ((orderings E).card : ℝ) := hmul
      _ = ((orderings E).card : ℝ) * Real.exp (-(1 / 1000 : ℝ) * (m : ℝ)) := by ring
  have hsum_bad_le : ((I.biUnion Bad).card : ℝ) ≤
      ((orderings E).card : ℝ) *
        (∑ m ∈ I, Real.exp (-(1 / 1000 : ℝ) * (m : ℝ))) := by
    have hcard_nat : (I.biUnion Bad).card ≤ ∑ m ∈ I, (Bad m).card :=
      Finset.card_biUnion_le
    calc
      ((I.biUnion Bad).card : ℝ)
          ≤ ((∑ m ∈ I, (Bad m).card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = ∑ m ∈ I, ((Bad m).card : ℝ) := by simp
      _ ≤ ∑ m ∈ I, (((orderings E).card : ℝ) *
            Real.exp (-(1 / 1000 : ℝ) * (m : ℝ))) :=
          Finset.sum_le_sum hBound_m
      _ = ((orderings E).card : ℝ) *
            (∑ m ∈ I, Real.exp (-(1 / 1000 : ℝ) * (m : ℝ))) := by
          rw [Finset.mul_sum]
  have hI_le : (∑ m ∈ I, Real.exp (-(1 / 1000 : ℝ) * (m : ℝ))) ≤
      Real.exp (-(1 / 1000 : ℝ) * (m0 : ℝ)) /
        (1 - Real.exp (-(1 / 1000 : ℝ))) := by
    dsimp [I]
    exact sum_Icc_exp_neg_le m0 (Nat.floor (A * Real.sqrt (N : ℝ)))
  have hsum_lt_one : (∑ m ∈ I, Real.exp (-(1 / 1000 : ℝ) * (m : ℝ))) < 1 :=
    lt_of_le_of_lt hI_le hgeom
  have hunion_lt : ((I.biUnion Bad).card : ℝ) < ((orderings E).card : ℝ) := by
    calc
      ((I.biUnion Bad).card : ℝ)
          ≤ ((orderings E).card : ℝ) *
              (∑ m ∈ I, Real.exp (-(1 / 1000 : ℝ) * (m : ℝ))) := hsum_bad_le
      _ < ((orderings E).card : ℝ) * 1 :=
          mul_lt_mul_of_pos_left hsum_lt_one hord_pos
      _ = ((orderings E).card : ℝ) := by ring
  have hexists : ∃ l ∈ orderings E, l ∉ I.biUnion Bad := by
    by_contra h
    have hsub : orderings E ⊆ I.biUnion Bad := by
      intro l hl
      by_contra hlnot
      exact h ⟨l, hl, hlnot⟩
    have hcard_le : (orderings E).card ≤ (I.biUnion Bad).card :=
      Finset.card_le_card hsub
    have hreal : ((orderings E).card : ℝ) ≤ ((I.biUnion Bad).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  obtain ⟨l, hlmem, hlnot⟩ := hexists
  have hl_nodup : l.Nodup := (mem_orderings_iff.mp hlmem).1
  have hl_to : l.toFinset = E := (mem_orderings_iff.mp hlmem).2
  have hl_len : l.length = N := by rw [length_eq_of_mem_orderings hlmem, hEN]
  refine ⟨hfail, l, hl_nodup, hl_to, hl_len, ?_⟩
  intro m hm0m hmA
  have hmfloor : m ≤ Nat.floor (A * Real.sqrt (N : ℝ)) := Nat.le_floor hmA
  have hmI : m ∈ I := Finset.mem_Icc.mpr ⟨hm0m, hmfloor⟩
  by_contra hbad
  have hlbad : l ∈ Bad m := Finset.mem_filter.mpr ⟨hlmem, hbad⟩
  exact hlnot (Finset.mem_biUnion.mpr ⟨m, hmI, hlbad⟩)

lemma eventually_geom_ratio_lt_one :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (-(1 / 1000 : ℝ) * (m : ℝ)) /
        (1 - Real.exp (-(1 / 1000 : ℝ))) < 1 := by
  let r : ℝ := Real.exp (-(1 / 1000 : ℝ))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    norm_num
  have hlim_pow : Tendsto (fun m : ℕ => r ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
      rw [abs_of_pos hr0]
      exact hr1)
  have hlim : Tendsto (fun m : ℕ =>
      Real.exp (-(1 / 1000 : ℝ) * (m : ℝ)) /
        (1 - Real.exp (-(1 / 1000 : ℝ)))) atTop (nhds 0) := by
    have hfun : (fun m : ℕ => Real.exp (-(1 / 1000 : ℝ) * (m : ℝ)) /
        (1 - Real.exp (-(1 / 1000 : ℝ)))) =
        (fun m : ℕ => r ^ m / (1 - r)) := by
      funext m
      dsimp [r]
      rw [exp_neg_thousand_pow m]
    rw [hfun]
    have hdiv := hlim_pow.div_const (1 - r)
    simpa using hdiv
  exact hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))

theorem thm1 : Thm1 := by
  intro C0 hC0
  let A : ℝ := max C0 1
  have hA1 : 1 ≤ A := le_max_right C0 1
  have hAC0 : C0 ≤ A := le_max_left C0 1
  have hApos : 0 < A := by linarith
  let Λ : ℝ := 10 ^ 30 * A ^ 2
  have hΛ : 10 ^ 30 * A ^ 2 ≤ Λ := le_refl _
  have hΛpos : 0 < Λ := by
    dsimp [Λ]
    positivity
  refine ⟨1 / Λ, by positivity, 1 / 1000, by norm_num,
    1 / 100000, by norm_num, ?_⟩
  have hscale_ev : ∀ᶠ m : ℕ in atTop, Thm1ScaleOK A Λ m :=
    eventually_scale_ok (A := A) (Λ := Λ) hA1 hΛ
  have hboth := hscale_ev.and eventually_geom_ratio_lt_one
  rw [Filter.eventually_atTop] at hboth
  obtain ⟨m0, hm0⟩ := hboth
  refine ⟨m0, 1, le_refl 1, ?_⟩
  intro N hN E hEN hprime P hPmem hPle hNP
  have hscale : ∀ m : ℕ, m0 ≤ m → Thm1ScaleOK A Λ m :=
    fun m hm => (hm0 m hm).1
  have hgeom : Real.exp (-(1 / 1000 : ℝ) * (m0 : ℝ)) /
      (1 - Real.exp (-(1 / 1000 : ℝ))) < 1 :=
    (hm0 m0 (le_refl m0)).2
  have hcore := thm1_core (A := A) (Λ := Λ) hA1 hΛ hscale hgeom
    N E P hEN hprime hPmem hPle hNP
  constructor
  · obtain ⟨l, hnodup, hto, hlen, hgood⟩ := hcore.2
    refine ⟨l, hnodup, hto, hlen, ?_⟩
    intro m hm0m hmC0
    apply hgood m hm0m
    exact hmC0.trans (mul_le_mul_of_nonneg_right hAC0 (Real.sqrt_nonneg _))
  · intro m hm0m hmC0
    have hb := hcore.1 m hm0m
      (hmC0.trans (mul_le_mul_of_nonneg_right hAC0 (Real.sqrt_nonneg _)))
    convert hb using 2
    ring

end

end P312III
