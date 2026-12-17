module

public import P312II.DegreeMono
public import P312II.PolyPull
public import P312II.ParityRankSum
public import P312II.ShrinkGroup
public import P312II.ShrinkRowAux
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

/-! Lemma 5.1: one-step parity-class shrink of an admissible table. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

lemma exists_shrink (T : TableData) {x y : ℝ} (hAdm : T.Admissible x y)
    (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) {u M D n B : ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hr4 : 4 ≤ Hd T T.P d)
    (hu : 4 * (x ^ 2) ^ 2 < (2 : ℝ) ^ u)
    (hM : 100 * (d : ℝ) * Real.log x ≤ (M : ℝ))
    (hMu : 0 < 2 * (M + u))
    (hDdeg : d + 2 * (M + u) ≤ D)
    (hrestrict : ∀ I ⊆ T.P, (n : ℝ) ≤ (I.card : ℝ) →
        Hd T T.P d < 2 * Hd T I d)
    (hB : ∀ p ∈ T.P, ∀ q ∈ T.Q, ∀ q' ∈ T.Q,
        (T.v p q - T.v p q').natAbs ≤ B)
    (hgap : (n : ℝ) * (shrinkE (Hd T T.P d) (Hd T T.P D) : ℝ) < (T.P.card : ℝ))
    (hodd : ∀ p ∈ T.P, p ≠ 2) :
    ∃ T' : TableData, T'.Admissible x y ∧ T'.P ⊆ T.P ∧
      T.P.card ≤ T'.P.card + n * shrinkE (Hd T T.P d) (Hd T T.P D) ∧
      tableA T - tableA T' ≤ (shrinkE (Hd T T.P d) (Hd T T.P D) : ℝ) ∧
      (∀ b : ℕ, 1 ≤ b → Hd T' T'.P b ≤ Hd T T.P b) ∧
      (∀ p ∈ T'.P, ∀ q ∈ T'.Q, ∀ q' ∈ T'.Q,
        (T'.v p q - T'.v p q').natAbs ≤ B / 2) := by
  classical
  let r := Hd T T.P d
  let h := Hd T T.P D
  let e := shrinkE r h
  let t := r / 2
  obtain ⟨c, hc⟩ := exists_hash_separating T hAdm hu
  let w : (Fin u → ZMod 2) → ℕ := fun s => Hd T (parityClass T c x s) d
  let K : Finset (Fin u → ZMod 2) := Finset.univ.filter (fun s => t < 2 * w s)
  let Ssmall : Finset (Fin u → ZMod 2) := Finset.univ.filter (fun s => 2 * w s ≤ t)
  have hsum : (∑ s : Fin u → ZMod 2, w s) ≤ 2 * h :=
    sum_Hd_parityClass_le T hAdm hx hL d M D u hd hM hMu hDdeg c
  have htpos : 0 < t := by dsimp [t, r]; omega
  have hsumK : ∑ s ∈ K, w s ≤ 2 * h := by
    calc ∑ s ∈ K, w s ≤ ∑ s : Fin u → ZMod 2, w s := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
          intro s hs hns; exact Nat.zero_le _
      _ ≤ 2 * h := hsum
  have hrle_tN : r ≤ 3 * t := by dsimp [t]; omega
  have hrle_t : (r : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast hrle_tN
  have hk_le : (K.card : ℝ) ≤ 12 * (h : ℝ) / (r : ℝ) := by
    have hterm : ∀ s ∈ K, t + 1 ≤ 2 * w s := by
      intro s hs
      have hs' : t < 2 * w s := (Finset.mem_filter.mp hs).2
      omega
    have hsumineq : ∑ s ∈ K, (t + 1) ≤ 2 * ∑ s ∈ K, w s := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun s hs => hterm s hs)
    have hsumineq' : K.card * (t + 1) ≤ 4 * h := by
      rw [Finset.sum_const, nsmul_eq_mul] at hsumineq
      nlinarith
    have hr0 : 0 < r := by omega
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
    have ht1pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hcoef : 4 * (h : ℝ) ≤ (12 * (h : ℝ) / (r : ℝ)) * ((t : ℝ) + 1) := by
      have hle : (r : ℝ) / 3 ≤ (t : ℝ) + 1 := by linarith
      have hpos : 0 ≤ 12 * (h : ℝ) / (r : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hle hpos
      have hrhs : 12 * (h : ℝ) / (r : ℝ) * ((r : ℝ) / 3) = 4 * (h : ℝ) := by
        field_simp
        ring
      rw [hrhs] at hm
      exact hm
    have hkcast : (K.card : ℝ) * ((t : ℝ) + 1) ≤ 4 * (h : ℝ) := by
      exact_mod_cast hsumineq'
    by_contra hgt
    have hgt' : 12 * (h : ℝ) / (r : ℝ) < (K.card : ℝ) := lt_of_not_ge hgt
    have hm := mul_lt_mul_of_pos_right hgt' ht1pos
    linarith
  have hk_e : K.card + 1 ≤ e := by
    have h1 : (K.card : ℝ) + 1 ≤ (e : ℝ) := by
      have := shrinkE_bound (h := h) (show 4 ≤ r from hr4)
      linarith
    exact_mod_cast h1
  have hKprop : ∀ s ∈ K, t < 2 * w s := by
    intro s hs; exact (Finset.mem_filter.mp hs).2
  have hsmall_prop : ∀ s ∈ Ssmall, 2 * w s ≤ t := by
    intro s hs; exact (Finset.mem_filter.mp hs).2
  have hsmall_w : ∀ s ∈ Ssmall, w s ≤ t / 2 := by
    intro s hs; have := hsmall_prop s hs; omega
  obtain ⟨G, hGsub, hGdisj, hGcov, hGcard⟩ :=
    exists_small_grouping Ssmall w t htpos hsmall_w
  have hsumSmall : ∑ s ∈ Ssmall, w s ≤ 2 * h := by
    calc ∑ s ∈ Ssmall, w s ≤ ∑ s : Fin u → ZMod 2, w s := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ssmall)
          intro s hs hns; exact Nat.zero_le _
      _ ≤ 2 * h := hsum
  have hG_e : G.card ≤ e := by
    have hr0 : 0 < r := by omega
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
    have hden : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
    have hdivcast : ((2 * ∑ s ∈ Ssmall, w s) / t : ℕ) ≤ (2 * (∑ s ∈ Ssmall, w s : ℕ) : ℝ) / (t : ℝ) := by
      have h := Nat.cast_div_le (α := ℝ) (m := 2 * ∑ s ∈ Ssmall, w s) (n := t)
      simpa [Nat.cast_mul] using h
    have hsumR : (∑ s ∈ Ssmall, w s : ℕ) ≤ 2 * h := hsumSmall
    have hsumRreal : ((∑ s ∈ Ssmall, w s : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hsumR
    have hGboundR : (G.card : ℝ) ≤ 1 + (2 * (∑ s ∈ Ssmall, w s : ℕ) : ℝ) / (t : ℝ) := by
      have hc := hGcard
      calc (G.card : ℝ) ≤ (1 + (2 * ∑ s ∈ Ssmall, w s) / t : ℕ) := by exact_mod_cast hc
        _ = 1 + (((2 * ∑ s ∈ Ssmall, w s) / t : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ 1 + (2 * (∑ s ∈ Ssmall, w s : ℕ) : ℝ) / (t : ℝ) := by linarith
    have hratio : (2 * (∑ s ∈ Ssmall, w s : ℕ) : ℝ) / (t : ℝ) ≤ 12 * (h : ℝ) / (r : ℝ) := by
      have hnum : (2 * (∑ s ∈ Ssmall, w s : ℕ) : ℝ) ≤ 4 * (h : ℝ) := by linarith
      rw [div_le_div_iff₀ hden hrpos]
      have hnr : (2 * (∑ s ∈ Ssmall, w s : ℕ) : ℝ) * (r : ℝ) ≤
          4 * (h : ℝ) * (r : ℝ) := by
        exact mul_le_mul_of_nonneg_right hnum (le_of_lt hrpos)
      have hrt : (h : ℝ) * (r : ℝ) ≤ (h : ℝ) * (3 * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hrle_t (by positivity)
      nlinarith
    have hGreal : (G.card : ℝ) ≤ (e : ℝ) := by
      have hEB := shrinkE_bound (h := h) (show 4 ≤ r from hr4)
      dsimp [e]
      linarith [hGboundR, hratio, hEB]
    exact_mod_cast hGreal
  let classCols : (Fin u → ZMod 2) → Finset ℕ := fun s => parityClass T c x s
  let groupCols : Finset (Fin u → ZMod 2) → Finset ℕ := fun g => g.biUnion classCols
  let Pdrop : Finset ℕ := G.biUnion groupCols
  let P1 : Finset ℕ := T.P \ Pdrop
  have hgroup_sub : ∀ g ∈ G, groupCols g ⊆ T.P := by
    intro g hg p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨s, hs, hps⟩ := hp
    exact (parityClass_subset T c x s) hps
  have hPdrop_sub : Pdrop ⊆ T.P := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨g, hg, hpg⟩ := hp
    exact hgroup_sub g hg hpg
  have hP1sub : P1 ⊆ T.P := by
    intro p hp; exact (Finset.mem_sdiff.mp hp).1
  have hgroup_lt : ∀ g ∈ G, (groupCols g).card < n := by
    intro g hg
    by_contra hge
    have hgeR : (n : ℝ) ≤ ((groupCols g).card : ℝ) := by exact_mod_cast le_of_not_gt hge
    have hrlt := hrestrict (groupCols g) (hgroup_sub g hg) hgeR
    have hle : Hd T (groupCols g) d ≤ ∑ s ∈ g, w s :=
      Hd_biUnion_le T g classCols d
    have hgw : ∑ s ∈ g, w s ≤ t := (hGsub g hg).2.2
    have h2t : 2 * t ≤ r := by dsimp [t]; omega
    omega
  have hdrop_le : Pdrop.card ≤ G.card * n := by
    calc Pdrop.card ≤ ∑ g ∈ G, (groupCols g).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _g ∈ G, n := Finset.sum_le_sum (fun g hg => le_of_lt (hgroup_lt g hg))
      _ = G.card * n := by simp
  have hTPdrop : T.P.card ≤ P1.card + Pdrop.card :=
    Finset.card_le_card_sdiff_add_card
  have hcol_loss : T.P.card ≤ P1.card + n * e := by
    calc T.P.card ≤ P1.card + Pdrop.card := hTPdrop
      _ ≤ P1.card + G.card * n := Nat.add_le_add_left hdrop_le _
      _ ≤ P1.card + e * n := Nat.add_le_add_left (Nat.mul_le_mul_right n hG_e) _
      _ = P1.card + n * e := by rw [mul_comm]
  have hP1cardpos : 0 < P1.card := by
    have hlt : n * e < T.P.card := by exact_mod_cast hgap
    omega
  have hP1nonempty : P1.Nonempty := Finset.card_pos.mp hP1cardpos
  have hclassK : ∀ p ∈ P1, hashSig T c x p ∈ K := by
    intro p hp
    have hpT : p ∈ T.P := hP1sub hp
    have hpn : p ∉ Pdrop := (Finset.mem_sdiff.mp hp).2
    have hsnot : hashSig T c x p ∉ Ssmall := by
      intro hsS
      obtain ⟨g, hg, hsg⟩ := hGcov (hashSig T c x p) hsS
      have hpc : p ∈ classCols (hashSig T c x p) := by
        rw [mem_parityClass]; exact ⟨hpT, rfl⟩
      have : p ∈ groupCols g := Finset.mem_biUnion.mpr ⟨hashSig T c x p, hsg, hpc⟩
      exact hpn (Finset.mem_biUnion.mpr ⟨g, hg, this⟩)
    have hlt : t < 2 * w (hashSig T c x p) := by
      have := hsmall_prop (hashSig T c x p)
      simp only [Ssmall, Finset.mem_filter, Finset.mem_univ, true_and] at hsnot
      omega
    exact (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  let rep : (Fin u → ZMod 2) → ℕ := fun s =>
    if hs : (parityClass T c x s).Nonempty then hs.choose else 0
  have hrep_mem : ∀ s ∈ K, rep s ∈ parityClass T c x s := by
    intro s hs
    have hwpos : 0 < w s := by
      have := hKprop s hs; omega
    have hcardpos : 0 < (parityClass T c x s).card := lt_of_lt_of_le hwpos (Hd_le_card T _ d)
    have hnon : (parityClass T c x s).Nonempty := Finset.card_pos.mp hcardpos
    have : rep s = hnon.choose := by simp [rep, hnon]
    rw [this]
    exact hnon.choose_spec
  have hentry_parity : ∀ s ∈ K, ∀ p ∈ parityClass T c x s, ∀ q : T.Q,
      (T.v p q.val : ZMod 2) = (T.v (rep s) q.val : ZMod 2) := by
    intro s hs p hp q
    have hpT : p ∈ T.P := parityClass_subset T c x s hp
    have hrepT : rep s ∈ T.P := parityClass_subset T c x s (hrep_mem s hs)
    have hps : hashSig T c x p = s := (mem_parityClass T c x s p).mp hp |>.2
    have hrs : hashSig T c x (rep s) = s := (mem_parityClass T c x s (rep s)).mp (hrep_mem s hs) |>.2
    have hsig : hashSig T c x p = hashSig T c x (rep s) := by rw [hps, hrs]
    have hvec := (hc p hpT (rep s) hrepT).mp hsig
    exact congrFun hvec q
  let recColor : T.Q → (ZMod 2 × (K → ZMod 2)) := fun q =>
    ((q.val : ZMod 2), fun s => (T.v (rep s) q.val : ZMod 2))
  obtain ⟨c0, hc0⟩ := exists_fiber_card_ge recColor
  let QselT : Finset T.Q := Finset.univ.filter (fun q => recColor q = c0)
  let Qsel : Finset ℕ := QselT.image Subtype.val
  have hTQpos : 0 < T.Q.card := Finset.card_pos.mpr (TableData.admissible_Q hAdm)
  have hcolcard : Fintype.card (ZMod 2 × (K → ZMod 2)) = 2 ^ (K.card + 1) := by
    simp [Fintype.card_prod, ZMod.card, pow_add, mul_comm]
  have hQselTcard : T.Q.card ≤ 2 ^ (K.card + 1) * QselT.card := by
    have hh := hc0
    rw [hcolcard] at hh
    rw [Fintype.card_coe] at hh
    exact hh
  have hQselTpos : 0 < QselT.card := by
    by_contra hnot
    have hzero : QselT.card = 0 := by omega
    rw [hzero, mul_zero] at hQselTcard
    omega
  have hQselTNE : QselT.Nonempty := Finset.card_pos.mp hQselTpos
  have hQselNE : Qsel.Nonempty := hQselTNE.image Subtype.val
  have hrecpar : ∀ q ∈ QselT, ∀ q' ∈ QselT,
      (q.val : ZMod 2) = (q'.val : ZMod 2) := by
    intro q hq q' hq'
    have hqrec : recColor q = c0 := (Finset.mem_filter.mp hq).2
    have hq'rec : recColor q' = c0 := (Finset.mem_filter.mp hq').2
    have hpair : recColor q = recColor q' := hqrec.trans hq'rec.symm
    have hfmt := congrArg Prod.fst hpair
    simpa [recColor] using hfmt
  let qstar : ℕ := Qsel.min' hQselNE
  have hqstar_mem_sel : qstar ∈ Qsel := Finset.min'_mem Qsel hQselNE
  have hqstar_le : ∀ q ∈ Qsel, qstar ≤ q := fun q hq => Finset.min'_le Qsel q hq
  have hqstar_leT : ∀ q ∈ QselT, qstar ≤ q.val := by
    intro q hq
    exact hqstar_le q.val (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  obtain ⟨qstarT, hqstarT_mem, hqstarT_val⟩ : ∃ qs : T.Q, qs ∈ QselT ∧ qs.val = qstar := by
    have hm := Finset.mem_image.mp hqstar_mem_sel
    simpa [Qsel] using hm
  let half : T.Q → ℕ := fun q => (q.val - qstar) / 2
  let Qnew : Finset ℕ := QselT.image half
  have hhalf_inj : ∀ q ∈ QselT, ∀ q' ∈ QselT, half q = half q' → q = q' := by
    intro q hq q' hq' heq
    apply Subtype.ext
    have hpar := hrecpar q hq q' hq'
    have hqsq := hqstar_leT q hq
    have hq'sq := hqstar_leT q' hq'
    dsimp [half] at heq
    by_cases hle : q.val ≤ q'.val
    · have heven : (2 : ℕ) ∣ q'.val - q.val := two_dvd_sub_of_zmod_eq hle hpar.symm
      obtain ⟨t, ht⟩ := heven
      omega
    · have hle' : q'.val ≤ q.val := by omega
      have heven : (2 : ℕ) ∣ q.val - q'.val := two_dvd_sub_of_zmod_eq hle' hpar
      obtain ⟨t, ht⟩ := heven
      omega
  have hQnew_card : Qnew.card = QselT.card := by
    dsimp [Qnew]
    exact Finset.card_image_of_injOn (by
      intro q hq q' hq' heq
      exact hhalf_inj q hq q' hq' heq)
  have hQnew_pos : 0 < Qnew.card := by rw [hQnew_card]; exact hQselTpos
  have hQnewNE : Qnew.Nonempty := Finset.card_pos.mp hQnew_pos
  let qdefault : T.Q := ⟨(TableData.admissible_Q hAdm).choose, (TableData.admissible_Q hAdm).choose_spec⟩
  let parent : ℕ → T.Q := fun q' =>
    if h : ∃ q : T.Q, q ∈ QselT ∧ half q = q' then h.choose else qdefault
  have hparent_mem : ∀ q' ∈ Qnew, parent q' ∈ QselT := by
    intro q' hq'
    have h : ∃ q : T.Q, q ∈ QselT ∧ half q = q' := by
      simpa [Qnew] using hq'
    have hp : parent q' = h.choose := by
      dsimp [parent]; rw [dite_eq_left h]
    rw [hp]
    exact (Classical.choose_spec h).1
  have hparent_half : ∀ q' ∈ Qnew, half (parent q') = q' := by
    intro q' hq'
    have h : ∃ q : T.Q, q ∈ QselT ∧ half q = q' := by
      simpa [Qnew] using hq'
    have hp : parent q' = h.choose := by
      dsimp [parent]; rw [dite_eq_left h]
    rw [hp]
    exact (Classical.choose_spec h).2
  have hpar_entry : ∀ p ∈ P1, ∀ q ∈ QselT, ∀ q' ∈ QselT,
      (T.v p q.val : ZMod 2) = (T.v p q'.val : ZMod 2) := by
    intro p hp q hq q' hq'
    have hqrec : recColor q = c0 := (Finset.mem_filter.mp hq).2
    have hq'rec : recColor q' = c0 := (Finset.mem_filter.mp hq').2
    have hpair : recColor q = recColor q' := hqrec.trans hq'rec.symm
    have hfun : (fun s : K => (T.v (rep s) q.val : ZMod 2)) =
        (fun s : K => (T.v (rep s) q'.val : ZMod 2)) := congrArg Prod.snd hpair
    have hsp := hclassK p hp
    let sk : K := ⟨hashSig T c x p, hsp⟩
    have hval := congrFun hfun sk
    have hpmem : p ∈ parityClass T c x (hashSig T c x p) := by
      rw [mem_parityClass]; exact ⟨hP1sub hp, rfl⟩
    have h1 := hentry_parity (hashSig T c x p) hsp p hpmem q
    have h2 := hentry_parity (hashSig T c x p) hsp p hpmem q'
    have hval' : (T.v (rep (hashSig T c x p)) q.val : ZMod 2) =
        (T.v (rep (hashSig T c x p)) q'.val : ZMod 2) := by
      simpa [sk] using hval
    rw [h1, h2]
    exact hval'
  have hvdiv : ∀ p ∈ P1, ∀ q' ∈ Qnew,
      ∃ z : ℤ, T.v p (parent q').val - T.v p qstar = 2 * z := by
    intro p hp q' hq'
    have hq0 := hparent_mem q' hq'
    have hpar := hpar_entry p hp qstarT hqstarT_mem (parent q') hq0
    rw [hqstarT_val] at hpar
    have hzero : ((T.v p (parent q').val - T.v p qstar : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [hpar]
      ring
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (T.v p (parent q').val - T.v p qstar) 2).mp hzero
    obtain ⟨z, hz⟩ := hdvd
    exact ⟨z, by omega⟩
  let vnew : ℕ → ℕ → ℤ := fun p q' =>
    if h : ∃ z : ℤ, T.v p (parent q').val - T.v p qstar = 2 * z then h.choose else 0
  have hvnew_spec : ∀ p ∈ P1, ∀ q' ∈ Qnew,
      T.v p (parent q').val - T.v p qstar = 2 * vnew p q' := by
    intro p hp q' hq'
    have h := hvdiv p hp q' hq'
    have hv : vnew p q' = h.choose := by
      dsimp [vnew]; rw [dite_eq_left h]
    rw [hv]
    exact Classical.choose_spec h
  let T' : TableData := ⟨P1, Qnew, vnew⟩
  have hT'Adm : T'.Admissible x y := by
    refine ⟨hP1nonempty, ?_, ?_, ?_, ?_, ?_⟩
    · have hc : Qnew.Nonempty := hQnewNE
      exact hc
    · have hcard : (P1.card : ℝ) ≤ (T.P.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hP1sub
      exact hcard.trans (TableData.admissible_cardP hAdm)
    · intro p hp
      exact ⟨TableData.admissible_prime hAdm (hP1sub hp), TableData.admissible_col hAdm (hP1sub hp)⟩
    · intro q' hq'
      change q' ∈ Qnew at hq'
      obtain ⟨q, hq, hqq'⟩ := Finset.mem_image.mp hq'
      have hqst := hqstar_leT q hq
      constructor
      · rw [← hqq']
        dsimp [half]
        omega
      · have hqle : q' ≤ q.val := by
          rw [← hqq']
          dsimp [half]
          omega
        have hqleR : (q' : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hqle
        exact hqleR.trans (TableData.admissible_row hAdm q.property).2
    · intro p hp q' hq'
      change q' ∈ Qnew at hq'
      have hpT : p ∈ T.P := hP1sub hp
      let q0 : T.Q := parent q'
      have hq0mem : q0 ∈ QselT := by simpa [q0] using hparent_mem q' hq'
      have hq0half : half q0 = q' := by simpa [q0] using hparent_half q' hq'
      have hq0le : qstar ≤ q0.val := hqstar_leT q0 hq0mem
      have hq0par : (q0.val : ZMod 2) = (qstar : ZMod 2) := by
        have hh := hrecpar q0 hq0mem qstarT hqstarT_mem
        rwa [hqstarT_val] at hh
      have heven : (2 : ℕ) ∣ q0.val - qstar := two_dvd_sub_of_zmod_eq hq0le hq0par
      have hhalf0 : (q0.val - qstar) / 2 = q' := by
        simpa [q0, half] using hq0half
      have hq0nat : q0.val = qstar + 2 * q' := by
        obtain ⟨t, ht⟩ := heven
        omega
      have hq0int : (q0.val : ℤ) = (qstar : ℤ) + 2 * (q' : ℤ) := by exact_mod_cast hq0nat
      have hvq := hvnew_spec p hp q' hq'
      change T.v p q0.val - T.v p qstar = 2 * vnew p q' at hvq
      constructor
      · have h0dvd := (TableData.admissible_entry hAdm hpT q0.property).1.dvd
        have hstardvd := (TableData.admissible_entry hAdm hpT qstarT.property).1.dvd
        rw [hqstarT_val] at hstardvd
        have hcalc : ((q0.val : ℤ) - T.v p q0.val) -
              ((qstar : ℤ) - T.v p qstar) = 2 * ((q' : ℤ) - vnew p q') := by
          calc ((q0.val : ℤ) - T.v p q0.val) - ((qstar : ℤ) - T.v p qstar)
              = ((q0.val : ℤ) - (qstar : ℤ)) - (T.v p q0.val - T.v p qstar) := by ring
            _ = 2 * (q' : ℤ) - 2 * vnew p q' := by rw [hq0int, hvq]; ring
            _ = 2 * ((q' : ℤ) - vnew p q') := by ring
        have hdvd2 : (p : ℤ) ∣ 2 * ((q' : ℤ) - vnew p q') := by
          rw [← hcalc]
          exact dvd_sub h0dvd hstardvd
        haveI : Fact p.Prime := ⟨TableData.admissible_prime hAdm hpT⟩
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h20
          have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
          have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hp2
          have hge := (TableData.admissible_prime hAdm hpT).two_le
          exact hodd p hpT (by omega)
        have hzero : ((2 : ℤ) * ((q' : ℤ) - vnew p q') : ZMod p) = 0 := by
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        have hzero' : (2 : ZMod p) * (((q' : ℤ) - vnew p q' : ℤ) : ZMod p) = 0 := by
          simpa using hzero
        have hzero'' : (((q' : ℤ) - vnew p q' : ℤ) : ZMod p) = 0 := by
          rcases mul_eq_zero.mp hzero' with h | h
          · exact absurd h h2ne
          · exact h
        have hdvd1 : (p : ℤ) ∣ (q' : ℤ) - vnew p q' :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero''
        rw [Int.modEq_iff_dvd]
        exact hdvd1
      · have hb0 := (TableData.admissible_entry hAdm hpT q0.property).2
        have hbstar := (TableData.admissible_entry hAdm hpT qstarT.property).2
        rw [hqstarT_val] at hbstar
        have htri := Int.natAbs_sub_le (T.v p q0.val) (T.v p qstar)
        have h2v : (2 * vnew p q').natAbs ≤ 2 * ⌊x ^ 4⌋₊ := by
          rw [← hvq]
          simpa [two_mul] using htri.trans (Nat.add_le_add hb0 hbstar)
        have h2v' : 2 * (vnew p q').natAbs ≤ 2 * ⌊x ^ 4⌋₊ := by
          simpa [Int.natAbs_mul] using h2v
        exact Nat.le_of_mul_le_mul_left h2v' (by norm_num)
  have htable : tableA T - tableA T' ≤ (e : ℝ) := by
    have hQleN : T.Q.card ≤ 2 ^ (K.card + 1) * Qnew.card := by
      rw [hQnew_card]; exact hQselTcard
    have hTQposR : (0 : ℝ) < (T.Q.card : ℝ) := by exact_mod_cast hTQpos
    have hQleR : (T.Q.card : ℝ) ≤ (2 : ℝ) ^ (K.card + 1) * (Qnew.card : ℝ) := by
      exact_mod_cast hQleN
    have hlog_le := Real.log_le_log hTQposR hQleR
    have hlog_prod : Real.log ((2 : ℝ) ^ (K.card + 1) * (Qnew.card : ℝ)) =
        ((K.card + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (Qnew.card : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hcoef : (0 : ℝ) ≤ (K.card : ℝ) + 1 := by positivity
    have hdiff : tableA T - tableA T' ≤ (K.card : ℝ) + 1 := by
      have hh := hlog_le
      rw [hlog_prod] at hh
      simp only [Nat.cast_add, Nat.cast_one] at hh
      have hmul : (((K.card : ℝ) + 1) * Real.log 2) ≤ ((K.card : ℝ) + 1) :=
        mul_le_of_le_one_right hcoef hlog2
      dsimp [tableA, T']
      linarith
    have hk := hk_e
    have hkR : ((K.card : ℝ) + 1) ≤ (e : ℝ) := by exact_mod_cast hk
    exact hdiff.trans hkR
  have hmono : ∀ b : ℕ, 1 ≤ b → Hd T' T'.P b ≤ Hd T T.P b := by
    intro b hb
    let L : T'.Q → MvPolynomial T.Q ℚ := fun q =>
      MvPolynomial.C (1 / 2 : ℚ) *
        (MvPolynomial.X (parent q.val) - MvPolynomial.X qstarT)
    have hLdeg : ∀ q : T'.Q, (L q).totalDegree ≤ 1 := by
      intro q
      dsimp [L]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_sub _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
      exact le_rfl
    have heval : ∀ p ∈ T'.P, ∀ f : MvPolynomial T'.Q ℚ,
        evalAt T' p f = evalAt T p (MvPolynomial.aeval L f) := by
      intro p hp f
      have hp1 : p ∈ P1 := hp
      let zT : T.Q → ℚ := fun q => (T.v p q.val : ℚ)
      let zS : T'.Q → ℚ := fun q => (T'.v p q.val : ℚ)
      have hcomp : MvPolynomial.eval zS f =
          MvPolynomial.eval zT (MvPolynomial.aeval L f) := by
        let A : MvPolynomial T'.Q ℚ →+* ℚ := MvPolynomial.eval zS
        let B : MvPolynomial T'.Q ℚ →+* ℚ :=
          (MvPolynomial.eval zT).comp ((MvPolynomial.aeval L).toRingHom)
        have hAB : A = B := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [A, B]
          · intro q
            have hv := hvnew_spec p hp1 q.val q.property
            have hvQ : (T.v p (parent q.val).val : ℚ) - (T.v p qstar : ℚ) =
                2 * (vnew p q.val : ℚ) := by exact_mod_cast hv
            simp [A, B, zT, zS, L, hqstarT_val, hvQ]
            rfl
        have h := congrArg (fun φ => φ f) hAB
        simpa [A, B] using h
      simpa [evalAt, zT, zS] using hcomp
    exact Hd_le_of_aeval T T' b (by change P1 ⊆ T.P; exact hP1sub) L hLdeg heval
  have hspread : ∀ p ∈ T'.P, ∀ q ∈ T'.Q, ∀ q' ∈ T'.Q,
      (T'.v p q - T'.v p q').natAbs ≤ B / 2 := by
    intro p hp q hq q' hq'
    have hp1 : p ∈ P1 := hp
    have hvq := hvnew_spec p hp1 q hq
    have hvq' := hvnew_spec p hp1 q' hq'
    have h2eq : 2 * (vnew p q - vnew p q') =
        T.v p (parent q).val - T.v p (parent q').val := by linarith
    have hnatm : (2 * (vnew p q - vnew p q')).natAbs =
        2 * (vnew p q - vnew p q').natAbs := by
      rw [Int.natAbs_mul]
      norm_num
    have hold := hB p (hP1sub hp1) (parent q).val (parent q).property
      (parent q').val (parent q').property
    have h2le : 2 * (vnew p q - vnew p q').natAbs ≤ B := by
      rw [← hnatm, h2eq]
      exact hold
    have hfin : (vnew p q - vnew p q').natAbs ≤ B / 2 := by omega
    simpa [T'] using hfin
  refine ⟨T', hT'Adm, ?_, ?_, ?_, ?_, hspread⟩
  · change P1 ⊆ T.P
    exact hP1sub
  · exact hcol_loss
  · simpa [e] using htable
  · exact hmono
end
end P312II
