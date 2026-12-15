module

public import FixedLayers.TransferTuples
public import FixedLayers.TransferStatement
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Ordered prime tuples and the collision error -/

@[expose] public section

/-! # Marked integers and normalized prime tuples -/

noncomputable section
open Finset
namespace FixedLayers.Transfer
open Exclusion

theorem marks_exist {d : ℕ} (hd : 0 < d) :
    ∃ a : Fin d.primeFactorsList.length → ℕ, Marks d a := by
  refine ⟨d.primeFactorsList.get, fun i => ?_, ?_⟩
  · exact Nat.prime_of_mem_primeFactorsList (List.get_mem _ _)
  · rw [← Fin.prod_ofFn, List.ofFn_get, Nat.prod_primeFactorsList hd.ne']

theorem Marks.pos {d r : ℕ} {a : Fin r → ℕ} (ha : Marks d a) : 0 < d := by
  rw [← ha.2]
  exact prod_pos fun i _ => (ha.1 i).pos

theorem Marks.length {d r : ℕ} {a : Fin r → ℕ} (ha : Marks d a) :
    d.primeFactorsList.length = r := by
  simpa using (tuple_perm ha.1 ha.2).length_eq.symm

theorem Marks.append {d r Z j u : ℕ} {a : Fin r → ℕ} {t : Fin j → ℕ}
    (ha : Marks d a) (ht : t ∈ reps Z j u) : Marks (d*u) (Fin.append a t) := by
  constructor
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using ha.1 i
    | right i => simpa using (mem_primeTuples.mp (mem_filter.mp ht).1 i).2
  · simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, ha.2, (mem_filter.mp ht).2]

theorem Marks.simplex {m j : ℕ} {t : Fin j → ℕ} (ht : Marks m t) (hm : 1 < m) :
    (coord m ∘ t) ∈ FixedLayers.simplex j := by
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  refine ⟨fun i => div_pos (Real.log_pos (by exact_mod_cast (ht.1 i).one_lt)) hlog, ?_⟩
  have hn : ∀ i ∈ univ, (t i : ℝ) ≠ 0 := fun i _ => by exact_mod_cast (ht.1 i).ne_zero
  simp only [Function.comp_apply, coord, ← sum_div]
  rw [← Real.log_prod hn, ← Nat.cast_prod, ht.2, div_self hlog.ne']

theorem Marks.exists_order {m j : ℕ} {t : Fin j → ℕ}
    (ht : Marks m t) (hsq : Squarefree m) :
    ∃ e : ↥m.primeFactors ≃ Fin j, orderedCoord m e = coord m ∘ t := by
  have hperm := tuple_perm ht.1 ht.2
  have hmem (p : ℕ) : p ∈ m.primeFactors ↔ ∃ i, t i = p := by
    change p ∈ m.primeFactorsList.toFinset ↔ _
    rw [List.mem_toFinset, ← hperm.mem_iff, List.mem_ofFn]
  let f (i : Fin j) : ↥m.primeFactors := ⟨t i, (hmem _).mpr ⟨i,rfl⟩⟩
  have hi : Function.Injective f := by
    have hinj := List.nodup_ofFn.mp (hperm.nodup_iff.mpr hsq.nodup_primeFactorsList)
    exact fun _ _ h => hinj (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro p
    obtain ⟨i,hi'⟩ := (hmem _).mp p.property
    exact ⟨i,Subtype.ext hi'⟩
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).symm,rfl⟩

theorem tuple_change {K m j : ℕ} {η C : ℝ} {F : Factors} (hf : Shape K η C F)
    {t : Fin j → ℕ} (ht : Marks m t) (hm : 1 < m) (hsq : Squarefree m)
    (hj : j ≤ K) :
    F j (coord m ∘ t) = FixedLayers.change K F m := by
  obtain ⟨e,he⟩ := ht.exists_order hsq
  rw [← he]
  exact (hf.change_order hm hsq (by rw [card_eq_length hsq, ht.length]; exact hj) e).symm

/-- The average is normalized by the full factorial even on products with
repeated prime factors. This keeps the total variation uniformly bounded. -/
def enlargedAt (K : ℕ) (F : Factors) {r : ℕ} (d Z u : ℕ) (a : Fin r → ℕ) : ℝ :=
  ∑ j ∈ Icc 1 (K-r), (∑ t ∈ reps Z j u,
    F (r+j) (coord (d*u) ∘ Fin.append a t)) / (j.factorial : ℝ)

theorem length_mul {d r u : ℕ} {a : Fin r → ℕ} (ha : Marks d a) (hu : 0 < u) :
    (d*u).primeFactorsList.length = r + u.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha.pos.ne' hu.ne').length_eq, List.length_append, ha.length]

theorem enlargedAt_single {K r d Z u : ℕ} {a : Fin r → ℕ} {F : Factors}
    (hj : u.primeFactorsList.length ∈ Icc 1 (K-r)) :
    enlargedAt K F d Z u a =
      (∑ t ∈ reps Z u.primeFactorsList.length u,
        F _ (coord (d*u) ∘ Fin.append a t)) / (u.primeFactorsList.length.factorial : ℝ) := by
  unfold enlargedAt
  refine sum_eq_single_of_mem _ hj fun j _ hn => ?_
  have he : reps Z j u = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => hn (reps_length h).symm
  simp [he]

theorem enlargedAt_zero {K r d Z u : ℕ} {a : Fin r → ℕ} {F : Factors}
    (hj : u.primeFactorsList.length ∉ Icc 1 (K-r)) :
    enlargedAt K F d Z u a = 0 := by
  refine sum_eq_zero fun j h => ?_
  have he : reps Z j u = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ht =>
    hj ((reps_length ht).symm ▸ h)
  simp [he]

theorem enlargedAt_eq {K r d Z u : ℕ} {η C : ℝ} {F : Factors}
    (hf : Shape K η C F) {a : Fin r → ℕ} (ha : Marks d a)
    (hu : 1 < u) (hz : u ≤ Z) (hsq : Squarefree (d*u)) :
    enlargedAt K F d Z u a = FixedLayers.change K F (d*u) := by
  have hm : 1 < d*u := hu.trans_le (Nat.le_mul_of_pos_left _ ha.pos)
  have hu' : 0 < u := by omega
  have hs : Squarefree u := hsq.squarefree_of_dvd (dvd_mul_left _ _)
  have hlen : 1 ≤ u.primeFactorsList.length := by
    rw [← card_eq_length hs]
    exact card_pos.mpr (Nat.nonempty_primeFactors.mpr hu)
  by_cases hj : u.primeFactorsList.length ∈ Icc 1 (K-r)
  · have hk : r + u.primeFactorsList.length ≤ K := by
      have := mem_Icc.mp hj
      omega
    rw [enlargedAt_single hj]
    have he : ∀ t ∈ reps Z u.primeFactorsList.length u,
        F _ (coord (d*u) ∘ Fin.append a t) = FixedLayers.change K F (d*u) :=
      fun _ ht => tuple_change hf (ha.append ht) hm hsq hk
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, reps_card_of_squarefree hs hz rfl]
    exact mul_div_cancel_left₀ _ (by positivity)
  · have hgt : K < (d*u).primeFactors.card := by
      rw [card_eq_length hsq, length_mul ha hu']
      rw [mem_Icc] at hj
      omega
    rw [enlargedAt_zero hj, FixedLayers.change, ite_eq_right (fun h => hgt.not_ge h.2.2)]

end FixedLayers.Transfer
end

/-! # A quantitative bound for collisions among marked and free factors -/

noncomputable section
open Finset
namespace FixedLayers.Transfer

def multiples (Z n : ℕ) : Finset ℕ :=
  (range Z.succ).filter fun u => u ≠ 0 ∧ n ∣ u

/-- For squarefree d, any failure of squarefreeness on rough products d*u
is accounted for by a shared prime or a repeated free prime. -/
def collisions (d H Z : ℕ) : Finset ℕ :=
  ((d.primeFactors.filter (H < ·)).biUnion (multiples Z)) ∪
    ((Ioc H Z).biUnion fun p => multiples Z (p*p))

theorem mem_collisions {d H Z u : ℕ} (hd : Squarefree d)
    (hu : 0 < u) (hz : u ≤ Z) (hs : ¬ Squarefree (d*u))
    (hr : ∀ p : ℕ, p.Prime → p ∣ u → H < p) :
    u ∈ collisions d H Z := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hpp⟩ := hs
  have hpu : p ∣ u := by
    by_contra h
    have hc := hp.coprime_iff_not_dvd.mpr h
    exact (Nat.squarefree_iff_prime_squarefree.mp hd p hp)
      ((hc.mul_left hc).dvd_of_dvd_mul_right hpp)
  have hu' : u ∈ range Z.succ := mem_range.mpr (Nat.lt_succ_of_le hz)
  by_cases hpd : p ∣ d
  · exact mem_union_left _ (mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne_zero⟩,hr p hp hpu⟩,
       mem_filter.mpr ⟨hu',hu.ne',hpu⟩⟩)
  · have hc := hp.coprime_iff_not_dvd.mpr hpd
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨p,mem_Ioc.mpr ⟨hr p hp hpu,(Nat.le_of_dvd hu hpu).trans hz⟩,
       mem_filter.mpr ⟨hu',hu.ne',(hc.mul_left hc).dvd_of_dvd_mul_left hpp⟩⟩)

theorem reciprocal_square_tail {H Z : ℕ} (hh : 0 < H) :
    ∑ p ∈ Ioc H Z, 1 / ((p : ℝ) * p) ≤ 1 / (H : ℝ) := by
  have hH : 0 < (H : ℝ) := by exact_mod_cast hh
  by_cases h : H ≤ Z
  · suffices (∑ p ∈ Ioc H Z, 1 / ((p : ℝ) * p)) ≤ 1 / (H : ℝ) - 1 / Z by
      exact this.trans (sub_le_self _ (by positivity))
    induction Z, h using Nat.le_induction with
    | base => simp
    | succ z hz ih =>
      have hz' : 0 < (z : ℝ) := by exact_mod_cast hh.trans_le hz
      have he : Ioc H (z+1) = insert (z+1) (Ioc H z) := by
        ext p
        simp only [mem_Ioc, mem_insert]
        omega
      rw [he, sum_insert (by simp), Nat.cast_add, Nat.cast_one]
      have ht : 1 / (((z : ℝ) + 1) * (z + 1)) ≤ 1 / (z : ℝ) - 1 / (z + 1) := by
        field_simp
        linarith
      linarith
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity

theorem multiples_le (Z n : ℕ) : ((multiples Z n).card : ℝ) ≤ Z / (n : ℝ) := by
  rw [multiples, Nat.card_multiples']
  exact Nat.cast_div_le

private theorem union_le (Z : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) :
    ((s.biUnion fun p => multiples Z (f p)).card : ℝ) ≤
      ∑ p ∈ s, (Z : ℝ) / f p := by
  have h : ((s.biUnion fun p => multiples Z (f p)).card : ℝ) ≤
      (∑ p ∈ s, (multiples Z (f p)).card : ℕ) := by exact_mod_cast card_biUnion_le
  rw [Nat.cast_sum] at h
  exact h.trans (sum_le_sum fun _ _ => multiples_le _ _)

theorem collisions_card (d Z : ℕ) {H : ℕ} (hh : 0 < H) :
    ((collisions d H Z).card : ℝ) ≤ (d.primeFactors.card + 1 : ℝ) * Z / H := by
  let s := d.primeFactors.filter (H < ·)
  have hH : 0 < (H : ℝ) := by exact_mod_cast hh
  have h₁ : ((s.biUnion (multiples Z)).card : ℝ) ≤
      (d.primeFactors.card : ℝ) * (Z / (H : ℝ)) := by
    calc
      _ ≤ ∑ p ∈ s, (Z : ℝ) / p := union_le Z s id
      _ ≤ ∑ _p ∈ s, (Z : ℝ) / H := sum_le_sum fun p hp =>
        div_le_div_of_nonneg_left (by positivity) hH
          (by exact_mod_cast (mem_filter.mp hp).2.le)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
  have h₂ : (((Ioc H Z).biUnion fun p => multiples Z (p*p)).card : ℝ) ≤ (Z : ℝ) / H := by
    apply (union_le Z (Ioc H Z) fun p => p*p).trans
    simp only [Nat.cast_mul]
    simpa only [mul_sum, mul_one_div] using
      mul_le_mul_of_nonneg_left (reciprocal_square_tail (Z := Z) hh) (Nat.cast_nonneg Z)
  unfold collisions
  have hc := (Nat.cast_le (α := ℝ)).mpr
    (card_union_le (s.biUnion (multiples Z)) ((Ioc H Z).biUnion fun p => multiples Z (p*p)))
  rw [Nat.cast_add] at hc
  exact hc.trans ((add_le_add h₁ h₂).trans_eq (by ring))

end FixedLayers.Transfer
end

/-! # Removing the squarefreeness restrictions with quantitative error -/

noncomputable section
open Finset
namespace FixedLayers.Transfer
open Exclusion

theorem norm_exponential (ξ : ℝ) (u : ℕ) : ‖exponential ξ u‖ = 1 := by
  rw [exponential, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem change_bound {K m : ℕ} {b C : ℝ} {F : Factors}
    (hf : Shape K b C F) :
    |FixedLayers.change K F m| ≤ 1 + |C| := by
  unfold FixedLayers.change
  split
  · rename_i h
    exact hf.abs_le (card_pos.mpr (Nat.nonempty_primeFactors.mpr h.1)) h.2.2
      (orderedCoord_mem_simplex h.1 h.2.1 _)
  · rw [abs_zero]
    positivity

theorem enlargedAt_bound {K r d Z u : ℕ} {b C : ℝ} {F : Factors}
    (hf : Shape K b C F) {a : Fin r → ℕ} (ha : Marks d a)
    (hu : 1 < u) (hz : u ≤ Z) :
    |enlargedAt K F d Z u a| ≤ 1 + |C| := by
  have hm : 1 < d*u := hu.trans_le (Nat.le_mul_of_pos_left _ ha.pos)
  by_cases hj : u.primeFactorsList.length ∈ Icc 1 (K-r)
  · let j := u.primeFactorsList.length
    have h₁ : 1 ≤ r+j := by have := mem_Icc.mp hj; dsimp [j]; omega
    have h₂ : r+j ≤ K := by have := mem_Icc.mp hj; dsimp [j]; omega
    have hb (t) (ht : t ∈ reps Z j u) :
        |F _ (coord (d*u) ∘ Fin.append a t)| ≤ 1 + |C| :=
      hf.abs_le h₁ h₂ ((ha.append ht).simplex hm)
    rw [enlargedAt_single hj, abs_div, abs_of_nonneg (by positivity : 0 ≤ (j.factorial : ℝ))]
    apply (div_le_iff₀ (by positivity)).mpr
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum hb).trans
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (reps_card_le (by omega) hz)) (by positivity)
  · rw [enlargedAt_zero hj, abs_zero]
    positivity

/-- Roughness is automatic on a long product, even if the free tuple
contains the same prime more than once. -/
theorem enlargedAt_rough {K r d Z u H : ℕ} {b C : ℝ} {F : Factors}
    (hf : Shape K b C F) {a : Fin r → ℕ} (ha : Marks d a)
    (hu : 1 < u) (hH : 0 < H) (hlog : Real.log H < b * Real.log (d*u : ℕ))
    (hn : enlargedAt K F d Z u a ≠ 0)
    (p : ℕ) (hp : p.Prime) (hpu : p ∣ u) : H < p := by
  have hm : 1 < d*u := hu.trans_le (Nat.le_mul_of_pos_left _ ha.pos)
  have hu' : u ≠ 0 := by omega
  unfold enlargedAt at hn
  obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [div_eq_mul_inv] at hj'
  obtain ⟨t,ht,ht'⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hj')
  have h₁ : 1 ≤ r+j := by have := mem_Icc.mp hj; omega
  have h₂ : r+j ≤ K := by have := mem_Icc.mp hj; omega
  have hx := (ha.append ht).simplex hm
  have hs := ((hf.2 _ h₁ h₂).2 _ hx).2.1
  have hp' : p ∈ u.primeFactorsList := (Nat.mem_primeFactorsList_iff_dvd hu' hp).mpr hpu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ((reps_perm ht).mem_iff.mpr hp')
  have htlog : b ≤ coord (d*u) (t i) := by
    by_contra! h
    exact ht' (hs ⟨Fin.natAdd r i,by simpa using h⟩)
  have hl : 0 < Real.log (d*u : ℕ) := Real.log_pos (by exact_mod_cast hm)
  have hh := hlog.trans_le ((le_div_iff₀ hl).mp htlog)
  have h := (Real.log_lt_log_iff (show 0 < (H : ℝ) by exact_mod_cast hH)
    (show 0 < (t i : ℝ) by exact_mod_cast hp.pos)).mp hh
  exact_mod_cast h

theorem enlargedAt_off_collisions {K r d Z u H : ℕ} {b C : ℝ} {F : Factors}
    (hf : Shape K b C F) {a : Fin r → ℕ} (ha : Marks d a)
    (hd : Squarefree d) (hu : 1 < u) (hz : u ≤ Z)
    (hH : 0 < H) (hlog : Real.log H < b * Real.log (d*u : ℕ))
    (hgood : u ∉ collisions d H Z) :
    enlargedAt K F d Z u a = FixedLayers.change K F (d*u) := by
  by_cases hs : Squarefree (d*u)
  · exact enlargedAt_eq hf ha hu hz hs
  rw [FixedLayers.change, ite_eq_right (fun h => hs h.2.1)]
  by_contra hn
  exact hgood (mem_collisions hd (by omega) hz hs (enlargedAt_rough hf ha hu hH hlog hn))

/-- The original summand vanishes on the whole exceptional support where
the enlarged sum can differ. This avoids an extra factor of two. -/
theorem collision_error {K r d R Z H : ℕ} {b C : ℝ} {F : Factors}
    (hf : Shape K b C F) {a : Fin r → ℕ} (ha : Marks d a)
    (hd : Squarefree d) (hR : 1 ≤ R) (hH : 0 < H)
    (hlog : ∀ u ∈ Ioc R Z, Real.log H < b * Real.log (d*u : ℕ)) (ξ : ℝ) :
    ‖(∑ u ∈ Ioc R Z, (FixedLayers.change K F (d*u) : ℂ) * exponential ξ u) -
      ∑ u ∈ Ioc R Z, (enlargedAt K F d Z u a : ℂ) * exponential ξ u‖ ≤
        ((d.primeFactors.card + 1 : ℝ) * Z / H) * (1 + |C|) := by
  let s := Ioc R Z
  let bad := s ∩ collisions d H Z
  let f (u : ℕ) := ((FixedLayers.change K F (d*u) : ℂ) - enlargedAt K F d Z u a) * exponential ξ u
  have he : ∑ u ∈ s, f u = ∑ u ∈ bad, f u := by
    symm
    refine sum_subset (inter_subset_left) fun u hu hn => ?_
    have hg : u ∉ collisions d H Z := fun h => hn (mem_inter.mpr ⟨hu,h⟩)
    have hm := mem_Ioc.mp hu
    simp [f, enlargedAt_off_collisions hf ha hd (hR.trans_lt hm.1) hm.2 hH (hlog u hu) hg]
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  change ‖∑ u ∈ s, f u‖ ≤ _
  rw [he]
  apply (norm_sum_le _ _).trans
  have hb (u) (hu : u ∈ bad) : ‖f u‖ ≤ 1 + |C| := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_inter.mp hu).1
    by_cases hs : Squarefree (d*u)
    · simp only [f, enlargedAt_eq hf ha (hR.trans_lt h₁) h₂ hs, sub_self, zero_mul, norm_zero]
      positivity
    · have he' : FixedLayers.change K F (d*u) = 0 := by
        rw [FixedLayers.change, ite_eq_right (fun h => hs h.2.1)]
      simp only [f, he', Complex.ofReal_zero, zero_sub, norm_mul, norm_neg, norm_exponential, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact enlargedAt_bound hf ha (hR.trans_lt h₁) h₂
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (collisions_card d Z hH))
    (by positivity)

end FixedLayers.Transfer
end

/-! # Exact transition to sums over ordered free primes -/

noncomputable section
open Finset
namespace FixedLayers.Transfer
open Exclusion

theorem orderedSum_eq (K : ℕ) (F : Factors) {r : ℕ} (d R Z : ℕ)
    (a : Fin r → ℕ) (ξ : ℝ) :
    orderedSum K F d R Z a ξ =
      ∑ u ∈ Ioc R Z, (enlargedAt K F d Z u a : ℂ) * exponential ξ u := by
  unfold orderedSum enlargedAt
  simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast, sum_mul]
  rw [sum_comm (s := Ioc R Z)]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_fiberwise_eq_sum_filter, sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [div_mul_eq_mul_div, sum_mul]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [tupleValue, (mem_filter.mp ht).2]

def actualSum (K : ℕ) (F : Factors) (d Z : ℕ) (ξ : ℝ) : ℂ :=
  ∑ u ∈ Ioc 0 Z, (FixedLayers.change K F (d*u) : ℂ) * exponential ξ u

theorem short_error {K : ℕ} {b C : ℝ} {F : Factors} (hf : Shape K b C F)
    (d R Z : ℕ) (ξ : ℝ) :
    ‖actualSum K F d Z ξ -
      ∑ u ∈ Ioc R Z, (FixedLayers.change K F (d*u) : ℂ) * exponential ξ u‖ ≤
        (R : ℝ) * (1 + |C|) := by
  let s := Ioc 0 (min R Z)
  let t := Ioc R Z
  have he : Ioc 0 Z = s ∪ t := by
    ext u
    simp only [s,t,mem_union,mem_Ioc,le_min_iff]
    omega
  have hd : Disjoint s t := by
    rw [disjoint_left]
    intro u hu ht
    have hs := (mem_Ioc.mp hu).2.trans (min_le_left R Z)
    exact hs.not_gt (mem_Ioc.mp ht).1
  rw [actualSum, he, sum_union hd, add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  have hb (u : ℕ) : ‖(FixedLayers.change K F (d*u) : ℂ) * exponential ξ u‖ ≤
      1 + |C| := by
    rw [norm_mul, norm_exponential, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact change_bound hf
  apply (sum_le_sum fun u _ => hb u).trans
  rw [sum_const,nsmul_eq_mul]
  have hc : s.card ≤ R := by simp [s]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

theorem actualSum_nonsquarefree {K d : ℕ} (F : Factors) (hd : ¬ Squarefree d)
    (Z : ℕ) (ξ : ℝ) : actualSum K F d Z ξ = 0 := by
  refine sum_eq_zero fun u _ => ?_
  have hs : ¬ Squarefree (d*u) := fun h => hd (h.squarefree_of_dvd (dvd_mul_right _ _))
  rw [FixedLayers.change, ite_eq_right (fun h => hs h.2.1), Complex.ofReal_zero, zero_mul]

theorem actualSum_long_marks {K r d : ℕ} {b C : ℝ} {F : Factors} (hf : Shape K b C F)
    {a : Fin r → ℕ} (ha : Marks d a) (hr : K ≤ r) (Z : ℕ) (ξ : ℝ) :
    ‖actualSum K F d Z ξ‖ ≤ 1 + |C| := by
  have he : (∑ u ∈ Ioc 1 Z, (FixedLayers.change K F (d*u) : ℂ) * exponential ξ u) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    have h₁ := (mem_Ioc.mp hu).1
    have h₂ := (Nat.nonempty_primeFactors.mpr h₁)
    have h₃ : 1 ≤ u.primeFactorsList.length :=
      (card_pos.mpr h₂).trans_le (List.toFinset_card_le (l := u.primeFactorsList))
    have h : ¬ (1 < d*u ∧ Squarefree (d*u) ∧ (d*u).primeFactors.card ≤ K) := by
      rintro ⟨_,hs,hc⟩
      rw [card_eq_length hs, length_mul ha (by omega)] at hc
      omega
    rw [FixedLayers.change, ite_eq_right h, Complex.ofReal_zero, zero_mul]
  simpa only [he, sub_zero, Nat.cast_one, one_mul] using short_error hf d 1 Z ξ

/-- Finite reduction with a uniform error independent of frequency. -/
theorem actual_to_ordered {K r d R Z H : ℕ} {b C : ℝ} {F : Factors}
    (hf : Shape K b C F) {a : Fin r → ℕ} (ha : Marks d a)
    (hd : Squarefree d) (hr : r < K) (hR : 1 ≤ R) (hH : 0 < H)
    (hlog : ∀ u ∈ Ioc R Z, Real.log H < b * Real.log (d*u : ℕ)) (ξ : ℝ) :
    ‖actualSum K F d Z ξ - orderedSum K F d R Z a ξ‖ ≤
      ((R : ℝ) + K * Z / (H : ℝ)) * (1 + |C|) := by
  rw [orderedSum_eq, add_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (∑ u ∈ Ioc R Z, (FixedLayers.change K F (d*u) : ℂ) * exponential ξ u) _).trans
  apply add_le_add (short_error hf _ _ _ _)
  apply (collision_error hf ha hd hR hH hlog ξ).trans
  have hc : d.primeFactors.card + 1 ≤ K := by rw [card_eq_length hd,ha.length]; omega
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)) (by positivity))
    (by positivity)

end FixedLayers.Transfer
end


