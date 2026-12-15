module

public import FixedLayers.MinorGeometry

/-! # Freezing the profile on the actual core of a bin -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace FixedLayers.Transfer.Minor

open Exclusion

variable {K r j d R Z p q h : ℕ} {a : Counts r} {t : Counts j}
  {b C H X : ℝ} {F : Factors}

theorem ratio_gap {u v A B ε : ℝ} (ha : 1 ≤ A) (hb : 0 < B) (hv : 0 ≤ v/B)
    (hv' : v/B ≤ 1) (hu : |u-v| ≤ ε) (hd : |A-B| ≤ ε) :
    |u/A - v/B| ≤ 2*ε := by
  have ha' : 0 < A := by linarith
  have he : u/A-v/B = ((u-v) - (v/B)*(A-B))/A := by field_simp; ring
  rw [he, abs_div, abs_of_pos ha']
  refine (div_le_self (abs_nonneg _) ha).trans ?_
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hv,two_mul]
  exact add_le_add hu ((mul_le_of_le_one_left (abs_nonneg _) hv').trans hd)

theorem coords_close (B : Budget K b C F d R Z H X) (ha : Marks d a)
    (hp : headTuple p t ∈ primeTuples Z (j+1)) (hq : headTuple q t ∈ primeTuples Z (j+1))
    (hp' : Legal d R Z b a (headTuple p t)) (hq' : Legal d R Z b a (headTuple q t))
    (he : slot H p = slot H q) (i : Fin (r+(j+1))) :
    |coords d a (headTuple p t) i - coords d a (headTuple q t) i| ≤ 2*(1/H^6) := by
  have hs := coords_simplex B ha hq hq'.1
  have hu : coords d a (headTuple q t) i ≤ 1 :=
    (single_le_sum (f := coords d a (headTuple q t)) (fun v _ => (hs.1 v).le)
      (mem_univ i)).trans hs.2.le
  have hv := tuple_pos hp
  have hw := tuple_pos hq
  rw [head_product] at hv hw
  have hpp : 0 < p := Nat.pos_of_mul_pos_right hv
  have hqq : 0 < q := Nat.pos_of_mul_pos_right hw
  have ht : 0 < product t := Nat.pos_of_mul_pos_left hv
  have hl := slot_close B.pos hpp hqq he
  refine ratio_gap (B.window _ hp'.1).2 (by linarith [(B.window _ hq'.1).2] :
    0 < Real.log (d * product (headTuple q t) : ℕ)) (hs.1 i).le hu ?_ ?_
  · rcases log_cases a t i with h|⟨v,h⟩
    · rw [h,h]; exact hl
    · rw [h,h,sub_self,abs_zero]
      positivity
  · rw [total_log B.dpos ht hpp,total_log B.dpos ht hqq,add_sub_add_right_eq_sub]
    exact hl

theorem head_support (B : Budget K b C F d R Z H X)
    (hp : Legal d R Z b a (headTuple p t)) :
    1 ≤ Real.log p ∧ H^64 ≤ (p : ℝ) := by
  apply B.support _ hp.1
  simpa [coords,headTuple] using hp.2 (Fin.natAdd r (0 : Fin (j+1)))

theorem tail_support (B : Budget K b C F d R Z H X) (hj : 0 < j)
    (ht : t ∈ primeTuples Z j) (hp : Legal d R Z b a (headTuple p t)) :
    H^64 ≤ (product t : ℝ) := by
  let i : Fin j := ⟨0,hj⟩
  have h : b ≤ coord (d * product (headTuple p t)) (t i) := by
    simpa [coords,headTuple] using hp.2 (Fin.natAdd r i.succ)
  refine (B.support _ hp.1 _ h).2.trans (Nat.cast_le.mpr ?_)
  exact Nat.le_of_dvd (tuple_pos ht) (dvd_prod_of_mem _ (mem_univ i))

theorem tuple_bound (B : Budget K b C F d R Z H X) (ha : Marks d a)
    (hj : 1 ≤ r+j) (hk : r+j ≤ K) (ht : t ∈ primeTuples Z j)
    (hw : product t ∈ Ioc R Z) : |tupleValue F d a t| ≤ H := by
  have he := ((B.shape.2 _ hj hk).2 _ (coords_simplex B ha ht hw)).1
  change |F _ (coords d a t)| ≤ H
  exact abs_le.mpr ⟨by linarith [he.1,B.large],by linarith [he.2,B.bound]⟩

def Witness (d R Z : ℕ) (b H : ℝ) (a : Counts r) (t : Counts j) (h p : ℕ) : Prop :=
  headTuple p t ∈ primeTuples Z (j+1) ∧ Legal d R Z b a (headTuple p t) ∧ slot H p = h

open Classical in
def coeff (F : Factors) (d R Z : ℕ) (b H : ℝ) (a : Counts r) (t : Counts j) (h : ℕ) : ℝ :=
  if w : ∃ p, Witness d R Z b H a t h p then
    tupleValue F d a (headTuple w.choose t) / Real.log w.choose
  else 0

theorem coeff_le (B : Budget K b C F d R Z H X) (ha : Marks d a) (hk : r+(j+1) ≤ K) :
    |coeff F d R Z b H a t h| ≤ H := by
  unfold coeff
  split
  · rename_i w
    obtain ⟨hq,hg,_⟩ := w.choose_spec
    have hl := (head_support B hg).1
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.log w.choose)]
    exact (div_le_self (abs_nonneg _) hl).trans (tuple_bound B ha (by omega) hk hq hg.1)
  · rw [abs_zero]
    exact B.pos.le

theorem freeze_error (B : Budget K b C F d R Z H X) (ha : Marks d a) (hk : r+(j+1) ≤ K)
    (hp : Witness d R Z b H a t h p) :
    |tupleValue F d a (headTuple p t) - Real.log p * coeff F d R Z b H a t h| ≤ 2/H^4 := by
  have he : ∃ q, Witness d R Z b H a t h q := ⟨p,hp⟩
  let q := he.choose
  obtain ⟨hq,hg,hs⟩ := he.choose_spec
  have hslot := hp.2.2.trans hs.symm
  have hpp : 0 < p := by simpa [headTuple] using (mem_primeTuples.mp hp.1 0).2.pos
  have hqq : 0 < q := by simpa [q,headTuple] using (mem_primeTuples.mp hq 0).2.pos
  have hqlog : 0 < Real.log q := lt_of_lt_of_le zero_lt_one (head_support B hg).1
  have hh := B.pos
  have h1 := B.one
  have hd := B.regular _ (by omega) hk (coords d a (headTuple p t))
    (coords_simplex B ha hp.1 hp.2.1.1) _ (coords_simplex B ha hq hg.1) hp.2.1.2 hg.2
  have hv : |tupleValue F d a (headTuple p t) - tupleValue F d a (headTuple q t)| ≤ 1/H^4 := by
    refine hd.trans ((mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => coords_close B ha hp.1 hq hp.2.1 hg hslot i) hh.le).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hcount : 2*((r+(j+1) : ℕ) : ℝ) ≤ H :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by norm_num : (0:ℝ) ≤ 2)).trans B.layers
    field_simp
    linarith
  let c := coeff F d R Z b H a t h
  have hc : Real.log q * c = tupleValue F d a (headTuple q t) := by
    unfold c coeff
    rw [dite_eq_left he]
    change Real.log q * (_ / Real.log q) = _
    field_simp
    rfl
  refine (abs_sub_le _ (tupleValue F d a (headTuple q t)) _).trans ?_
  have hh' : |tupleValue F d a (headTuple q t) - Real.log p * c| ≤ 1/H^4 := by
    rw [← hc, ← sub_mul,abs_mul,abs_sub_comm]
    refine (mul_le_mul (slot_close hh hpp hqq hslot) (coeff_le B ha hk)
      (abs_nonneg _) (by positivity)).trans ?_
    field_simp
    exact h1
  change _ + |tupleValue F d a (headTuple q t) - Real.log p * c| ≤ _
  linarith only [hv,hh',show (2:ℝ)/H^4 = 1/H^4+1/H^4 by ring]

end FixedLayers.Transfer.Minor
