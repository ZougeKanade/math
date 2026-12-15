module

public import FixedLayers.MinorFreeze
public import FixedLayers.MinorBilinear
public import FixedLayers.MinorPrime

/-! # Exact regrouping of a bin by its first prime and ordered tail -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace FixedLayers.Transfer.Minor

variable {K r j d R Z M N p h : ℕ} {a : Counts r} {t : Counts j} {u : Counts (j+1)}
  {b C H X ξ : ℝ} {F : Factors}

def rest (u : Counts (j+1)) : Counts j := Fin.tail u

@[simp] theorem head_rest (u : Counts (j+1)) : headTuple (u 0) (rest u) = u := by
  simpa [headTuple, rest] using Fin.cons_self_tail u
@[simp] theorem rest_head (p : ℕ) (t : Counts j) : rest (headTuple p t) = t := by
  simpa [headTuple, rest] using Fin.tail_cons p t
@[simp] theorem head_zero (p : ℕ) (t : Counts j) : headTuple p t 0 = p :=
  Fin.cons_zero _ _

theorem product_rest (u : Counts (j+1)) : product u = u 0 * product (rest u) :=
  Fin.prod_univ_succ u

theorem rest_mem (hu : u ∈ primeTuples Z (j+1)) : rest u ∈ primeTuples Z j :=
  mem_primeTuples.mpr fun i => mem_primeTuples.mp hu i.succ

theorem head_mem (ht : t ∈ primeTuples Z j) (hp : p.Prime) (hz : p ≤ Z) :
    headTuple p t ∈ primeTuples Z (j+1) := by
  refine mem_primeTuples.mpr (Fin.cases ?_ (fun i => ?_))
  · simpa using And.intro hz hp
  · simpa [headTuple] using mem_primeTuples.mp ht i

open Classical in
def active (d R Z : ℕ) (b : ℝ) (a : Counts r) (m : ℕ) :=
  (primeTuples Z m).filter (Legal d R Z b a)

def block (d R Z : ℕ) (b H : ℝ) (a : Counts r) (j h : ℕ) :=
  (active d R Z b a (j+1)).filter fun u => slot H (u 0) = h

def cols (d R Z : ℕ) (b H : ℝ) (a : Counts r) (j h : ℕ) :=
  (block d R Z b H a j h).image rest

theorem block_spec (hu : u ∈ block d R Z b H a j h) :
    u ∈ primeTuples Z (j+1) ∧ Legal d R Z b a u ∧ slot H (u 0) = h := by
  classical
  exact ⟨(mem_filter.mp (mem_filter.mp hu).1).1,(mem_filter.mp (mem_filter.mp hu).1).2,
    (mem_filter.mp hu).2⟩

theorem col_mem (ht : t ∈ cols d R Z b H a j h) : t ∈ primeTuples Z j := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  exact rest_mem (block_spec hu).1

theorem rest_le (hu : u ∈ block d R Z b H a j h) : product (rest u) ≤ Z := by
  obtain ⟨ht,hg,_⟩ := block_spec hu
  have hw := (mem_Ioc.mp hg.1).2
  rw [product_rest] at hw
  exact (Nat.le_mul_of_pos_left _ (mem_primeTuples.mp ht 0).2.pos).trans hw

theorem col_count (B : Budget K b C F d R Z H X) (hj : j ≤ K) (v : ℕ) (hv : 0 < v) :
    (((cols d R Z b H a j h).filter fun t => product t = v).card : ℝ) ≤ H := by
  rcases ((cols d R Z b H a j h).filter fun t => product t = v).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero]
    exact B.pos.le
  obtain ⟨t, ht⟩ := he
  obtain ⟨ht, htv⟩ := mem_filter.mp ht
  obtain ⟨u, hu, hut⟩ := mem_image.mp ht
  have hz : v ≤ Z := by
    rw [← htv, ← hut]
    exact rest_le hu
  refine le_trans ?_ (B.fac hj)
  refine Nat.cast_le.mpr ((card_le_card ?_).trans (reps_card_le hv hz))
  intro t ht
  exact mem_filter.mpr ⟨col_mem (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩

def frozen (F : Factors) (d R Z : ℕ) (b H : ℝ) (a : Counts r)
    (ξ : ℝ) (u : Counts (j+1)) : ℂ :=
  (Real.log (u 0) : ℂ) * coeff F d R Z b H a (rest u) (slot H (u 0)) *
    exponential ξ (product u)

/-- Strip the primality constraint into the row weight. Each column can
then use all integers on its own exact interval. -/
theorem block_eq (hM : M ≤ Z) (hm : ∀ u ∈ block d R Z b H a j h, u 0 ≤ M) :
    (∑ u ∈ block d R Z b H a j h, frozen F d R Z b H a ξ u) =
      ∑ p ∈ Ioc 0 M, (primeLog p : ℂ) *
        ∑ t ∈ cols d R Z b H a j h,
          entry ξ product (fun t => window d R Z M b H a t h)
            (fun t => (coeff F d R Z b H a t h : ℂ)) p t := by
  classical
  let S := (Ioc 0 M) ×ˢ (cols d R Z b H a j h)
  let W (t : Counts j) := window d R Z M b H a t h
  let V := S.filter fun w => w.1.Prime ∧ w.1 ∈ W w.2
  let g (w : ℕ × Counts j) := (primeLog w.1 : ℂ) *
    entry ξ product W (fun t => (coeff F d R Z b H a t h : ℂ)) w.1 w.2
  calc
    _ = ∑ w ∈ V, g w := by
      refine sum_bij' (fun u _ => (u 0,rest u)) (fun w _ => headTuple w.1 w.2) ?_ ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨ht,hg,he⟩ := block_spec hu
        have hp := (mem_primeTuples.mp ht 0).2
        have hm' := mem_Ioc.mpr ⟨hp.pos,hm u hu⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hm',mem_image_of_mem rest hu⟩,
          hp,mem_filter.mpr ⟨hm',he,by simpa using hg⟩⟩
      · rintro ⟨p,t⟩ hw
        obtain ⟨hm',hp,hw'⟩ := mem_filter.mp hw
        obtain ⟨hr,ht⟩ := mem_product.mp hm'
        obtain ⟨_,he,hg⟩ := mem_filter.mp hw'
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨head_mem (col_mem ht) hp ((mem_Ioc.mp hr).2.trans hM),hg⟩,by simpa using he⟩
      · intro u _; exact head_rest u
      · rintro ⟨p,t⟩ _; simp
      · intro u hu
        obtain ⟨ht,hg,he⟩ := block_spec hu
        have hp := (mem_primeTuples.mp ht 0).2
        have hw : u 0 ∈ W (rest u) :=
          mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hm u hu⟩,he,by simpa using hg⟩
        simp only [frozen,g,entry,hw,ite_true,primeLog,hp,he,product_rest u,mul_assoc]
    _ = ∑ w ∈ S, g w := by
      refine sum_subset (filter_subset _ _) fun w hw hno => ?_
      by_cases hp : w.1.Prime
      · have hn : w.1 ∉ W w.2 := fun h => hno (mem_filter.mpr ⟨hw,hp,h⟩)
        simp [g,entry,hn]
      · simp [g,primeLog,hp]
    _ = _ := by
      rw [sum_product]
      simp only [g,W,mul_sum]

/-- Use actual maxima, so even a sparse bin costs at most one product box. -/
theorem box (B : Budget K b C F d R Z H X) (hj : 0 < j)
    (hne : (block d R Z b H a j h).Nonempty) :
    ∃ M N : ℕ, 0 < M ∧ M ≤ Z ∧ (∀ u ∈ block d R Z b H a j h, u 0 ≤ M) ∧
      (∀ t ∈ cols d R Z b H a j h, product t ∈ Ioc 0 N) ∧
      (M : ℝ) ≤ 4*X/H^64 ∧ (N : ℝ) ≤ 4*X/H^64 ∧ (M : ℝ)*N ≤ 4*X := by
  obtain ⟨u,hu,hmax⟩ := exists_max_image _ (fun u => u 0) hne
  obtain ⟨v,hv,hmax'⟩ := exists_max_image _ (fun u => product (rest u)) hne
  obtain ⟨htu,hgu,heu⟩ := block_spec hu
  obtain ⟨htv,hgv,hev⟩ := block_spec hv
  have hpu := (mem_primeTuples.mp htu 0).2.pos
  have hpv := (mem_primeTuples.mp htv 0).2.pos
  have hr := slot_ratio B.one hpu hpv (heu.trans hev.symm)
  have hl := head_support B (show Legal d R Z b a (headTuple (u 0) (rest u)) by simpa using hgu)
  have hl' := tail_support B hj (rest_mem htv)
    (show Legal d R Z b a (headTuple (v 0) (rest v)) by simpa using hgv)
  have he : (u 0 : ℝ) * product (rest v) ≤ 4*X := by
    have ht := (Nat.cast_le.mpr (mem_Ioc.mp hgv.1).2).trans B.upper
    rw [product_rest v,Nat.cast_mul] at ht
    exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans (by linarith)
  have hh := B.pos
  refine ⟨u 0,product (rest v),hpu,(mem_primeTuples.mp htu 0).1,hmax,?_,?_,?_,he⟩
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact mem_Ioc.mpr ⟨tuple_pos (rest_mem (block_spec hw).1),hmax' w hw⟩
  · rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hl' (by positivity)).trans he
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right hl.2 (by positivity)).trans he

variable {s : ℤ} {q : ℕ}

theorem single_block (B : Budget K b C F d R Z H X) (ha : Marks d a) (hk : r+1 ≤ K)
    (hξ : Near ξ s q) (hq : H^64 ≤ (q : ℝ)) (hu : (q : ℝ) ≤ X/H^64)
    (hv : ∀ n : ℕ, q ≤ n → vaughanAt n) :
    ‖∑ u ∈ block d R Z b H a 0 h, frozen F d R Z b H a ξ u‖ ≤ X/H^16 := by
  have hh := B.pos
  have hx := B.xpos
  rcases (cols d R Z b H a 0 h).eq_empty_or_nonempty with he|he
  · rw [block_eq le_rfl (fun _ hw => (mem_primeTuples.mp (block_spec hw).1 0).1),he]
    simp only [sum_empty,mul_zero,sum_const_zero,norm_zero]
    positivity
  obtain ⟨t,ht⟩ := he
  have hcol : cols d R Z b H a 0 h = {t} := by
    ext u
    rw [Subsingleton.elim u t]
    simp [ht]
  let W := window d R Z Z b H a t h
  let c := (coeff F d R Z b H a t h : ℂ)
  have hw : Segment Z W := window_segment B (tuple_pos (col_mem ht))
  have hc : ‖c‖ ≤ H := by
    simpa [c, Real.norm_eq_abs] using coeff_le (a := a) (t := t) (h := h) B ha hk
  rw [block_eq le_rfl (fun _ hw => (mem_primeTuples.mp (block_spec hw).1 0).1),hcol]
  calc
    _ = ‖c * ∑ p ∈ W, (primeLog p : ℂ) * exponential ξ p‖ := by
      congr 1
      simp only [sum_singleton]
      rw [mul_sum]
      rw [← sum_subset hw.subset (f := fun p => (primeLog p : ℂ) *
        entry ξ product (fun v => window d R Z Z b H a v h)
          (fun v => (coeff F d R Z b H a v h : ℂ)) p t) ?_]
      · refine sum_congr rfl fun p hp => ?_
        have hp' : p ∈ window d R Z Z b H a t h := hp
        simp only [entry,ite_eq_left hp',show product t = 1 by simp [product],mul_one,c]
        ring
      · intro p _ hp
        have hp' : p ∉ window d R Z Z b H a t h := hp
        simp [entry,hp']
    _ ≤ X/H^16 := by
      rw [norm_mul]
      refine (mul_le_mul hc (hw.prime hξ B.large hx hq hu B.log_le hv B.upper)
        (norm_nonneg _) hh.le).trans ?_
      calc
        _ = 2*X/H^17 := by field_simp
        _ ≤ H*X/H^17 := by gcongr; linarith [B.large]
        _ = _ := by field_simp

theorem many_block (spacing : SpacingInput) (B : Budget K b C F d R Z H X)
    (ha : Marks d a) (hj : 0 < j) (hk : r+(j+1) ≤ K)
    (hξ : Near ξ s q) (hq : H^64 ≤ (q : ℝ)) (hu : (q : ℝ) ≤ X/H^64) :
    ‖∑ u ∈ block d R Z b H a j h, frozen F d R Z b H a ξ u‖ ≤ X/H^16 := by
  have hh := B.pos
  have hx := B.xpos
  rcases (block d R Z b H a j h).eq_empty_or_nonempty with he|he
  · rw [he,sum_empty,norm_zero]
    positivity
  obtain ⟨M,N,_,hz,hm,hn,hM,hN,hp⟩ := box B hj he
  have hA (m : ℕ) (hm : m ∈ Ioc 0 M) : ‖(primeLog m : ℂ)‖ ≤ H := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (primeLog_nonneg _)]
    exact (primeLog_le h₁).trans ((Real.log_le_log (by positivity)
      ((Nat.cast_le.mpr (h₂.trans hz)).trans B.upper)).trans B.log_le)
  have hl : 0 ≤ 1 + Real.log (2 * (q : ℝ)) := by
    have he : (1 : ℝ) ≤ q := by exact_mod_cast hξ.pos
    linarith [Real.log_nonneg (by linarith : 1 ≤ 2*(q : ℝ))]
  have hqX : (q : ℝ) ≤ X := hu.trans (div_le_self hx.le (one_le_pow₀ B.one))
  have hl' : 1 + Real.log (2 * (q : ℝ)) ≤ H := by
    have hqp := hξ.pos
    exact (add_le_add le_rfl (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hqX (by norm_num : (0 : ℝ) ≤ 2)))).trans B.log
  rw [block_eq hz hm]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (bilinear_sq spacing hξ _ _ _ _ _ hh.le hA ?_ ?_ hn ?_).trans
    (bilinear_budget B.large hx.le (by positivity) (by positivity) hq hu hl hl' hM hN hp)
  · intro t _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact coeff_le B ha hk
  · intro t ht
    exact window_segment B (tuple_pos (col_mem ht))
  · intro v hv
    exact col_count B (by omega) v (mem_Ioc.mp hv).1

end FixedLayers.Transfer.Minor
