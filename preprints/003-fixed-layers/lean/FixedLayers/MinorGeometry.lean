module

public import FixedLayers.MinorScale
public import FixedLayers.TransferOrdered
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Logarithmic bins and the exact moving cutoff interval -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace FixedLayers.Transfer.Minor

open Exclusion

variable {K r j d R Z M p p' h : ℕ} {a : Counts r} {t : Counts j}
  {b C H X : ℝ} {F : Factors}

def slot (H : ℝ) (p : ℕ) : ℕ := ⌊Real.log p * H^6⌋₊

theorem slot_mono {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (H : ℝ) : slot H p ≤ slot H q :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right
    (Real.log_le_log (by positivity) (by exact_mod_cast hpq)) (by positivity))

theorem slot_close (hH : 0 < H) (hp : 0 < p) (hp' : 0 < p') (he : slot H p = slot H p') :
    |Real.log p - Real.log p'| ≤ 1/H^6 := by
  have h₁ : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  have h₂ : 0 ≤ Real.log p' := Real.log_nonneg (by exact_mod_cast hp')
  have h₃ := Nat.floor_le (mul_nonneg h₁ (by positivity : 0 ≤ H^6))
  have h₄ := Nat.floor_le (mul_nonneg h₂ (by positivity : 0 ≤ H^6))
  have h₅ := Nat.lt_floor_add_one (Real.log p * H^6)
  have h₆ := Nat.lt_floor_add_one (Real.log p' * H^6)
  unfold slot at he
  rw [he] at h₃ h₅
  rw [abs_le]
  constructor
  · rw [neg_le, le_div_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith

theorem slot_ratio (hH : 1 ≤ H) (hp : 0 < p) (hp' : 0 < p') (he : slot H p = slot H p') :
    (p : ℝ) ≤ 4*p' := by
  have hh : 0 < H := by linarith
  have ht := (le_abs_self _).trans (slot_close hh hp hp' he)
  have hu : 1/H^6 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hH)
  have hv := Real.exp_le_exp.mpr (ht.trans hu)
  rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity),
    div_le_iff₀ (by positivity)] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity))

def spanCount (H : ℝ) : ℕ := ⌊H^7⌋₊ + 1

theorem spanCount_le (hH : 20000 ≤ H) : (spanCount H : ℝ) ≤ H^8 := by
  have h1 : 1 ≤ H := by linarith
  unfold spanCount
  push_cast
  have hp : 1 ≤ H^7 := one_le_pow₀ h1
  nlinarith [Nat.floor_le (by linarith : 0 ≤ H^7)]

theorem slot_lt (B : Budget K b C F d R Z H X) (hp : 0 < p) (hz : p ≤ Z) :
    slot H p < spanCount H := by
  have hl := (Real.log_le_log (by positivity : 0 < (p : ℝ))
    ((Nat.cast_le.mpr hz).trans B.upper)).trans B.log_le
  exact Nat.lt_succ_of_le (Nat.floor_mono
    ((mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ H^6)).trans (by nlinarith)))

def product (t : Counts j) : ℕ := ∏ i, t i

def headTuple (p : ℕ) (t : Counts j) : Counts (j+1) := Fin.cons p t

theorem head_product (p : ℕ) (t : Counts j) :
    product (headTuple p t) = p * product t := by simp [product,headTuple,Fin.prod_univ_succ]

theorem tuple_pos (ht : t ∈ primeTuples Z j) : 0 < product t :=
  prod_pos fun i _ => (mem_primeTuples.mp ht i).2.pos

def coords (d : ℕ) (a : Counts r) (t : Counts j) : Vec (r+j) :=
  coord (d * product t) ∘ Fin.append a t

def Legal (d R Z : ℕ) (b : ℝ) (a : Counts r) (t : Counts j) : Prop :=
  product t ∈ Ioc R Z ∧ ∀ i, b ≤ coords d a t i

theorem coords_simplex (B : Budget K b C F d R Z H X) (ha : Marks d a)
    (ht : t ∈ primeTuples Z j) (hw : product t ∈ Ioc R Z) :
    coords d a t ∈ simplex _ :=
  (ha.append (show t ∈ reps Z j (product t) from mem_filter.mpr ⟨ht,rfl⟩)).simplex
    (B.window _ hw).1

theorem total_log (hd : 0 < d) (ht : 0 < product t) (hp : 0 < p) :
    Real.log (d * product (headTuple p t) : ℕ) = Real.log p + Real.log (d * product t : ℕ) := by
  rw [head_product, mul_left_comm]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity)]

/-- Only one coordinate numerator moves. -/
theorem log_cases (a : Counts r) (t : Counts j) (i : Fin (r+(j+1))) :
    (∀ p, Fin.append a (headTuple p t) i = p) ∨
      ∃ v, ∀ p, Fin.append a (headTuple p t) i = v := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · exact Or.inr ⟨a l,fun p => by simp⟩
  · refine Fin.cases ?_ (fun v => ?_) l
    · exact Or.inl fun p => by simp [headTuple]
    · exact Or.inr ⟨t v,fun p => by simp [headTuple]⟩

theorem legal_between (B : Budget K b C F d R Z H X) (ht : 0 < product t)
    {l m u : ℕ} (hl : 0 < l) (hlm : l ≤ m) (hmu : m ≤ u)
    (h₁ : Legal d R Z b a (headTuple l t)) (h₂ : Legal d R Z b a (headTuple u t)) :
    Legal d R Z b a (headTuple m t) := by
  have hm := hl.trans_le hlm
  have hu := hm.trans_le hmu
  have hw : product (headTuple m t) ∈ Ioc R Z := by
    have hv := (mem_Ioc.mp h₁.1).1
    have hx := (mem_Ioc.mp h₂.1).2
    rw [head_product] at hv hx ⊢
    exact mem_Ioc.mpr ⟨hv.trans_le (Nat.mul_le_mul_right _ hlm),
      (Nat.mul_le_mul_right _ hmu).trans hx⟩
  refine ⟨hw,fun i => ?_⟩
  have lt := (B.window _ h₁.1).2
  have mt := (B.window _ hw).2
  have ut := (B.window _ h₂.1).2
  have hl' := h₁.2 i
  have hu' := h₂.2 i
  simp only [coords, Function.comp_apply, coord] at hl' hu' ⊢
  rw [total_log B.dpos ht hl] at lt hl'
  rw [total_log B.dpos ht hu] at ut hu'
  rw [total_log B.dpos ht hm] at mt ⊢
  have hlog := Real.log_le_log (by positivity : 0 < (l : ℝ)) (by exact_mod_cast hlm : (l : ℝ) ≤ m)
  have hlog' := Real.log_le_log (by positivity : 0 < (m : ℝ)) (by exact_mod_cast hmu : (m : ℝ) ≤ u)
  rcases log_cases a t i with h|⟨v,h⟩
  · rw [h] at hl' ⊢
    have hd := B.dpos
    have hn : 0 ≤ Real.log (d * product t : ℕ) :=
      Real.log_nonneg (by exact_mod_cast Nat.mul_pos hd ht)
    refine hl'.trans ((div_le_div_iff₀ (by linarith) (by linarith)).mpr ?_)
    linarith [mul_le_mul_of_nonneg_right hlog hn]
  · rw [h] at hu' ⊢
    rw [le_div_iff₀ (by linarith)] at hu'
    rw [le_div_iff₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_left (add_le_add hlog' le_rfl) B.bpos.le).trans hu'

open Classical in
def window (d R Z M : ℕ) (b H : ℝ) (a : Counts r) (t : Counts j) (h : ℕ) :=
  (Ioc 0 M).filter fun p => slot H p = h ∧ Legal d R Z b a (headTuple p t)

theorem window_segment (B : Budget K b C F d R Z H X) (ht : 0 < product t) :
    Segment M (window d R Z M b H a t h) := by
  classical
  refine ⟨filter_subset _ _,?_⟩
  intro l m u h₁ h₂ hlm hmu
  obtain ⟨h₁,he,hg⟩ := mem_filter.mp h₁
  obtain ⟨h₂,he',hg'⟩ := mem_filter.mp h₂
  obtain ⟨hl,_⟩ := mem_Ioc.mp h₁
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl.trans_le hlm,hmu.trans (mem_Ioc.mp h₂).2⟩,
    le_antisymm ((slot_mono (hl.trans_le hlm) hmu H).trans he'.le)
      (he.ge.trans (slot_mono hl hlm H)),legal_between B ht hl hlm hmu hg hg'⟩

end FixedLayers.Transfer.Minor
