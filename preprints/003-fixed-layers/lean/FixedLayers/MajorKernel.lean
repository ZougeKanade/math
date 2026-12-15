module

public import FixedLayers.MajorDiscrepancy
public import FixedLayers.MajorInput
public import FixedLayers.TransferIntegral
public import FixedLayers.TransferScale
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Changing one coordinate at a time in a product integral -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Classical

namespace FixedLayers.Major

variable {j : ℕ} {B E M : ℝ}

def line {j : ℕ} (i : Fin (j+1)) (t : ℝ) (y : Fin j → ℝ) : Fin (j+1) → ℝ :=
  i.insertNth t y

theorem integral_line (μ : Fin (j+1) → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (i : Fin (j+1)) {f : (Fin (j+1) → ℝ) → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ y, ∫ t, f (line i t y) ∂μ i ∂Measure.pi (fun k => μ (i.succAbove k)) := by
  rw [← ((measurePreserving_piFinSuccAbove μ i).symm).integral_comp']
  exact integral_prod_symm _
    (bounded_integrable (hf.comp (MeasurableEquiv.piFinSuccAbove _ i).symm.measurable)
      (B := B) (fun _ => hb _))

theorem line_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ν : Measure (Fin j → ℝ)) [IsFiniteMeasure ν] (i : Fin (j+1))
    {f : (Fin (j+1) → ℝ) → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B) :
    Integrable (fun y => ∫ t, f (line i t y) ∂μ) ν := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => ℝ) i).symm
  have hi : Integrable (f ∘ e) (μ.prod ν) :=
    bounded_integrable (hf.comp e.measurable) (B := B) (fun _ => hb _)
  exact hi.integral_prod_right

private theorem pi_mass_le (μ : Fin j → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (h : ∀ i, (μ i).real Set.univ ≤ M) : (Measure.pi μ).real Set.univ ≤ M^j := by
  rw [Measure.real, Measure.pi_univ, ENNReal.toReal_prod]
  have hprod : (∏ i, ((μ i) Set.univ).toReal) ≤ ∏ _i : Fin j, M :=
    Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => by simpa [Measure.real] using h i)
  simpa using hprod

private theorem change_coordinate (μ ν : Fin (j+1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (i : Fin (j+1)) (he : ∀ k ≠ i, μ k = ν k)
    (hm : ∀ k, (μ k).real Set.univ ≤ M) (hE : 0 ≤ E)
    {f : (Fin (j+1) → ℝ) → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B)
    (h : ∀ y, ‖(∫ t, f (line i t y) ∂μ i) - ∫ t, f (line i t y) ∂ν i‖ ≤ E) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤ E * M^j := by
  have ht : (fun k => μ (i.succAbove k)) = (fun k => ν (i.succAbove k)) :=
    funext fun k => he _ (Fin.succAbove_ne i k)
  rw [integral_line μ i hf hb, integral_line ν i hf hb, ← ht,
    ← integral_sub (line_integrable _ _ i hf hb) (line_integrable _ _ i hf hb)]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall h)).trans
    (mul_le_mul_of_nonneg_left (pi_mass_le _ (fun _ => hm _)) hE)

theorem pi_discrepancy (μ ν : Fin (j+1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hm : ∀ i, (μ i).real Set.univ ≤ M) (hn : ∀ i, (ν i).real Set.univ ≤ M) (hE : 0 ≤ E)
    {f : (Fin (j+1) → ℝ) → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B)
    (h : ∀ i y, ‖(∫ t, f (line i t y) ∂μ i) - ∫ t, f (line i t y) ∂ν i‖ ≤ E) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤ (j+1 : ℝ) * (E * M^j) := by
  let mix := fun (s : Finset (Fin (j+1))) i => if i ∈ s then μ i else ν i
  haveI (s : Finset (Fin (j+1))) (i) : IsFiniteMeasure (mix s i) := by
    unfold mix
    split <;> infer_instance
  have aux (s : Finset (Fin (j+1))) :
      ‖(∫ x, f x ∂Measure.pi (mix s)) - ∫ x, f x ∂Measure.pi ν‖ ≤
        s.card * (E * M^j) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have he : ∀ k ≠ i, mix (insert i s) k = mix s k := fun k hk => by simp [mix,hk]
      have hm' : ∀ k, (mix (insert i s) k).real Set.univ ≤ M := by
        intro k
        unfold mix
        split
        · exact hm _
        · exact hn _
      have hc := change_coordinate (mix (insert i s)) (mix s) i he hm' hE hf hb
        (fun y => by simpa only [mix, Finset.mem_insert_self, ite_true, ite_eq_right hi] using h i y)
      apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ x, f x ∂Measure.pi (mix s)) _).trans
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (add_le_add hc ih).trans_eq (by ring)
  simpa [mix] using aux Finset.univ

end FixedLayers.Major

end

/-! # The amplitude in logarithmic prime coordinates -/

noncomputable section
open MeasureTheory Finset
open scoped Classical

namespace FixedLayers.Major

variable {r j K : ℕ} {a : Vec r} {x : Vec j} {H A B b C : ℝ}

def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*t : ℝ) : ℂ))

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp [phase,mul_add,Complex.exp_add]

def scale (a : Vec r) (x : Vec j) : ℝ := (∑ i, a i) + ∑ i, x i

def ratios (a : Vec r) (x : Vec j) : Vec (r+j) :=
  fun i => Fin.append a x i / scale a x

/-- Values on every boundary are specified by these exact inequalities. -/
def active (a : Vec r) (H A B b : ℝ) : Set (Vec j) :=
  {x | (∑ i, x i) ∈ Set.Ioc A B ∧ (∀ i, H ≤ x i) ∧
    ∀ i, b * scale a x ≤ Fin.append a x i}

def raw (F : Factors) (a : Vec r) (freq : ℝ) (x : Vec j) : ℂ :=
  (F (r+j) (ratios a x) : ℂ) * ((∏ i, x i)⁻¹ : ℝ) *
    (Real.exp (∑ i, x i) : ℝ) * phase (freq * Real.exp (∑ i, x i))

def kernel (F : Factors) (a : Vec r) (H A B b freq : ℝ) : Vec j → ℂ :=
  (active a H A B b).indicator (raw F a freq)

theorem append_continuous (a : Vec r) (i : Fin (r+j)) :
    Continuous (fun x : Vec j => Fin.append a x i) := by
  refine Fin.addCases ?_ ?_ i
  · intro k
    simp only [Fin.append_left]
    exact continuous_const
  · intro k
    simp only [Fin.append_right]
    exact continuous_apply _

theorem scale_continuous (a : Vec r) : Continuous (scale a (j := j)) :=
  continuous_const.add (continuous_finsetSum _ fun i _ => continuous_apply i)

theorem ratios_measurable (a : Vec r) : Measurable (ratios a (j := j)) :=
  Measurable.of_eval fun i =>
    (append_continuous a i).measurable.div (scale_continuous a).measurable

theorem active_measurable (a : Vec r) (H A B b : ℝ) :
    MeasurableSet (active a H A B b (j := j)) := by
  have hs : Continuous (fun x : Vec j => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  unfold active
  simp only [Set.setOf_and,Set.setOf_forall]
  exact (measurableSet_Ioc.preimage hs.measurable).inter
    ((MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (MeasurableSet.iInter fun i =>
        measurableSet_le (measurable_const.mul (scale_continuous a).measurable)
          (append_continuous a i).measurable))

theorem raw_measurable {F : Factors} (hf : Measurable (F (r+j))) (a : Vec r) (freq : ℝ) :
    Measurable (raw F a freq (j := j)) := by
  have hr : Measurable (ratios a (j := j)) := ratios_measurable a
  have h := hf.comp hr
  unfold raw phase
  change Measurable (fun x : Vec j =>
    ((F (r+j) ∘ ratios a) x : ℂ) * ((∏ i, x i)⁻¹ : ℝ) *
      (Real.exp (∑ i, x i) : ℝ) *
      Complex.exp (Complex.I * ((2*Real.pi*(freq*Real.exp (∑ i, x i)) : ℝ) : ℂ)))
  fun_prop

theorem active_scale (ha : ∀ i, 0 < a i) (hH : 1 ≤ H) (hj : 1 ≤ j)
    (hx : x ∈ active a H A B b) : 1 ≤ scale a x := by
  let i : Fin j := ⟨0,hj⟩
  have hs : x i ≤ ∑ k, x k :=
    single_le_sum (f := x) (fun k _ => by linarith [hx.2.1 k]) (mem_univ i)
  exact (hH.trans (hx.2.1 i)).trans
    (hs.trans (le_add_of_nonneg_left (sum_nonneg fun k _ => (ha k).le)))

theorem ratios_simplex (ha : ∀ i, 0 < a i) (hx : ∀ i, 0 < x i)
    (ht : 0 < scale a x) : ratios a x ∈ simplex (r+j) := by
  refine ⟨fun i => div_pos ?_ ht,?_⟩
  · refine Fin.addCases ?_ ?_ i
    · intro k
      simpa only [Fin.append_left] using ha k
    · intro k
      simpa only [Fin.append_right] using hx k
  · unfold ratios
    rw [← sum_div, Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    exact div_self ht.ne'

theorem active_ratios (ha : ∀ i, 0 < a i) (hH : 1 ≤ H) (hj : 1 ≤ j)
    (hx : x ∈ active a H A B b) :
    ratios a x ∈ simplex (r+j) ∧ ∀ i, b ≤ ratios a x i := by
  have ht := zero_lt_one.trans_le (active_scale ha hH hj hx)
  exact ⟨ratios_simplex ha (fun i => by linarith [hx.2.1 i]) ht,
    fun i => (le_div_iff₀ ht).mpr (hx.2.2 i)⟩

theorem line_sum (i : Fin (j+1)) (t : ℝ) (y : Vec j) :
    (∑ k, line i t y k) = t + ∑ k, y k := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [line,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

theorem line_prod (i : Fin (j+1)) (t : ℝ) (y : Vec j) :
    (∏ k, line i t y k) = t * ∏ k, y k := by
  rw [Fin.prod_univ_succAbove _ i]
  simp only [line,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

theorem append_line_cases (a : Vec r) (i : Fin (j+1)) (y : Vec j) (k : Fin (r+(j+1))) :
    (∀ t, Fin.append a (line i t y) k = t) ∨
      ∃ z : ℝ, ∀ t, Fin.append a (line i t y) k = z := by
  refine Fin.addCases ?_ ?_ k
  · intro w
    exact Or.inr ⟨a w,fun t => Fin.append_left ..⟩
  · intro w
    simp only [Fin.append_right]
    by_cases hw : w = i
    · subst w
      exact Or.inl fun t => Fin.insertNth_apply_same ..
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hw
      exact Or.inr ⟨y k,fun t => Fin.insertNth_apply_succAbove ..⟩

theorem active_line (a : Vec r) (i : Fin (j+1)) (y : Vec j) (hb : 0 ≤ b) :
    {t | line i t y ∈ active a H A B b}.OrdConnected := by
  refine ⟨fun s hs t ht u hu => ?_⟩
  change line i s y ∈ active a H A B b at hs
  change line i t y ∈ active a H A B b at ht
  obtain ⟨hsu,hut⟩ := hu
  refine ⟨?_,?_,?_⟩
  · have hl := hs.1.1
    have hr := ht.1.2
    rw [line_sum] at hl hr ⊢
    exact ⟨by linarith,by linarith⟩
  · intro k
    have h := hs.2.1 k
    by_cases he : k = i
    · subst k
      simp only [line,Fin.insertNth_apply_same] at h ⊢
      exact h.trans hsu
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
      simpa only [line,Fin.insertNth_apply_succAbove] using h
  · intro k
    have hl := hs.2.2 k
    have hr := ht.2.2 k
    simp only [scale,line_sum] at hl hr ⊢
    rcases append_line_cases a i y k with h | ⟨z,h⟩
    · rw [h] at hl hr ⊢
      rcases le_total b 1 with h'|h'
      · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hsu)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hut)]
    · rw [h] at hl hr ⊢
      have hsu' : (∑ k, y k) + u ≤ (∑ k, y k) + t := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hsu' hb]

theorem active_line_range (hH : 1 ≤ H) {i : Fin (j+1)} {t : ℝ} {y : Vec j}
    (hx : line i t y ∈ active a H A B b) : 1 ≤ t ∧ t ≤ B := by
  have ht := hx.2.1 i
  simp only [line,Fin.insertNth_apply_same] at ht
  have hsum : 0 ≤ ∑ k, y k := by
    refine sum_nonneg fun k _ => ?_
    have h := hx.2.1 (i.succAbove k)
    simp only [line,Fin.insertNth_apply_succAbove] at h
    linarith
  have hh := hx.1.2
  rw [line_sum] at hh
  exact ⟨hH.trans ht,by linarith⟩

end FixedLayers.Major

end

/-! # The logarithmic integration region and the exact support cutoff -/

noncomputable section
open MeasureTheory Finset
open scoped Classical

namespace FixedLayers.Major

open Transfer

variable {K r j d R Z : ℕ} {a : Vec r} {H A B U b C Y T γ : ℝ}

/-- Every point in the product window has enough total logarithm to make
the auxiliary lower cutoff strictly redundant on the supported core. -/
structure Region (a : Vec r) (H A B U b : ℝ) : Prop where
  pos : ∀ i, 0 < a i
  low : 1 ≤ H
  high : 0 ≤ B
  upper : B ≤ U
  cutoff : 0 < b
  room : ∀ s ∈ Set.Ioc A B, H < b * ((∑ i, a i) + s)

theorem sum_markLogs {v : Fin r → ℕ} (hv : ∀ i, (v i).Prime) :
    (∑ i, markLogs v i) = Real.log (∏ i, v i : ℕ) := by
  rw [Nat.cast_prod,Real.log_prod (fun i _ => by exact_mod_cast (hv i).ne_zero)]
  rfl

def bottom (b : ℝ) := min b 1 / 4

theorem bottom_pos (hb : 0 < b) : 0 < bottom b := by unfold bottom; positivity

theorem arc_region {v : Fin r → ℕ} (hv : Marks d v) (h : ArcScale Y T γ d)
    (hb : 0 < b) (hl : 1 ≤ bottom b * Real.log Y) :
    Region (markLogs v) (bottom b * Real.log Y) (Real.log (lowerCut Y T d))
      (Real.log (upperCut Y d)) (2 * Real.log Y) b := by
  have hy : 0 < Y := by linarith [h.y]
  have hx : 0 < Real.log Y := by linarith [h.log_one]
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast h.dpos
  have hd0 := zero_lt_one.trans_le hd
  have hr : 0 < (lowerCut Y T d : ℝ) := by exact_mod_cast h.lower_one
  refine ⟨fun i => Real.log_pos (by exact_mod_cast (hv.1 i).one_lt),hl,?_,?_,hb,?_⟩
  · by_cases hz : upperCut Y d = 0
    · simp [hz]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
  · by_cases hz : upperCut Y d = 0
    · simp [hz,hx.le]
    have hz' : 0 < (upperCut Y d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have he := Real.log_le_log hz' (h.upper_le.trans (div_le_self (by positivity) hd))
    rw [Real.log_mul (by norm_num) hy.ne'] at he
    linarith [Real.log_le_log (by norm_num) h.y]
  · intro s hs
    have he := h.lower_log (Real.exp s) ((Real.log_lt_iff_lt_exp hr).mp hs.1)
    rw [Real.log_mul hd0.ne' (Real.exp_pos _).ne',Real.log_exp] at he
    rw [sum_markLogs hv.1,hv.2,bottom]
    nlinarith [mul_le_mul_of_nonneg_left he hb.le,
      mul_le_mul_of_nonneg_right (min_le_left b 1) hx.le]

theorem Region.support (h : Region a H A B U b) {x : Vec j}
    (hx : x ∈ active a H A B b) : ∀ i, x i ∈ Set.Ioc H U := by
  intro i
  have he := hx.2.2 (Fin.natAdd r i)
  rw [Fin.append_right] at he
  have ht := single_le_sum (s := univ) (f := x)
    (fun k _ => zero_le_one.trans (h.low.trans (hx.2.1 k))) (mem_univ i)
  exact ⟨(h.room _ hx.1).trans_le he,ht.trans (hx.1.2.trans h.upper)⟩

theorem Region.zero (h : Region a H A B U b) {F : Factors}
    (hf : Shape K b C F) (hj : 1 ≤ j) (hr : r+j ≤ K)
    {x : Vec j} (hx : x ∈ logRegion A B) (hn : x ∉ active a H A B b) :
    F (r+j) (ratios a x) = 0 := by
  have ht : 0 < scale a x := by
    have hi := h.room _ hx.1
    exact pos_of_mul_pos_right ((zero_lt_one.trans_le h.low).trans hi) h.cutoff.le
  have hs := ratios_simplex h.pos hx.2 ht
  apply ((hf.2 _ (by omega) hr).2 _ hs).2.1
  by_contra! he
  have hb' (i) := (le_div_iff₀ ht).mp (he i)
  apply hn
  refine ⟨hx.1,fun i => ?_,hb'⟩
  have hi := hb' (Fin.natAdd r i)
  rw [Fin.append_right] at hi
  exact (h.room _ hx.1).le.trans hi

theorem Region.kernel_eq (h : Region a H A B U b) {F : Factors}
    (hf : Shape K b C F) (hj : 1 ≤ j) (hr : r+j ≤ K) {x : Vec j} (hx : x ∈ logRegion A B)
    (freq : ℝ) : kernel F a H A B b freq x = raw F a freq x := by
  unfold kernel
  by_cases he : x ∈ active a H A B b
  · exact Set.indicator_of_mem he _
  · rw [Set.indicator_of_notMem he,raw,h.zero hf hj hr hx he]
    simp

theorem Region.integrand (h : Region a H A B U b) {F : Factors}
    (hf : Shape K b C F) (hj : 1 ≤ j) (hr : r+j ≤ K)
    (freq : ℝ) (x : Vec j) :
    logIntegrand F a A B (fun s => phase (freq * Real.exp s)) x =
      kernel F a H A B b freq x / (j.factorial : ℂ) := by
  by_cases hx : x ∈ logRegion A B
  · rw [logIntegrand,Set.indicator_of_mem hx,h.kernel_eq hf hj hr hx,raw]
    change _ * ((Real.exp (∑ i, x i) * F (r+j) (ratios a x) /
      ((j.factorial : ℝ) * ∏ i, x i) : ℝ) : ℂ) = _
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · have hn : x ∉ active a H A B b := fun he =>
      hx ⟨he.1,fun i => zero_lt_one.trans_le (h.low.trans (he.2.1 i))⟩
    rw [logIntegrand,Set.indicator_of_notMem hx,kernel,Set.indicator_of_notMem hn,zero_div]

end FixedLayers.Major

end

/-! # The common unit average for every nonempty free tuple -/

noncomputable section
open Finset
open scoped Classical

namespace FixedLayers.Major

variable {q j : ℕ} [NeZero q]

def rep (u : (ZMod q)ˣ) : ℕ := (u : ZMod q).val

def unitAt (q p : ℕ) : (ZMod q)ˣ :=
  if h : p.Coprime q then ZMod.unitOfCoprime p h else 1

theorem unitAt_eq {p : ℕ} (hp : p.Coprime q) (u : (ZMod q)ˣ) :
    unitAt q p = u ↔ p % q = rep u := by
  have h : (unitAt q p : ZMod q) = p := by
    unfold unitAt
    rw [dif_pos hp, ZMod.coe_unitOfCoprime]
  rw [← ZMod.val_natCast,← h]
  exact ⟨fun he => by rw [he]; rfl,fun he => Units.ext (ZMod.val_injective q he)⟩

def character (s : ℤ) (u : (ZMod q)ˣ) : ℂ :=
  phase ((s : ℝ)/q * rep u)

def mean (q : ℕ) [NeZero q] (s : ℤ) : ℂ :=
  (∑ u : (ZMod q)ˣ, character s u) / (q.totient : ℂ)

theorem phase_int (n : ℤ) : phase n = 1 := by
  unfold phase
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  ring

theorem phase_mod (s : ℤ) (p : ℕ) :
    phase ((s : ℝ)/q * p) = phase ((s : ℝ)/q * (p%q : ℕ)) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have he : (s : ℝ)/q * p = (s : ℝ)/q * (p%q : ℕ) + ((s * (p/q : ℕ) : ℤ) : ℝ) := by
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    have hp : ((p % q : ℕ) : ℝ) + (q : ℝ) * ((p / q : ℕ) : ℝ) = (p : ℝ) := by
      exact_mod_cast Nat.mod_add_div p q
    have hcast : ((s * (p/q : ℕ) : ℤ) : ℝ) = (s : ℝ) * ((p/q : ℕ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_natCast]
    calc (s : ℝ)/q * p
        = (s : ℝ)/q * (((p % q : ℕ) : ℝ) + (q : ℝ) * ((p / q : ℕ) : ℝ)) := by rw [hp]
      _ = (s : ℝ)/q * (p % q : ℕ) + (s : ℝ) * ((p / q : ℕ) : ℝ) := by
            have h3 : ((q : ℝ))⁻¹ * ((q : ℝ) * ((p/q : ℕ) : ℝ)) = ((p/q : ℕ) : ℝ) := by
              rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
            have h2 : (s : ℝ)/q * ((q : ℝ) * ((p/q : ℕ) : ℝ)) = (s : ℝ) * ((p/q : ℕ) : ℝ) := by
              rw [div_eq_mul_inv, mul_assoc, h3]
            rw [mul_add, ← h2]
      _ = (s : ℝ)/q * (p % q : ℕ) + ((s * (p/q : ℕ) : ℤ) : ℝ) := by
            rw [← hcast]
  rw [he,phase_add,phase_int,mul_one]

theorem character_prod (s : ℤ) (v : Fin j → ℕ) (u : Fin j → (ZMod q)ˣ)
    (h : ∀ i, v i % q = rep (u i)) :
    character s (∏ i, u i) = phase ((s : ℝ)/q * (∏ i, v i : ℕ)) := by
  have he : ∀ i, (v i : ZMod q) = (u i : ZMod q) := fun i =>
    ZMod.val_injective q (by rw [ZMod.val_natCast]; exact h i)
  rw [phase_mod,← ZMod.val_natCast]
  unfold character rep
  rw [Nat.cast_prod,Units.coe_prod]
  simp only [he]

theorem mean_bound (q : ℕ) [NeZero q] (s : ℤ) : ‖mean q s‖ ≤ 1 := by
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  rw [mean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  apply (norm_sum_le _ _).trans
  simp [character,ZMod.card_units_eq_totient]

theorem product_character_sum (s : ℤ) :
    (∑ u : Fin (j+1) → (ZMod q)ˣ, character s (∏ i, u i)) =
      (q.totient : ℂ)^j * ∑ u : (ZMod q)ˣ, character s u := by
  rw [← (Fin.consEquiv (fun _ : Fin (j+1) => (ZMod q)ˣ)).sum_comp,
    Fintype.sum_prod_type_right]
  simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  have he (v : Fin j → (ZMod q)ˣ) :
      (∑ u : (ZMod q)ˣ, character s (u * ∏ i, v i)) =
        ∑ u : (ZMod q)ˣ, character s u :=
    Equiv.sum_comp (Equiv.mulRight (∏ i, v i)) (character s)
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    ZMod.card_units_eq_totient,Nat.cast_pow]

theorem weighted_character_sum (s : ℤ) (z : ℂ) :
    (∑ u : Fin (j+1) → (ZMod q)ˣ,
      character s (∏ i, u i) * ((1/(q.totient : ℂ))^(j+1) * z)) = mean q s * z := by
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  have hq : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [← sum_mul,product_character_sum,mean,pow_succ]
  field_simp
  have hqj : (q.totient : ℂ) ^ j ≠ 0 := pow_ne_zero j hq
  rw [div_pow, one_pow]
  rw [show ((q.totient : ℂ) ^ j * (∑ u, character s u)) * (1 / ((q.totient : ℂ) ^ j)) * z
      = ((q.totient : ℂ) ^ j * (1 / ((q.totient : ℂ) ^ j))) * ((∑ u, character s u) * z) by ring]
  rw [mul_one_div, div_self hqj, one_mul]

end FixedLayers.Major

end

/-!
# Explicit variation cost on a one-dimensional slice

The active slice is an interval. Its endpoints can carry jumps.
The estimates below compare two points inside the slice only.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical

namespace FixedLayers.Major

variable {r j K : ℕ} {a : Vec r} {y : Vec j} {i : Fin (j+1)}
  {H A B b C D P s t freq : ℝ} {F : Factors}

private theorem phase_diff (x y : ℝ) :
    ‖phase x - phase y‖ ≤ 2*Real.pi*|x-y| := by
  have he : phase x - phase y = phase y * (phase (x-y) - 1) := by
    rw [mul_sub, ← phase_add, show y + (x-y) = x by ring, mul_one]
  rw [he,norm_mul,norm_phase,one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y))
  rwa [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at h

private theorem exp_diff {x y : ℝ} (h : x ≤ y) (hb : y ≤ B) :
    |Real.exp y - Real.exp x| ≤ Real.exp B * (y-x) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
  have he := Real.add_one_le_exp (x-y)
  rw [Real.exp_sub] at he
  have hh := (le_div_iff₀ (Real.exp_pos _)).mp he
  nlinarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr h)]

private theorem ratio_diff (ha : ∀ k, 0 < a k) (hH : 1 ≤ H) (hst : s ≤ t)
    (hs : line i s y ∈ active a H A B b) (ht : line i t y ∈ active a H A B b)
    (k : Fin (r+(j+1))) :
    |ratios a (line i t y) k - ratios a (line i s y) k| ≤ 2*(t-s) := by
  have h1 := active_scale ha hH (Nat.succ_pos _) hs
  have h2 := active_scale ha hH (Nat.succ_pos _) ht
  have hx := (active_ratios ha hH (Nat.succ_pos _) hs).1
  have hz := hx.1 k
  have hu : ratios a (line i s y) k ≤ 1 :=
    (single_le_sum (f := ratios a (line i s y)) (fun w _ => (hx.1 w).le) (mem_univ k)).trans_eq hx.2
  have hd : scale a (line i t y) - scale a (line i s y) = t-s := by
    simp only [scale,line_sum]
    ring
  have hp (u : ℝ) (h : 1 ≤ scale a (line i u y)) :
      ratios a (line i u y) k * scale a (line i u y) = Fin.append a (line i u y) k :=
    div_mul_cancel₀ _ (by linarith)
  have hq : 0 ≤ Fin.append a (line i t y) k - Fin.append a (line i s y) k ∧
      Fin.append a (line i t y) k - Fin.append a (line i s y) k ≤ t-s := by
    rcases append_line_cases a i y k with h | ⟨z,h⟩ <;> rw [h,h] <;>
      constructor <;> linarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < scale a (line i t y))
  have he : |ratios a (line i t y) k - ratios a (line i s y) k| * scale a (line i t y) =
      |(ratios a (line i t y) k - ratios a (line i s y) k) * scale a (line i t y)| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < scale a (line i t y))]
  have hm := mul_nonneg hz.le (sub_nonneg.mpr hst)
  have hm' := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hst)
  have hb := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hst)
  have hp' := congrArg (fun u => ratios a (line i s y) k * u) hd
  rw [he,abs_le]
  constructor <;> linarith [hp s h1,hp t h2]

private theorem inverse_diff (hH : 1 ≤ H) (hst : s ≤ t)
    (hs : line i s y ∈ active a H A B b) (ht : line i t y ∈ active a H A B b) :
    |(∏ k, line i t y k)⁻¹ - (∏ k, line i s y k)⁻¹| ≤ t-s := by
  have hs1 := (active_line_range hH hs).1
  have ht1 := (active_line_range hH ht).1
  have hv : 1 ≤ ∏ k, y k := one_le_prod₀ (fun k _ => by
    have h := hs.2.1 (i.succAbove k)
    simpa only [line,Fin.insertNth_apply_succAbove] using hH.trans h)
  have hs0 := zero_lt_one.trans_le hs1
  have ht0 := zero_lt_one.trans_le ht1
  have hv0 := zero_lt_one.trans_le hv
  rw [line_prod,line_prod,abs_sub_comm,
    show (s * ∏ k, y k)⁻¹ - (t * ∏ k, y k)⁻¹ = (t-s)/(s*t*∏ k, y k) by field_simp <;> ring,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) (by positivity))]
  exact div_le_self (sub_nonneg.mpr hst) (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hs1 ht1) hv)

private structure Pair (u v : ℂ) (M D δ : ℝ) : Prop where
  bound : ‖u‖ ≤ M
  bound' : ‖v‖ ≤ M
  diff : ‖v-u‖ ≤ D*δ

private theorem Pair.mul {u v x z : ℂ} {M N U V δ : ℝ}
    (h : Pair u v M U δ) (g : Pair x z N V δ) :
    Pair (u*x) (v*z) (M*N) (U*N + M*V) δ := by
  have hm := (norm_nonneg _).trans h.bound
  have hn := (norm_nonneg _).trans g.bound
  refine ⟨by rw [norm_mul]; exact mul_le_mul h.bound g.bound (norm_nonneg _) hm,
    by rw [norm_mul]; exact mul_le_mul h.bound' g.bound' (norm_nonneg _) hm,?_⟩
  rw [show v*z-u*x = z*(v-u) + u*(z-x) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul g.bound' h.diff (norm_nonneg _) hn)
    (mul_le_mul h.bound g.diff (norm_nonneg _) hm)).trans_eq (by ring)

def rate (K : ℕ) (C D P B : ℝ) : ℝ :=
  (D * 2 * K + (1+|C|) * (2 + 2*Real.pi*P)) * Real.exp B

theorem rate_nonneg (K : ℕ) (C B : ℝ) (hD : 0 ≤ D) (hP : 0 ≤ P) :
    0 ≤ rate K C D P B := by unfold rate; positivity

theorem raw_bound (ha : ∀ k, 0 < a k) (hH : 1 ≤ H)
    (hf : Shape K b C F) (hr : r+(j+1) ≤ K) (x : Vec (j+1))
    (hx : x ∈ active a H A B b) (freq : ℝ) :
    ‖raw F a freq x‖ ≤ (1+|C|)*Real.exp B := by
  have hc := hf.abs_le (by omega) hr (active_ratios ha hH (Nat.succ_pos _) hx).1
  have hp : 1 ≤ ∏ k, x k := one_le_prod₀ (fun k _ => hH.trans (hx.2.1 k))
  simp only [raw,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Real.abs_exp,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hp))]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hp) |>.trans hc)
    (Real.exp_le_exp.mpr hx.1.2) (Real.exp_pos _).le (by positivity)

theorem raw_diff (ha : ∀ k, 0 < a k) (hH : 1 ≤ H)
    (hf : Shape K b C F) (hr : r+(j+1) ≤ K) (hD : 0 ≤ D)
    (hlip : ∀ x ∈ simplex (r+(j+1)), ∀ z ∈ simplex (r+(j+1)),
      (∀ k, b ≤ x k) → (∀ k, b ≤ z k) → |F _ x - F _ z| ≤ D * ∑ k, |x k - z k|)
    (hlam : |freq| * Real.exp B ≤ P) (hst : s ≤ t)
    (hs : line i s y ∈ active a H A B b) (ht : line i t y ∈ active a H A B b) :
    ‖raw F a freq (line i t y) - raw F a freq (line i s y)‖ ≤ rate K C D P B * (t-s) := by
  have xs := active_ratios ha hH (Nat.succ_pos _) hs
  have xt := active_ratios ha hH (Nat.succ_pos _) ht
  let S := ∑ k, line i s y k
  let T := ∑ k, line i t y k
  have hd : T-S = t-s := by simp only [T,S,line_sum]; ring
  have he := exp_diff (show S ≤ T by linarith) ht.1.2
  rw [hd] at he
  have hf' : Pair (F _ (ratios a (line i s y))) (F _ (ratios a (line i t y)))
      (1+|C|) (D*2*K) (t-s) := by
    constructor
    · simpa using hf.abs_le (by omega) hr xs.1
    · simpa using hf.abs_le (by omega) hr xt.1
    · rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      apply (hlip _ xt.1 _ xs.1 xt.2 xs.2).trans
      have hh := sum_le_sum (s := univ) (fun k _ => ratio_diff ha hH hst hs ht k)
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      have hk : ((r+(j+1) : ℕ) : ℝ) ≤ K := by exact_mod_cast hr
      apply (mul_le_mul_of_nonneg_left hh hD).trans
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ 2*(t-s))) hD).trans_eq
      ring
  have hprod (x : Vec (j+1)) (hx : x ∈ active a H A B b) :
      ‖(((∏ k, x k)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    have hp : 1 ≤ ∏ k, x k := one_le_prod₀ (fun k _ => hH.trans (hx.2.1 k))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hp))]
    exact inv_le_one_of_one_le₀ hp
  have hp : Pair ((∏ k, line i s y k)⁻¹ : ℝ) ((∏ k, line i t y k)⁻¹ : ℝ) 1 1 (t-s) :=
    ⟨hprod _ hs,hprod _ ht,by
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,one_mul]
      exact inverse_diff hH hst hs ht⟩
  have hq : Pair (Real.exp S) (Real.exp T) (Real.exp B) (Real.exp B) (t-s) := by
    constructor
    · simpa [Complex.norm_real,Real.abs_exp] using Real.exp_le_exp.mpr hs.1.2
    · simpa [Complex.norm_real,Real.abs_exp] using Real.exp_le_exp.mpr ht.1.2
    · rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hv : Pair (phase (freq * Real.exp S)) (phase (freq * Real.exp T)) 1
      (2*Real.pi*P) (t-s) := by
    refine ⟨(norm_phase _).le,(norm_phase _).le,(phase_diff _ _).trans ?_⟩
    rw [← mul_sub,abs_mul]
    have h := mul_le_mul_of_nonneg_left he (abs_nonneg freq)
    rw [← mul_assoc] at h
    rw [mul_assoc (2*Real.pi)]
    exact mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right hlam (sub_nonneg.mpr hst))) (by positivity)
  apply ((((hf'.mul hp).mul hq).mul hv).diff).trans_eq
  unfold rate
  ring

def cost (K : ℕ) (C D P B : ℝ) : ℝ :=
  (1+|C|)*Real.exp B + rate K C D P B * B

theorem cost_nonneg (K : ℕ) (C : ℝ) (hD : 0 ≤ D) (hP : 0 ≤ P) (hB : 0 ≤ B) :
    0 ≤ cost K C D P B :=
  add_nonneg (by positivity) (mul_nonneg (rate_nonneg K C B hD hP) hB)

theorem kernel_product_error
    (μ ν : Fin (j+1) → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    {E M : ℝ} (hm : ∀ i, (μ i).real Set.univ ≤ M) (hn : ∀ i, (ν i).real Set.univ ≤ M)
    (hc : ∀ i, Close (μ i) (ν i) E) (hE : 0 ≤ E)
    (ha : ∀ k, 0 < a k) (hH : 1 ≤ H) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hf : Shape K b C F) (hr : r+(j+1) ≤ K) (hD : 0 ≤ D)
    (hlip : ∀ x ∈ simplex (r+(j+1)), ∀ z ∈ simplex (r+(j+1)),
      (∀ k, b ≤ x k) → (∀ k, b ≤ z k) → |F _ x - F _ z| ≤ D * ∑ k, |x k - z k|)
    (hlam : |freq| * Real.exp B ≤ P) (A : ℝ) :
    ‖(∫ x, kernel F a H A B b freq x ∂Measure.pi μ) -
      ∫ x, kernel F a H A B b freq x ∂Measure.pi ν‖ ≤
        (j+1 : ℝ) * (10*E*cost K C D P B * M^j) := by
  have hP : 0 ≤ P := (by positivity : 0 ≤ |freq| * Real.exp B).trans hlam
  have hR := rate_nonneg K C B hD hP
  have hC := cost_nonneg K C hD hP hB
  have hraw := raw_measurable (hf.2 _ (by omega) hr).1 a freq
  apply pi_discrepancy μ ν hm hn (by positivity)
    (hraw.indicator (active_measurable a H A B b)) (B := (1+|C|)*Real.exp B) ?_ ?_
  · intro x
    by_cases hx : x ∈ active a H A B b
    · rw [Set.indicator_of_mem hx]
      exact raw_bound ha hH hf hr _ hx _
    · rw [Set.indicator_of_notMem hx,norm_zero]
      positivity
  · intro i y
    let I := {t | line i t y ∈ active a H A B b}
    let f := fun t => raw F a freq (line i t y)
    have he : (fun t => (active a H A B b).indicator (raw F a freq) (line i t y)) = I.indicator f := by
      funext t
      by_cases ht : line i t y ∈ active a H A B b <;> simp [I,f,ht]
    have hm' : Measurable (line i · y) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => ℝ) i).symm.measurable.comp
        (measurable_id.prodMk measurable_const)
    rw [he]
    apply controlled_error (hc i) (active_line a i y hb) hC
      (hraw.comp hm') (g := fun t => rate K C D P B * t) (measurable_const.mul measurable_id)
    · intro t ht
      exact (raw_bound ha hH hf hr _ ht _).trans (le_add_of_nonneg_right (mul_nonneg hR hB))
    · intro t ht
      obtain ⟨ht1,ht2⟩ := active_line_range hH ht
      exact ⟨mul_nonneg hR (by linarith),
        (mul_le_mul_of_nonneg_left ht2 hR).trans (le_add_of_nonneg_left (by positivity))⟩
    · intro s hs t ht hst
      rw [← mul_sub]
      exact raw_diff ha hH hf hr hD hlip hlam hst hs ht

end FixedLayers.Major

end
