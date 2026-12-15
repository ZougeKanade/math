module

public import FixedLayers.TransferIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import FixedLayers.TransferScale

/-! # Continuous normalization and the major arc conclusion -/

@[expose] public section

/-! # Fubini with the sum of the coordinates as the outer variable -/

noncomputable section
open MeasureTheory Finset
namespace FixedLayers.Transfer

/-- Insert the coordinate determined by the sum. -/
def splice {j : ℕ} (s : ℝ) (u : Vec j) : Vec (j+1) :=
  Fin.cons (s - ∑ i, u i) u

@[simp] theorem sum_splice {j : ℕ} (s : ℝ) (u : Vec j) : ∑ i, splice s u i = s := by
  simp [splice, Fin.sum_univ_succ]

def shear (j : ℕ) : Vec j × ℝ ≃ᵐ Vec j × ℝ where
  toFun p := (p.1,p.2 - ∑ i, p.1 i)
  invFun p := (p.1,p.2 + ∑ i, p.1 i)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : Vec j × ℝ => (p.1,p.2 - ∑ i, p.1 i))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : Vec j × ℝ => (p.1,p.2 + ∑ i, p.1 i))
    fun_prop

theorem shear_preserving (j : ℕ) :
    MeasurePreserving (shear j) (volume.prod volume) (volume.prod volume) := by
  refine (MeasurePreserving.id (volume : Measure (Vec j))).skew_product
    (g := fun u s => s - ∑ i, u i) ?_ ?_
  · unfold Function.uncurry
    fun_prop
  · exact ae_of_all _ fun u => by
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure ℝ) (-(∑ i, u i))).map_eq

theorem integral_splice {j : ℕ} {f : Vec (j+1) → ℂ} (hf : Integrable f volume) :
    (∫ z, f z) = (∫ s : ℝ, ∫ u : Vec j, f (splice s u)) ∧
    Integrable (fun s : ℝ => ∫ u : Vec j, f (splice s u)) volume := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => ℝ) 0).symm
  let t := (shear j).trans (MeasurableEquiv.prodComm.trans e)
  have hp : MeasurePreserving t (volume.prod volume) volume :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (j+1) => ℝ) 0).symm.comp
      Measure.measurePreserving_swap).comp (shear_preserving j)
  have he (p : Vec j × ℝ) : t p = splice p.2 p.1 := by
    change e (p.2 - ∑ i, p.1 i,p.1) = _
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq, splice]
  have hi := (hp.integrable_comp_emb t.measurableEmbedding).mpr hf
  have h := (hp.integral_comp' f).symm.trans (integral_prod_symm _ hi)
  exact by simpa only [Function.comp_apply,he] using And.intro h hi.integral_prod_right

/-- Dilation in the independent coordinates, including dimension zero. -/
theorem integral_dilate {j : ℕ} (f : Vec j → ℂ) {D : ℝ} (hd : 0 < D) :
    (∫ u, f u) = ((D ^ j : ℝ) : ℂ) * ∫ u, f (D • u) := by
  rw [Measure.integral_comp_smul_of_nonneg volume f D (hR := hd.le)]
  rw [Module.finrank_pi, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv]
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_pos hd j).ne'), one_mul]

end FixedLayers.Transfer
end

/-! # Absolute integrability of the continuous major-arc kernels -/

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace FixedLayers.Transfer

theorem logRegion_measurable (A B : ℝ) (j : ℕ) :
    MeasurableSet (logRegion A B (j := j)) := by
  have hs : Measurable (fun z : Vec j => ∑ i, z i) := by fun_prop
  have hp : MeasurableSet {z : Vec j | ∀ i, 0 < z i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  exact ((measurableSet_Ioc (a := A) (b := B)).preimage hs).inter hp

theorem logRatios_measurable {r : ℕ} (a : Vec r) (j : ℕ) :
    Measurable (logRatios a (j := j)) := by
  refine Measurable.of_eval fun i => ?_
  have h : Measurable (fun z : Vec j => Fin.append a z i) := by
    induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> fun_prop
  exact h.div (by fun_prop)

theorem logIntegrand_measurable {r j : ℕ} {F : Factors} (hf : Measurable (F (r+j)))
    (a : Vec r) (A B : ℝ) {phase : ℝ → ℂ} (hp : Continuous phase) :
    Measurable (logIntegrand F a A B (j := j) phase) := by
  refine Measurable.indicator ?_ (logRegion_measurable _ _ _)
  have h : Measurable (fun z : Vec j => F (r+j) (logRatios a z)) :=
    hf.comp (logRatios_measurable a j)
  have hs : Measurable (fun z : Vec j => ∑ i, z i) := by fun_prop
  have hprod : Measurable (fun z : Vec j => (j.factorial : ℝ) * ∏ i, z i) := by fun_prop
  exact (hp.measurable.comp hs).mul
    (Complex.measurable_ofReal.comp (((Real.measurable_exp.comp hs).mul h).div hprod))

theorem logRatios_simplex {r j : ℕ} {a : Vec r} {z : Vec j}
    (ha : ∀ i, 0 < a i) (hz : ∀ i, 0 < z i)
    (hd : 0 < (∑ i, a i) + ∑ i, z i) :
    logRatios a z ∈ simplex (r+j) := by
  refine ⟨fun i => div_pos ?_ hd,?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using ha i
    | right i => simpa using hz i
  · simp only [logRatios, ← sum_div, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      div_self hd.ne']

theorem logIntegrand_integrable {K r j : ℕ} {F : Factors} {b C A B δ : ℝ}
    (hf : Shape K b C F) (hb : 0 < b) (h₁ : 1 ≤ r+j) (h₂ : r+j ≤ K)
    {a : Vec r} (ha : ∀ i, 0 < a i) (hδ : 0 < δ)
    (hd : ∀ s ∈ Set.Ioc A B, δ ≤ (∑ i, a i) + s)
    {phase : ℝ → ℂ} (hp : Continuous phase) (hp' : ∀ s, ‖phase s‖ ≤ 1) :
    Integrable (logIntegrand F a A B (j := j) phase) volume := by
  let box := Set.Icc (0 : Vec j) (fun _ => B)
  let M := Real.exp B * (1 + |C|) / ((j.factorial : ℝ) * (b*δ)^j)
  have hm : 0 ≤ M := by unfold M; positivity
  have hi : Integrable (box.indicator (fun _ => M)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  apply hi.mono' (logIntegrand_measurable (hf.2 _ h₁ h₂).1 a A B hp).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ logRegion A B
  · have hx : z ∈ box := by
      refine ⟨fun i => (hz.2 i).le,fun i => ?_⟩
      exact (single_le_sum (f := z) (fun k _ => (hz.2 k).le) (mem_univ i)).trans hz.1.2
    rw [Set.indicator_of_mem hx, logIntegrand, Set.indicator_of_mem hz]
    have hs := hd _ hz.1
    have hv := logRatios_simplex ha hz.2 (hδ.trans_le hs)
    by_cases hn : F (r+j) (logRatios a z) = 0
    · simpa [hn] using hm
    have hl (i : Fin j) : b*δ ≤ z i := by
      have h : b ≤ logRatios a z (Fin.natAdd r i) := le_of_not_gt fun h =>
        hn (((hf.2 _ h₁ h₂).2 _ hv).2.1 ⟨_,h⟩)
      rw [logRatios,Fin.append_right] at h
      exact (mul_le_mul_of_nonneg_left hs hb.le).trans ((le_div_iff₀ (hδ.trans_le hs)).mp h)
    have hprod : (b*δ)^j ≤ ∏ i, z i := by
      simpa using prod_le_prod₀ (s := (univ : Finset (Fin j)))
        (f := fun _ => b*δ) (g := z) (fun _ _ => by positivity) (fun i _ => hl i)
    have hprod' := (pow_pos (mul_pos hb hδ) j).trans_le hprod
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hp' _)).trans
    rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos
      (by positivity : 0 < (j.factorial : ℝ) * ∏ i, z i)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (Real.exp_le_exp.mpr hz.1.2) (hf.abs_le h₁ h₂ hv)
        (abs_nonneg _) (Real.exp_pos _).le) (by positivity)
      (mul_le_mul_of_nonneg_left hprod (by positivity))
  · rw [logIntegrand, Set.indicator_of_notMem hz, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hm) _

end FixedLayers.Transfer
end

/-! # Exact normalization of each logarithmic fiber -/

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace FixedLayers.Transfer

def totalLog {r : ℕ} (a : Vec r) (s : ℝ) : ℝ := (∑ i, a i) + s

def markAt {r : ℕ} (a : Vec r) (s : ℝ) : Vec r := fun i => a i / totalLog a s

theorem fiberSet_measurable {r j : ℕ} (y : Vec r) : MeasurableSet (fiberSet (j := j) y) := by
  unfold fiberSet
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter ?_
  intro i
  apply measurableSet_lt measurable_const
  induction i using Fin.cases with
  | zero => simp only [freePoint, Fin.cons_zero]; fun_prop
  | succ i => simp only [freePoint, Fin.cons_succ]; exact measurable_pi_apply _

theorem splice_scale {r j : ℕ} {a : Vec r} {s : ℝ} (hd : 0 < totalLog a s) (u : Vec j) :
    splice s (totalLog a s • u) = totalLog a s • freePoint (markAt a s) u := by
  funext i
  induction i using Fin.cases with
  | zero =>
    simp only [splice,freePoint,Fin.cons_zero,Pi.smul_apply,smul_eq_mul,markAt,
      ← mul_sum, ← sum_div]
    have he : (∑ i, a i) + s = totalLog a s := rfl
    field_simp
    nlinarith
  | succ i => simp [splice,freePoint]

theorem logRatios_splice {r j : ℕ} {a : Vec r} {s : ℝ} (hd : 0 < totalLog a s) (u : Vec j) :
    logRatios a (splice s (totalLog a s • u)) =
      Fin.append (markAt a s) (freePoint (markAt a s) u) := by
  funext i
  rw [logRatios,sum_splice]
  change Fin.append a (splice s (totalLog a s • u)) i / totalLog a s = _
  rw [splice_scale hd]
  induction i using Fin.addCases with
  | left i => simp [markAt]
  | right i => simp [hd.ne']

theorem logRegion_splice {r j : ℕ} {a : Vec r} {s A B : ℝ}
    (hs : s ∈ Set.Ioc A B) (hd : 0 < totalLog a s) (u : Vec j) :
    splice s (totalLog a s • u) ∈ logRegion A B ↔ u ∈ fiberSet (markAt a s) := by
  change ((∑ i, splice s (totalLog a s • u) i) ∈ Set.Ioc A B ∧ _) ↔ _
  rw [sum_splice, and_iff_right hs, splice_scale hd]
  exact forall_congr' fun i => mul_pos_iff_of_pos_left hd

theorem fiber_jacobian {j : ℕ} {D : ℝ} (hd : 0 < D) (x : Vec (j+1)) (U V : ℝ) :
    D ^ j * (U * V / (((j+1).factorial : ℝ) * ∏ i, (D • x) i)) =
      U / D * (V * density x) := by
  simp only [density, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, pow_succ, div_eq_mul_inv, mul_inv]
  have hp : D ^ j ≠ 0 := (pow_pos hd _).ne'
  field_simp

def fiberValue (F : Factors) {r j : ℕ} (y : Vec r) : Vec j → ℝ :=
  (fiberSet y).indicator fun u => F _ (Fin.append y (freePoint y u)) * density (freePoint y u)

theorem scaled_integrand {r j : ℕ} (F : Factors) {a : Vec r} {s A B : ℝ} (phase : ℝ → ℂ)
    (hs : s ∈ Set.Ioc A B) (hd : 0 < totalLog a s) (u : Vec j) :
    ((totalLog a s ^ j : ℝ) : ℂ) *
        logIntegrand F a A B phase (splice s (totalLog a s • u)) =
      (phase s * ((Real.exp s / totalLog a s : ℝ) : ℂ)) * (fiberValue F (markAt a s) u : ℂ) := by
  by_cases hu : u ∈ fiberSet (markAt a s)
  · rw [logIntegrand,Set.indicator_of_mem ((logRegion_splice hs hd u).mpr hu),
        fiberValue,Set.indicator_of_mem hu,sum_splice,logRatios_splice hd,splice_scale hd]
    rw [mul_left_comm, ← Complex.ofReal_mul, fiber_jacobian hd, Complex.ofReal_mul, mul_assoc]
  · rw [logIntegrand,Set.indicator_of_notMem (mt (logRegion_splice hs hd u).mp hu),
      fiberValue,Set.indicator_of_notMem hu,Complex.ofReal_zero,mul_zero,mul_zero]

theorem splice_integral {r : ℕ} (j : ℕ) (F : Factors) {a : Vec r} {s A B : ℝ}
    (phase : ℝ → ℂ) (hd : s ∈ Set.Ioc A B → 0 < totalLog a s) :
    (∫ u : Vec j, logIntegrand F a A B phase (splice s u)) =
      (Set.Ioc A B).indicator
        (fun t => phase t * ((Real.exp t / totalLog a t : ℝ) : ℂ) *
          (fiberTerm F (markAt a t) j : ℂ)) s := by
  by_cases hs : s ∈ Set.Ioc A B
  · rw [Set.indicator_of_mem hs, integral_dilate (fun u : Vec j =>
      logIntegrand F a A B phase (splice s u)) (hd hs), ← integral_const_mul]
    simp_rw [scaled_integrand F phase hs (hd hs)]
    rw [integral_const_mul, integral_complex_ofReal]
    simp only [fiberValue, integral_indicator (fiberSet_measurable _), fiberTerm]
  · rw [Set.indicator_of_notMem hs]
    have h (u : Vec j) : splice s u ∉ logRegion A B := by
      intro hu
      exact hs (by simpa using hu.1)
    have hh (u : Vec j) : logIntegrand F a A B phase (splice s u) = 0 :=
      Set.indicator_of_notMem (h u) _
    simp only [hh,integral_zero]

theorem logMain_eq {K r : ℕ} {F : Factors} {a : Vec r} {A B : ℝ} {phase : ℝ → ℂ}
    (hi : ∀ j ∈ range (K-r), Integrable (logIntegrand F a A B (j := j+1) phase) volume)
    (hd : ∀ s ∈ Set.Ioc A B, 0 < totalLog a s) :
    logMain K F a A B phase =
      ∫ s in Set.Ioc A B, phase s * ((Real.exp s / totalLog a s : ℝ) : ℂ) *
        (marginal K F (markAt a s) : ℂ) := by
  let g (j : ℕ) (s : ℝ) := ∫ u : Vec j, logIntegrand F a A B phase (splice s u)
  have he (j) (hj : j ∈ range (K-r)) := (integral_splice (hi j hj)).1
  have hg (j) (hj : j ∈ range (K-r)) : Integrable (g j) volume :=
    (integral_splice (hi j hj)).2
  rw [logMain,sum_congr rfl he,← integral_finsetSum _ hg,← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [g,splice_integral _ _ phase (hd s)]
  by_cases hs : s ∈ Set.Ioc A B
  · simp only [Set.indicator_of_mem hs,marginal,Complex.ofReal_sum,mul_sum]
  · simp only [Set.indicator_of_notMem hs,sum_const_zero]

end FixedLayers.Transfer
end

/-! # Applying uniform marginal cancellation to the continuous main term -/

noncomputable section
open Finset Filter MeasureTheory
namespace FixedLayers.Transfer

theorem markLogs_pos {r d : ℕ} {a : Fin r → ℕ} (ha : Marks d a) (i : Fin r) :
    0 < markLogs a i := Real.log_pos (by exact_mod_cast (ha.1 i).one_lt)

theorem sum_markLogs {r d : ℕ} {a : Fin r → ℕ} (ha : Marks d a) :
    ∑ i, markLogs a i = Real.log d := by
  have hn : ∀ i ∈ univ, (a i : ℝ) ≠ 0 := fun i _ => by exact_mod_cast (ha.1 i).ne_zero
  simp only [markLogs, ← Real.log_prod hn, ← Nat.cast_prod, ha.2]

theorem ArcScale.window {Y T γ : ℝ} {d : ℕ} (h : ArcScale Y T γ d) {s : ℝ}
    (hs : s ∈ Set.Ioc (Real.log (lowerCut Y T d)) (Real.log (upperCut Y d))) :
    (lowerCut Y T d : ℝ) < Real.exp s ∧ Real.exp s ≤ 2*Y/d ∧ 0 ≤ s := by
  have hr : (1 : ℝ) ≤ lowerCut Y T d := by exact_mod_cast h.lower_one
  have h₀ := Real.log_nonneg hr
  have hz : 0 < upperCut Y d := by
    by_contra! hn
    have he := Nat.eq_zero_of_le_zero hn
    have hh := hs.2
    rw [he,Nat.cast_zero,Real.log_zero] at hh
    linarith [hs.1]
  refine ⟨(Real.log_lt_iff_lt_exp (by linarith)).mp hs.1,?_,h₀.trans hs.1.le⟩
  exact ((Real.le_log_iff_exp_le (by positivity)).mp hs.2).trans h.upper_le

theorem ArcScale.total {Y T γ : ℝ} {d r : ℕ} (h : ArcScale Y T γ d)
    {a : Fin r → ℕ} (ha : Marks d a) {s : ℝ}
    (hs : s ∈ Set.Ioc (Real.log (lowerCut Y T d)) (Real.log (upperCut Y d))) :
    Real.log Y / 2 ≤ totalLog (markLogs a) s ∧
      (∀ i, 0 < markAt (markLogs a) s i) ∧ (∑ i, markAt (markLogs a) s i) ≤ γ := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h.dpos
  have he : Real.log (d * Real.exp s) = totalLog (markLogs a) s := by
    rw [Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp,totalLog,sum_markLogs ha]
  have hl := h.lower_log _ (h.window hs).1
  have hm := h.mark_le _ (h.window hs).1
  rw [he] at hl hm
  refine ⟨hl,fun i => div_pos (markLogs_pos ha i) (by linarith [h.log_one]),?_⟩
  simpa only [markAt,← sum_div,sum_markLogs ha] using hm

theorem ArcScale.window_length {Y T γ : ℝ} {d : ℕ} (h : ArcScale Y T γ d) :
    volume.real (Set.Ioc (Real.log (lowerCut Y T d)) (Real.log (upperCut Y d))) ≤
      2 * Real.log Y := by
  rw [Real.volume_real_Ioc]
  refine max_le ?_ (by linarith [h.log_one])
  by_cases he : upperCut Y d = 0
  · rw [he,Nat.cast_zero,Real.log_zero]
    linarith [Real.log_nonneg (show (1:ℝ) ≤ lowerCut Y T d by exact_mod_cast h.lower_one),h.log_one]
  have hp : 0 < (upperCut Y d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  have hy : 0 < Y := by linarith [h.y]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast h.dpos
  have hh := Real.log_le_log hp
    (h.upper_le.trans (div_le_self (by positivity) hd))
  rw [Real.log_mul (by norm_num) hy.ne'] at hh
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) h.y,
    Real.log_nonneg (show (1:ℝ) ≤ lowerCut Y T d by exact_mod_cast h.lower_one)]

theorem logMain_bound {K r d : ℕ} {b C γ Y T E : ℝ} {F : Factors}
    (hf : Shape K b C F) (hb : 0 < b) (h : ArcScale Y T γ d) (hr : r < K)
    {a : Fin r → ℕ} (ha : Marks d a)
    {phase : ℝ → ℂ} (hp : Continuous phase) (hp' : ∀ t, ‖phase t‖ ≤ 1)
    (hE : 0 ≤ E) (he : ∀ y : Vec r, (∀ i, 0 < y i) → (∑ i, y i) ≤ γ → |marginal K F y| ≤ E) :
    ‖logMain K F (markLogs a) (Real.log (lowerCut Y T d))
      (Real.log (upperCut Y d)) phase‖ ≤ 4 * (2*Y/d) * E := by
  have hy : 0 < Y := by linarith [h.y]
  have hx : 0 < Real.log Y / 2 := by linarith [h.log_one]
  have hi (j) (hj : j ∈ range (K-r)) :=
    logIntegrand_integrable (j := j+1) hf hb (by omega)
      (by have := mem_range.mp hj; omega) (markLogs_pos ha) hx
      (A := Real.log (lowerCut Y T d)) (B := Real.log (upperCut Y d))
      (fun _ hs => (h.total ha hs).1) hp hp'
  rw [logMain_eq hi (fun _ hs => hx.trans_le (h.total ha hs).1)]
  apply (norm_setIntegral_le_of_norm_le_const (C := ((2*Y/d)/(Real.log Y / 2))*E)
    measure_Ioc_lt_top ?_).trans
  · apply (mul_le_mul_of_nonneg_left h.window_length (by positivity)).trans_eq
    have hx' : 0 < Real.log Y := by linarith
    field_simp
    <;> ring
  · intro s hs
    obtain ⟨hl,hm,hn⟩ := h.total ha hs
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (div_pos (Real.exp_pos _) (hx.trans_le hl))]
    apply mul_le_mul _ (he _ hm hn) (abs_nonneg _) (by positivity)
    apply (mul_le_of_le_one_left (div_pos (Real.exp_pos _) (hx.trans_le hl)).le (hp' s)).trans
    exact div_le_div₀ (by positivity) (h.window hs).2.1 hx hl

theorem majorEstimate_of_comparison {K : ℕ} {b C γ θ : ℝ} {F : ℝ → Factors}
    (hθ : 0 < θ) (hθγ : θ < γ) (hγ : γ < 1)
    (hf : AnalyticProfile K b C γ F) (hc : MajorComparison K θ F) : MajorEstimate K θ F := by
  intro T L ht hl
  obtain ⟨c,hc₀,hc'⟩ := hc T L ht hl
  obtain ⟨e,he₀,he⟩ := hf.marginal_small T ht
  refine ⟨c + 4*e,by positivity,?_⟩
  filter_upwards [eventually_arcScale hθ hθγ hγ T,hf.shape,hc',he] with Y hs hshape hcomp hm
  intro d hd hsq r hr a ha ξ s q hq hcop hden herr
  obtain ⟨w,phase,hw,hp,hp',hb⟩ := hcomp d hd hsq r hr a ha ξ s q hq hcop hden herr
  have h := hs d hd
  have hx : 0 < Real.log Y := by linarith [h.log_one]
  have hi := logMain_bound hshape hf.cutoff_pos h hr ha hp hp'
    (by positivity : 0 ≤ e / Real.log Y ^ T) (hm r hr)
  have hi' := (mul_le_of_le_one_left (norm_nonneg _) hw).trans hi
  rw [← norm_mul] at hi'
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hb hi').trans_eq (by ring))

end FixedLayers.Transfer
end


