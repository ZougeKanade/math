module

public import FixedLayers.MajorKernel
public import FixedLayers.MajorSW
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact decomposition of each free layer by reduced residue classes -/

noncomputable section
open MeasureTheory Finset
open scoped Classical

namespace FixedLayers.Major

open Transfer

variable {K r j d R Z q : ℕ} [NeZero q] {a : Fin r → ℕ}
  {H U b C ξ : ℝ} {F : Factors} {v : Fin j → ℕ}

def windowTuples (R Z j : ℕ) :=
  (primeTuples Z j).filter fun v => (∏ i, v i) ∈ Ioc R Z

def highTuples (R Z j : ℕ) (H : ℝ) :=
  (windowTuples R Z j).filter fun v => ∀ i, H < Real.log (v i)

theorem mem_windowTuples :
    v ∈ windowTuples R Z j ↔ (∀ i, (v i).Prime) ∧ (∏ i, v i) ∈ Ioc R Z := by
  rw [windowTuples,mem_filter,primeTuples,Fintype.mem_piFinset]
  constructor
  · exact fun h => ⟨fun i => (mem_filter.mp (h.1 i)).2,h.2⟩
  · rintro ⟨hp,hw⟩
    exact ⟨fun i => mem_filter.mpr ⟨mem_Icc.mpr ⟨(hp i).pos,
      (single_le_prod (f := v) (fun k _ => (hp k).pos) (mem_univ i)).trans (mem_Ioc.mp hw).2⟩,
      hp i⟩,hw⟩

theorem log_window (hr : 1 ≤ R) (hv : ∀ i, (v i).Prime) :
    logs v ∈ logRegion (Real.log R) (Real.log Z) ↔ (∏ i, v i) ∈ Ioc R Z := by
  have hp : 0 < (∏ i, v i : ℕ) := prod_pos fun i _ => (hv i).pos
  have hp' : 0 < ((∏ i, v i : ℕ) : ℝ) := by exact_mod_cast hp
  have hr' : 1 ≤ (R : ℝ) := by exact_mod_cast hr
  have hx : ∀ i, 0 < logs v i := fun i => Real.log_pos (by exact_mod_cast (hv i).one_lt)
  change ((_ ∈ Set.Ioc _ _) ∧ ∀ i, 0 < logs v i) ↔ _
  rw [and_iff_left hx,show (∑ i, logs v i) = Real.log (∏ i, v i : ℕ) from sum_markLogs hv,
    mem_Ioc,Set.mem_Ioc]
  by_cases hz : Z = 0
  · subst Z
    rw [Nat.cast_zero,Real.log_zero]
    have h := Real.log_nonneg hr'
    constructor <;> rintro ⟨h₁,h₂⟩
    · linarith
    · omega
  · rw [Real.log_lt_log_iff (by linarith) hp',Real.log_le_log_iff hp'
      (by exact_mod_cast Nat.pos_of_ne_zero hz),Nat.cast_lt,Nat.cast_le]

theorem tuple_ratios (ha : Marks d a) (hv : ∀ i, (v i).Prime) :
    ratios (markLogs a) (logs v) =
      Exclusion.coord (d * ∏ i, v i) ∘ Fin.append a v := by
  have hd : 0 < d := ha.2 ▸ prod_pos (fun i _ => (ha.1 i).pos)
  have hp : 0 < (∏ i, v i : ℕ) := prod_pos fun i _ => (hv i).pos
  have he : scale (markLogs a) (logs v) = Real.log (d * ∏ i, v i : ℕ) := by
    rw [scale,sum_markLogs ha.1,ha.2,show (∑ i, logs v i) = Real.log (∏ i, v i : ℕ)
      from sum_markLogs hv,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  funext i
  unfold ratios
  rw [he]
  refine Fin.addCases ?_ ?_ i
  · intro k
    simp only [Function.comp_apply,Fin.append_left,markLogs,Exclusion.coord]
  · intro k
    simp only [Function.comp_apply,Fin.append_right,logs,Exclusion.coord]

theorem high_of_nonzero (ha : Marks d a) (hr : 1 ≤ R)
    (h : Region (markLogs a) H (Real.log R) (Real.log Z) U b)
    (hf : Shape K b C F) (hj : 1 ≤ j) (hk : r+j ≤ K)
    (hv : v ∈ windowTuples R Z j) (hn : tupleValue F d a v ≠ 0) :
    ∀ i, H < Real.log (v i) := by
  obtain ⟨hp,hw⟩ := mem_windowTuples.mp hv
  have hx : logs v ∈ active (markLogs a) H (Real.log R) (Real.log Z) b := by
    by_contra he
    have hz := h.zero hf hj hk ((log_window hr hp).mpr hw) he
    rw [tuple_ratios ha hp] at hz
    exact hn hz
  exact fun i => (h.support hx i).1

theorem class_fiber (u : Fin j → (ZMod q)ˣ) (hU : Real.log Z ≤ U)
    (hq : (q : ℝ) ≤ Real.exp H) :
    (highTuples R Z j H).filter (fun v => (fun i => unitAt q (v i)) = u) =
      (classTuples H U q (fun i => rep (u i))).filter (fun v => (∏ i, v i) ∈ Ioc R Z) := by
  have hc (p : ℕ) (hp : p.Prime) (hh : H < Real.log p) : p.Coprime q := by
    have he := (Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos : 0 < (p : ℝ))).mp hh
    have hl : q < p := by exact_mod_cast hq.trans_lt he
    exact hp.coprime_iff_not_dvd.mpr fun hd => hl.not_ge (Nat.le_of_dvd (NeZero.pos q) hd)
  ext v
  simp only [highTuples,mem_filter,mem_windowTuples,classTuples,Fintype.mem_piFinset,mem_primes]
  constructor
  · rintro ⟨⟨⟨hp,hw⟩,hh⟩,he⟩
    refine ⟨fun i => ⟨⟨hh i,?_⟩,(unitAt_eq (hc _ (hp i) (hh i)) _).mp (congrFun he i),hp i⟩,hw⟩
    have hi := (single_le_prod (f := v) (fun k _ => (hp k).pos) (mem_univ i)).trans (mem_Ioc.mp hw).2
    exact (Real.log_le_log (by exact_mod_cast (hp i).pos) (by exact_mod_cast hi)).trans hU
  · rintro ⟨hv,hw⟩
    exact ⟨⟨⟨fun i => (hv i).2.2,hw⟩,fun i => (hv i).1.1⟩,
      funext fun i => (unitAt_eq (hc _ (hv i).2.2 (hv i).1.1) _).mpr (hv i).2.1⟩

private theorem real_phase (ξ : ℝ) (p : ℕ) : exponential ξ p = phase (ξ*p) := by
  unfold exponential phase
  push_cast
  congr 1
  ring

theorem atom_kernel (ha : Marks d a) (hr : 1 ≤ R)
    (h : Region (markLogs a) H (Real.log R) (Real.log Z) U b)
    (hf : Shape K b C F) (hj : 1 ≤ j) (hk : r+j ≤ K)
    (hv : ∀ i, (v i).Prime) (hw : (∏ i, v i) ∈ Ioc R Z) (freq : ℝ) :
    ((∏ i, atom (v i) : ℝ) : ℂ) *
      kernel F (markLogs a) H (Real.log R) (Real.log Z) b freq (logs v) =
      (tupleValue F d a v : ℂ) * exponential freq (∏ i, v i) := by
  have hp : 0 < ((∏ i, v i : ℕ) : ℝ) := by
    exact_mod_cast prod_pos (s := univ) (f := v) fun i _ => (hv i).pos
  have hl : 0 < ∏ i, logs v i :=
    prod_pos fun i _ => Real.log_pos (by exact_mod_cast (hv i).one_lt)
  have hw' : (∏ i, atom (v i)) = ((∏ i, v i : ℕ) : ℝ)⁻¹ * ∏ i, logs v i := by
    rw [Nat.cast_prod]
    simp only [atom,logs,prod_mul_distrib,prod_inv_distrib]
  rw [h.kernel_eq hf hj hk ((log_window hr hv).mpr hw),raw,tuple_ratios ha hv,
    show (∑ i, logs v i) = Real.log (∏ i, v i : ℕ) from sum_markLogs hv,
    Real.exp_log hp,hw',tupleValue,real_phase]
  have hp' : (((∏ i, v i : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hl' : ((∏ i, logs v i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast] at hp' ⊢
  field_simp <;> ring

theorem arithmetic_layer (ha : Marks d a) (hr : 1 ≤ R)
    (h : Region (markLogs a) H (Real.log R) (Real.log Z) U b)
    (hf : Shape K b C F) (hj : 1 ≤ j) (hk : r+j ≤ K) (hq : (q : ℝ) ≤ Real.exp H)
    (s : ℤ) (ξ : ℝ) :
    (∑ v ∈ windowTuples R Z j, (tupleValue F d a v : ℂ) * exponential ξ (∏ i, v i)) =
      ∑ u : Fin j → (ZMod q)ˣ, character s (∏ i, u i) *
        ∫ x, kernel F (markLogs a) H (Real.log R) (Real.log Z) b (ξ-s/q) x
          ∂Measure.pi (fun i => discrete H U q (rep (u i))) := by
  let f := fun v : Fin j → ℕ => (tupleValue F d a v : ℂ) * exponential ξ (∏ i, v i)
  have he : (∑ v ∈ windowTuples R Z j, f v) = ∑ v ∈ highTuples R Z j H, f v := by
    symm
    refine sum_subset (filter_subset _ _) fun v hv hn => ?_
    have hz : tupleValue F d a v = 0 := by
      by_contra he
      exact hn (mem_filter.mpr ⟨hv,high_of_nonzero ha hr h hf hj hk hv he⟩)
    simp [f,hz]
  rw [he,← sum_fiberwise _ (fun v : Fin j → ℕ => fun i => unitAt q (v i))]
  refine sum_congr rfl fun u _ => ?_
  rw [class_fiber u h.upper hq,discrete_pi_integral,mul_sum,sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have hp (i) := (mem_primes.mp (Fintype.mem_piFinset.mp hv i)).2.2
  split
  next hw =>
    rw [atom_kernel ha hr h hf hj hk hp hw,character_prod s v u
      (fun i => (mem_primes.mp (Fintype.mem_piFinset.mp hv i)).2.1)]
    unfold f
    rw [real_phase,real_phase, mul_left_comm,← phase_add,← add_mul,show (s : ℝ)/q + (ξ-s/q) = ξ by ring]
  next hw =>
    have hn : logs v ∉ active (markLogs a) H (Real.log R) (Real.log Z) b := fun hx =>
      hw ((log_window hr hp).mp ⟨hx.1,fun i => zero_lt_one.trans_le (h.low.trans (hx.2.1 i))⟩)
    rw [kernel,Set.indicator_of_notMem hn,mul_zero,mul_zero]

end FixedLayers.Major

end

/-! # Finite major-arc comparison with explicit losses -/

noncomputable section
open MeasureTheory Finset
open scoped Classical

namespace FixedLayers.Major

open Transfer

variable {K r j d R Z q : ℕ} [NeZero q] {a : Fin r → ℕ}
  {H U b C D P E M : ℝ} {F : Factors}

def layer (F : Factors) (d R Z : ℕ) (a : Fin r → ℕ) (ξ : ℝ) (j : ℕ) : ℂ :=
  (∑ v ∈ windowTuples R Z j, (tupleValue F d a v : ℂ) * exponential ξ (∏ i, v i)) /
    (j.factorial : ℂ)

def flat (F : Factors) (R Z : ℕ) (a : Fin r → ℕ) (freq : ℝ) (j : ℕ) : ℂ :=
  ∫ x : Vec j, logIntegrand F (markLogs a) (Real.log R) (Real.log Z)
    (fun t => phase (freq * Real.exp t)) x

theorem ordered_layers (K : ℕ) (F : Factors) (d R Z : ℕ) (a : Fin r → ℕ) (ξ : ℝ) :
    orderedSum K F d R Z a ξ = ∑ j ∈ range (K-r), layer F d R Z a ξ (j+1) := by
  symm
  refine sum_nbij' Nat.succ Nat.pred ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [mem_range] at hj
    rw [mem_Icc]
    omega
  · intro j hj
    rw [mem_Icc] at hj
    rw [mem_range, Nat.pred_eq_sub_one]
    omega
  · exact fun _ _ => rfl
  · intro j hj
    rw [mem_Icc] at hj
    exact Nat.succ_pred_eq_of_pos (by omega)

def Regular (K : ℕ) (b D : ℝ) (F : Factors) : Prop :=
  ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ simplex j, ∀ z ∈ simplex j,
    (∀ i, b ≤ x i) → (∀ i, b ≤ z i) →
      |F j x - F j z| ≤ D * ∑ i, |x i - z i|

structure Progressions (H U : ℝ) (q : ℕ) [NeZero q] (E M : ℝ) : Prop where
  small : (q : ℝ) ≤ Real.exp H
  flat : (continuous H U q).real Set.univ ≤ M
  prime : ∀ u : (ZMod q)ˣ, (discrete H U q (rep u)).real Set.univ ≤ M
  close : ∀ u : (ZMod q)ˣ, Close (discrete H U q (rep u)) (continuous H U q) E

theorem layer_error (ha : Marks d a) (hr : 1 ≤ R)
    (h : Region (markLogs a) H (Real.log R) (Real.log Z) U b)
    (hf : Shape K b C F) (hk : r+(j+1) ≤ K)
    (hD : 0 ≤ D) (hlip : Regular K b D F)
    (hE : 0 ≤ E) (hm : Progressions H U q E M)
    (s : ℤ) (ξ : ℝ) (hlam : |ξ-s/q| * Real.exp (Real.log Z) ≤ P) :
    ‖layer F d R Z a ξ (j+1) - mean q s * flat F R Z a (ξ-s/q) (j+1)‖ ≤
      (q.totient : ℝ)^(j+1) *
        ((j+1 : ℝ) * (10*E*cost K C D P (Real.log Z) * M^j)) := by
  let freq := ξ-(s : ℝ)/q
  let f : Vec (j+1) → ℂ := kernel F (markLogs a) H (Real.log R) (Real.log Z) b freq
  let μ := fun u : Fin (j+1) → (ZMod q)ˣ => Measure.pi (fun i => discrete H U q (rep (u i)))
  let ν := Measure.pi (fun _ : Fin (j+1) => continuous H U q)
  let z := ∫ x, f x
  have he : (∫ x, f x ∂ν) = (1/(q.totient : ℂ))^(j+1) * z := by
    apply continuous_pi_integral
    intro x hx
    exact Set.indicator_of_notMem (fun hx' => hx (fun i _ => h.support hx' i)) _
  have he' : flat F R Z a freq (j+1) = z / ((j+1).factorial : ℂ) := by
    unfold flat
    simp_rw [h.integrand hf (Nat.succ_pos j) hk, integral_div]
    rfl
  let χ := fun u : Fin (j+1) → (ZMod q)ˣ => character s (∏ i, u i)
  have hmean : (∑ u, χ u * ∫ x, f x ∂ν) = mean q s * z := by
    simp_rw [he]
    exact weighted_character_sum s z
  have hsum : ‖(∑ u, χ u * ∫ x, f x ∂μ u) - ∑ u, χ u * ∫ x, f x ∂ν‖ ≤
      (q.totient : ℝ)^(j+1) *
        ((j+1 : ℝ) * (10*E*cost K C D P (Real.log Z) * M^j)) := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have hc : ((q.totient : ℝ)^(j+1)) = ((univ : Finset (Fin (j+1) → (ZMod q)ˣ)).card : ℝ) := by
      simp [Fintype.card_fun,ZMod.card_units_eq_totient]
    rw [hc,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun u _ => ?_
    rw [← mul_sub,norm_mul,show ‖χ u‖ = 1 from norm_phase _,one_mul]
    exact kernel_product_error _ _ (fun i => hm.prime (u i)) (fun _ => hm.flat)
      (fun i => hm.close (u i)) hE h.pos h.low h.high h.cutoff.le hf hk hD
      (hlip _ (by omega) hk) hlam _
  rw [hmean] at hsum
  rw [layer, arithmetic_layer ha hr h hf (Nat.succ_pos j) hk hm.small s,
    he', ← mul_div_assoc, ← sub_div,norm_div,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _)
    (by exact_mod_cast Nat.factorial_pos (j+1))).trans hsum

theorem finite_error (ha : Marks d a) (hr : 1 ≤ R)
    (h : Region (markLogs a) H (Real.log R) (Real.log Z) U b)
    (hf : Shape K b C F) (hD : 0 ≤ D) (hlip : Regular K b D F)
    (hE : 0 ≤ E) (hM : 1 ≤ M) (hm : Progressions H U q E M)
    (s : ℤ) (ξ : ℝ) (hlam : |ξ-s/q| * Real.exp (Real.log Z) ≤ P) :
    ‖orderedSum K F d R Z a ξ - mean q s *
      logMain K F (markLogs a) (Real.log R) (Real.log Z)
        (fun t => phase ((ξ-s/q) * Real.exp t))‖ ≤
      (K : ℝ) * ((q : ℝ)^K * (K * (10*E*cost K C D P (Real.log Z) * M^K))) := by
  have hp : 0 ≤ P := (by positivity : 0 ≤ |ξ-s/q| * Real.exp (Real.log Z)).trans hlam
  have hc := cost_nonneg K C hD hp h.high
  have hm0 := zero_lt_one.trans_le hM
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  rw [ordered_layers, logMain,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show ((range (K-r)).card : ℝ) ≤ K by rw [card_range]; exact_mod_cast Nat.sub_le K r)
    (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  apply (layer_error ha hr h hf (j := j) (by omega) hD hlip hE hm s ξ hlam).trans
  have hq' : (q.totient : ℝ)^(j+1) ≤ (q : ℝ)^K :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.totient_le q) _).trans
      (pow_le_pow_right₀ hq (by omega))
  have hj'' : (j+1 : ℝ) ≤ K := by exact_mod_cast (show j+1 ≤ K by omega)
  have hm' := pow_le_pow_right₀ hM (show j ≤ K by omega)
  exact mul_le_mul hq'
    (mul_le_mul hj'' (mul_le_mul_of_nonneg_left hm' (by positivity))
      (by positivity) (by positivity))
    (by positivity) (by positivity)

end FixedLayers.Major

end

/-! # Uniform major-arc comparison from the exact prime progression input -/

noncomputable section
open MeasureTheory Finset Filter
open scoped Classical

namespace FixedLayers.Major
open Transfer

variable {K : ℕ} {θ γ b C T L A D c : ℝ} {F : ℝ → Factors}

private def error (A X : ℝ) := 2 * ((1/X^A)*(2+2*X))

private theorem progressions (sw : LogSW) (hb : 0 < b) (hA : 0 < A) (hL : 0 < L) :
    ∀ᶠ Y : ℝ in atTop, ∀ q : ℕ, ∀ [hq : NeZero q], (q : ℝ) ≤ Real.log Y^L →
      Progressions (bottom b * Real.log Y) (2*Real.log Y) q (error A (Real.log Y)) (10*Real.log Y) := by
  have hc := bottom_pos hb
  filter_upwards [scaled_error sw hA hL hc, log_power_le hc L,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)]
    with Y he hl hx hy
  intro q hq hq'
  have hx' := zero_lt_one.trans_le hx
  have hH : 0 ≤ bottom b * Real.log Y := by positivity
  have hU : bottom b * Real.log Y ≤ 2 * Real.log Y :=
    mul_le_mul_of_nonneg_right (by unfold bottom; linarith [min_le_right b 1]) hx'.le
  have hq0 := NeZero.pos q
  have hc' (u : (ZMod q)ˣ) :
      Close (discrete (bottom b * Real.log Y) (2*Real.log Y) q (rep u))
        (continuous (bottom b * Real.log Y) (2*Real.log Y) q) (error A (Real.log Y)) := by
    apply measures_close (by positivity) hH hU
    intro t ht
    have ht0 := (Real.exp_pos _).trans_le ht
    exact he t ht0 ((Real.le_log_iff_exp_le ht0).mpr ht) q (rep u) hq0 hq'
      (ZMod.val_lt _) (ZMod.val_coe_unit_coprime u)
  have hm := continuous_mass hH hU hq0
  refine ⟨?_,hm.trans (by linarith),?_,hc'⟩
  · rw [mul_comm,← Real.rpow_def_of_pos hy]
    exact hq'.trans hl
  · intro u
    have hh := (abs_le.mp (hc' u Set.univ Set.ordConnected_univ)).2
    have hs : 1/Real.log Y^A ≤ 1 := by
      rw [one_div]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hx hA.le)
    unfold error at hh
    linarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2+2*Real.log Y)]

private def overhead (K : ℕ) (C D P X : ℝ) :=
  (1+|C|) + (D * 2 * K + (1+|C|)*(2+2*Real.pi*P)) * (2*X)

private def budget (K : ℕ) (C c D L X : ℝ) :=
  (K : ℝ) * ((X^L)^K * (K * (10*(2*(2+2*X))*overhead K C (c*X^D) (2*X^L) X * (10*X)^K)))

private theorem budget_growth (K : ℕ) (C : ℝ) (hc : 0 < c) (hD : 0 < D) (hL : 0 < L) :
    Growth (budget K C c D L) := by
  have x := Growth.variable_bound
  have k := Growth.const (show 0 ≤ (K : ℝ) by positivity)
  have t := Growth.const (by norm_num : (0 : ℝ) ≤ 2)
  have n := Growth.const (by norm_num : (0 : ℝ) ≤ 10)
  have u := Growth.const (by positivity : 0 ≤ 1+|C|)
  have l := Growth.rpow hL.le
  have d := (Growth.const hc.le).mul (Growth.rpow hD.le)
  have p := Growth.const (by positivity : 0 ≤ 2*Real.pi)
  have o := u.add ((((d.mul t).mul k).add (u.mul (t.add (p.mul (t.mul l))))).mul (t.mul x))
  exact k.mul ((l.pow K).mul (k.mul (((n.mul (t.mul (t.add (t.mul x)))).mul o).mul
    ((n.mul x).pow K))))

private theorem cost_bound {X B Z : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hb : B ≤ 2*X) (hz : Real.exp B ≤ Z) :
    cost K C D L B ≤ overhead K C D L X * Z := by
  unfold cost rate overhead
  have hp : 0 ≤ D * 2 * K + (1+|C|)*(2+2*Real.pi*L) := by positivity
  have hx : 0 ≤ 2*X := hB.trans hb
  calc
    _ = ((1+|C|) + (D * 2 * K + (1+|C|)*(2+2*Real.pi*L)) * B) * Real.exp B := by ring
    _ ≤ _ := mul_le_mul
      (add_le_add_right (mul_le_mul_of_nonneg_left hb hp) _) hz (Real.exp_pos _).le (by positivity)

private theorem compare_budget {X B Z : ℝ} {q : ℕ} (hx : 1 ≤ X) (hc : 0 < c)
    (hq : (q : ℝ) ≤ X^L) (hB : 0 ≤ B) (hb : B ≤ 2*X) (hz : Real.exp B ≤ Z)
    (hs : budget K C c D L X / X^A ≤ 1 / X^T) :
    (K : ℝ) * ((q : ℝ)^K * (K * (10*error A X*cost K C (c*X^D) (2*X^L) B * (10*X)^K))) ≤
      Z/X^T := by
  have hx0 := zero_lt_one.trans_le hx
  have hz0 := (Real.exp_pos _).trans_le hz
  have hc' := cost_bound (K := K) (C := C) (by positivity : 0 ≤ c*X^D)
    (by positivity : 0 ≤ 2*X^L) hB hb hz
  have hn := cost_nonneg K C (by positivity : 0 ≤ c*X^D) (by positivity : 0 ≤ 2*X^L) hB
  have he : 0 ≤ error A X := by unfold error; positivity
  calc
    _ ≤ (K : ℝ) * ((X^L)^K * (K * (10*error A X*
        (overhead K C (c*X^D) (2*X^L) X * Z) * (10*X)^K))) := by
      gcongr
    _ = Z * (budget K C c D L X / X^A) := by unfold budget error; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs hz0.le).trans_eq (by ring)

/-- The arbitrary saving is chosen before the scale, divisor, marked
primes, rational approximation and frequency. The only prime input to
this implication is LogSW. No marginal bound is used in the comparison. -/
theorem majorComparison (sw : LogSW) (hθ : 0 < θ) (hθγ : θ < γ) (hγ : γ < 1)
    (hf : AnalyticProfile K b C γ F) : MajorComparison K θ F := by
  obtain ⟨c,D,hc,hD,hreg⟩ := hf.regular
  intro T L hT hL
  obtain ⟨A,hA,hs⟩ := (budget_growth K C hc hD hL).save hT
  refine ⟨1,one_pos,?_⟩
  filter_upwards [progressions sw hf.cutoff_pos hA hL,
    Real.tendsto_log_atTop.eventually hs, hf.shape,hreg,
    eventually_arcScale hθ hθγ hγ T, eventually_divisor_le hθ hθγ,
    (Real.tendsto_log_atTop.const_mul_atTop (bottom_pos hf.cutoff_pos)).eventually_ge_atTop 1]
    with Y hm hsave hshape hreg' hscale hdY hl
  intro d hd _ r _ a ha ξ s q hq _ hq' hξ
  letI : NeZero q := ⟨hq.ne'⟩
  have hy := hscale d hd
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hy.dpos
  have hy1 : 1 ≤ Y := by linarith [hy.y]
  have hx := hy.log_one
  have hx0 := zero_lt_one.trans_le hx
  have hr := arc_region ha hy hf.cutoff_pos hl
  have hp := hm q hq'
  have hZ : Real.exp (Real.log (upperCut Y d)) ≤ 2*Y/d := by
    by_cases hz : upperCut Y d = 0
    · have he := (hdY d hd).trans (Real.rpow_le_rpow_of_exponent_le hy1 hγ.le)
      rw [Real.rpow_one] at he
      rw [hz,Nat.cast_zero,Real.log_zero,Real.exp_zero,le_div_iff₀ hd0]
      linarith
    · rw [Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hz)]
      exact hy.upper_le
  have hlam : |ξ-s/q| * Real.exp (Real.log (upperCut Y d)) ≤ 2*Real.log Y^L := by
    have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    have hy0 := zero_lt_one.trans_le hy1
    have hz : 0 < 2*Y/d := by positivity
    have hh := (le_div_iff₀ (mul_pos (zero_lt_one.trans_le hq1) hz)).mp hξ
    exact (mul_le_mul_of_nonneg_left (hZ.trans (le_mul_of_one_le_left hz.le hq1))
      (abs_nonneg _)).trans hh
  refine ⟨mean q s,fun t => phase ((ξ-s/q)*Real.exp t),mean_bound q s,
    by unfold phase; fun_prop,fun _ => (norm_phase _).le,?_⟩
  rw [one_mul]
  exact (finite_error ha hy.lower_one hr hshape (by positivity : 0 ≤ c*Real.log Y^D) hreg'
    (by unfold error; positivity) (by linarith : 1 ≤ 10*Real.log Y) hp s ξ hlam).trans
      (compare_budget hx hc hq' hr.high hr.upper hZ hsave)

end FixedLayers.Major

end
