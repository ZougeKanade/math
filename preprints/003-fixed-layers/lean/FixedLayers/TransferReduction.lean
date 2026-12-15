module

public import FixedLayers.TransferScale
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import FixedLayers.TransferOrdered

/-! # Joining major and minor estimates for the marked sum -/

@[expose] public section

/-! # Joining the two arc estimates with one denominator cutoff -/

noncomputable section
open Finset Filter
namespace FixedLayers.Transfer

/-- One reduced approximation satisfies both estimates. The real cutoff is
rounded down and the stronger denominator n+1 absorbs this rounding. -/
theorem rational_cover {V W : ℝ} (hw : 0 < W) (hv : W ≤ V) (ξ : ℝ) :
    ∃ (s : ℤ) (q : ℕ), 0 < q ∧ Nat.Coprime s.natAbs q ∧ (q : ℝ) ≤ V / W ∧
      |ξ - (s : ℝ)/q| ≤ 2*W/(q*V) ∧ |ξ - (s : ℝ)/q| ≤ 1/(q : ℝ)^2 := by
  have hv' : 0 < V := hw.trans_le hv
  let n := ⌊V / W⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr ((one_le_div hw).mpr hv)
  obtain ⟨a,ha,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le ξ hn
  have hp : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hq' : (a.den : ℝ) ≤ n := by exact_mod_cast hq
  have hn' : V / W < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Rat.cast_def] at ha
  refine ⟨a.num,a.den,a.pos,a.reduced,hq'.trans (Nat.floor_le (by positivity)),ha.trans ?_,ha.trans ?_⟩
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hw).mp hn').le hp.le
    linarith [mul_pos hp hv']
  · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le

def OrderedEstimate (K : ℕ) (θ : ℝ) (F : ℝ → Factors) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ d ∈ Icc 1 (level ⌈2*Y⌉₊ θ), Squarefree d →
    ∀ r < K, ∀ a : Fin r → ℕ, Marks d a → ∀ ξ : ℝ,
      ‖orderedSum K (F Y) d (lowerCut Y T d) (upperCut Y d) a ξ‖ ≤
        c * (2*Y/d) / Real.log Y ^ T

theorem orderedEstimate_of_arcs {K : ℕ} {θ : ℝ} {F : ℝ → Factors}
    (hθ : 0 < θ) (hθ' : θ < 1) (hma : MajorEstimate K θ F) (hmi : MinorEstimate K θ F) :
    OrderedEstimate K θ F := by
  intro T ht
  obtain ⟨L,c,hL,hc,h₁⟩ := hmi T ht
  obtain ⟨e,he,h₂⟩ := hma T L ht hL
  refine ⟨max c e,lt_of_lt_of_le hc (le_max_left _ _),?_⟩
  filter_upwards [h₁,h₂,eventually_log_le_quotient hθ hθ' L,eventually_ge_atTop (2 : ℝ)]
    with Y hmi' hma' hv hy
  intro d hd hs r hr a ha ξ
  have hx : 0 < Real.log Y := Real.log_pos (by linarith)
  have hy' : 0 < Y := by linarith
  obtain ⟨s,q,hq,hcop,hupper,hmajor,hminor⟩ :=
    rational_cover (by positivity) (hv d hd) ξ
  rcases le_or_gt (q : ℝ) (Real.log Y ^ L) with hl | hl
  · apply (hma' d hd hs r hr a ha ξ s q hq hcop hl hmajor).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  · apply (hmi' d hd hs r hr a ha ξ s q hq hcop hl hupper hminor).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

end FixedLayers.Transfer
end

/-! # From unrestricted ordered prime sums to the actual marked sum -/

noncomputable section
open Finset Filter
namespace FixedLayers.Transfer

theorem eventually_collision_cut {b T : ℝ} (hb : 0 < b) (ht : 0 < T) :
    ∀ᶠ Y : ℝ in atTop,
      0 < ⌈Real.log Y ^ T⌉₊ ∧ Real.log ⌈Real.log Y ^ T⌉₊ < b * (Real.log Y / 2) := by
  have ho := (isLittleO_log_rpow_rpow_atTop T
    (by positivity : 0 < b / 2)).bound (show 0 < (1 : ℝ)/4 by norm_num)
  filter_upwards [ho, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℝ)]
    with Y h hx hy
  have hy' : 0 < Y := by linarith
  have hx' : 0 < Real.log Y := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  have hc := Nat.ceil_pos.mpr (by positivity : 0 < Real.log Y ^ T)
  refine ⟨hc,?_⟩
  have hh : (⌈Real.log Y ^ T⌉₊ : ℝ) < Y ^ (b/2) := by
    linarith [Real.one_le_rpow hx ht.le, Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log Y ^ T)]
  have hl := Real.log_lt_log (by positivity) hh
  rw [Real.log_rpow hy'] at hl
  linarith

theorem ArcScale.lower_le {Y T γ : ℝ} {d : ℕ} (h : ArcScale Y T γ d) :
    (lowerCut Y T d : ℝ) ≤ (2*Y/d) / Real.log Y ^ T := by
  have hy : 0 < Y := by linarith [h.y]
  have hx : 0 < Real.log Y := by linarith [h.log_one]
  apply (Nat.floor_le (by positivity : 0 ≤ Y / Real.log Y ^ (T+3) / d)).trans
  calc
    _ ≤ (2*Y / Real.log Y ^ T) / d :=
      div_le_div_of_nonneg_right
        (div_le_div₀ (by positivity) (by linarith) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le h.log_one (by linarith))) (by positivity)
    _ = _ := by ring

theorem ArcScale.error_le {Y T γ : ℝ} {d : ℕ} (h : ArcScale Y T γ d) (K : ℕ) :
    (lowerCut Y T d : ℝ) + K * (upperCut Y d : ℝ) / (⌈Real.log Y ^ T⌉₊ : ℝ) ≤
      (1 + K : ℝ) * ((2*Y/d) / Real.log Y ^ T) := by
  have hy : 0 < Y := by linarith [h.y]
  have hx : 0 < Real.log Y := by linarith [h.log_one]
  rw [add_mul,one_mul,mul_div_assoc]
  apply add_le_add h.lower_le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
  exact div_le_div₀ (by positivity) h.upper_le (by positivity) (Nat.le_ceil _)

theorem marked_of_ordered {K : ℕ} {b C γ θ : ℝ} {F : ℝ → Factors}
    (hθ : 0 < θ) (hθγ : θ < γ) (hγ : γ < 1)
    (hf : AnalyticProfile K b C γ F) (ho : OrderedEstimate K θ F) :
    ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ d ∈ Icc 1 (level ⌈2*Y⌉₊ θ), ∀ ξ : ℝ,
        ‖actualSum K (F Y) d (upperCut Y d) ξ‖ ≤ c * (2*Y/d) / Real.log Y ^ T := by
  intro T ht
  obtain ⟨c,hc,hord⟩ := ho T ht
  let A : ℝ := (1 + K : ℝ) * (1 + |C|)
  have ha : 1 + |C| ≤ A := le_mul_of_one_le_left (by positivity) (by simp)
  have ha' : 0 < A := by unfold A; positivity
  refine ⟨A+c,by positivity,?_⟩
  filter_upwards [hf.shape,hord,eventually_arcScale hθ hθγ hγ T,
    eventually_collision_cut hf.cutoff_pos ht, eventually_log_le_quotient hθ (hθγ.trans hγ) T]
    with Y hshape hs hscale hh hv
  intro d hd ξ
  have h := hscale d hd
  have hy : 0 < Y := by linarith [h.y]
  have hx : 0 < Real.log Y := by linarith [h.log_one]
  have hw := (one_le_div (by positivity : 0 < Real.log Y ^ T)).mpr (hv d hd)
  rw [mul_div_assoc]
  by_cases hsq : Squarefree d
  · obtain ⟨a,hmarks⟩ := marks_exist h.dpos
    by_cases hr : d.primeFactorsList.length < K
    · have hlog (u : ℕ) (hu : u ∈ Ioc (lowerCut Y T d) (upperCut Y d)) :
          Real.log ⌈Real.log Y ^ T⌉₊ < b * Real.log (d*u : ℕ) := by
        rw [Nat.cast_mul]
        exact hh.2.trans_le (mul_le_mul_of_nonneg_left
          (h.lower_log u (by exact_mod_cast (mem_Ioc.mp hu).1)) hf.cutoff_pos.le)
      have herr := actual_to_ordered hshape hmarks hsq hr h.lower_one hh.1 hlog ξ
      have hb := hs d hd hsq _ hr a hmarks ξ
      apply (norm_le_norm_sub_add _ _).trans ((add_le_add herr hb).trans ?_)
      have he := mul_le_mul_of_nonneg_right (h.error_le K) (by positivity : 0 ≤ 1 + |C|)
      apply (add_le_add he le_rfl).trans_eq
      unfold A
      ring
    · apply (actualSum_long_marks hshape hmarks (le_of_not_gt hr) _ _).trans
      exact (ha.trans (le_add_of_nonneg_right hc.le)).trans
        (le_mul_of_one_le_right (by positivity) hw)
  · rw [actualSum_nonsquarefree _ hsq, norm_zero]
    positivity

end FixedLayers.Transfer
end


