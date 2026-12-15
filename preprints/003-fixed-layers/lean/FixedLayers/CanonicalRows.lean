module

public import FixedLayers.Assembly

/-! # Keeping the actual change in every interval and progression

The existence assertion in arithmetic feasibility forgets which change
works. A quantitative obstruction also needs to test a prescribed change.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace FixedLayers
open Transfer

variable {K : ℕ} {b C γ : ℝ} {F : ℝ → Factors}

/-- The same change is used on the good targets at a given scale. All
accuracy exponents are chosen after the profile. The exceptional set
and the starting scale may vary with those exponents. -/
theorem canonical_rows (hK : 0 < K) (ha : ArcEstimates K)
    {θ : ℝ} (hθ : 0 < θ) (hlt : θ < γ) (hu : γ < 1) (hf : AnalyticProfile K b C γ F)
    {A B J : ℝ} (hA : 0 < A) (hB : 0 < B) (hJ : 0 < J) :
    Typically J (fun Y N =>
      Admissible K N (C+1) (shifted N (FixedLayers.change K (F Y))) ∧
      ∀ D ≤ level ⌈2*Y⌉₊ θ, ∀ Q ≤ period ⌈2*Y⌉₊ B,
        RowsAt N D Q (shifted N (FixedLayers.change K (F Y)))
          ((2 * (1 + 7 * (C+1))) * Y / Real.log Y ^ A)) := by
  have hC := hf.bound_pos
  obtain ⟨hm,hn⟩ := ha hθ hlt hu hf
  have ht := hlt.trans hu
  have ho := orderedEstimate_of_arcs hθ ht
    (majorEstimate_of_comparison hθ hlt hu hf hm) hn
  obtain ⟨c,hc,he⟩ := marked_of_ordered hθ hlt hu hf ho (saving A B J)
    (by unfold saving; positivity)
  refine ⟨84 * ((2 : ℝ)^B + 1)^2 * (2*c), by positivity, ?_⟩
  filter_upwards [he,hf.shape,eventually_scales ⟨hθ,ht⟩ hA hB] with Y hy hshape hscale
  let L := ⌈2*Y⌉₊
  let G := FixedLayers.change K (F Y)
  have hy₀ := hscale.ypos
  have hx := hscale.xpos
  have hchange : ChangeAt K L C G := hshape.changeAt hK hC.le _
  have hbound (m : ℕ) (hm : m < L) : |G m| ≤ C+1 := by
    obtain ⟨hl,hu,_⟩ := hchange.2 m hm
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hs : Spectrum L (level L θ) G (2*c * Y / Real.log Y ^ saving A B J) := by
    apply spectrum_of_marked (by unfold L; positivity) hchange.1
    intro d hd ξ
    apply (hy d hd ξ).trans
    exact le_of_eq (by simp only [div_eq_mul_inv]; ring)
  obtain ⟨S,hsize,hrows⟩ := finite_transfer
    (Q := period L B) (T := Y / Real.log Y ^ A)
    hscale.hpos (by positivity) hchange.1 hbound (by positivity) (by positivity) hs
  refine ⟨S,hsize.trans (bad_le hscale (by positivity : 0 < 2*c) J),?_⟩
  intro N hN hNS
  have hnL : N < L := mem_range.mp (mem_filter.mp hN).1
  refine ⟨changed_admissible hnL hchange,?_⟩
  intro D hd Q hq
  exact rows_mono (hrows N hnL hNS D hd Q hq) (threshold_le hscale (by positivity))

theorem canonical_first_row (hK : 0 < K) (ha : ArcEstimates K)
    (hγ : 0 < γ) (hu : γ < 1) (hf : AnalyticProfile K b C γ F)
    {A J : ℝ} (hA : 0 < A) (hJ : 0 < J) :
    Typically J (fun Y N => ∀ l u,
      |row N 1 l u 1 0 (shifted N (FixedLayers.change K (F Y)))| ≤
        (2 * (1 + 7 * (C+1))) * Y / Real.log Y ^ A) := by
  obtain ⟨θ,hθ,hlt⟩ := exists_between hγ
  have ht := hlt.trans hu
  obtain ⟨c,hc,he⟩ := canonical_rows hK ha hθ hlt hu hf hA (by norm_num : (0:ℝ)<1) hJ
  refine ⟨c,hc,?_⟩
  filter_upwards [he,eventually_scales ⟨hθ,ht⟩ hA (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1 : ℝ)] with Y hy hscale hy1
  obtain ⟨S,hsize,hrows⟩ := hy
  refine ⟨S,hsize,?_⟩
  let L := ⌈2*Y⌉₊
  have hy₀ := hscale.ypos
  have hl : 2*Y ≤ (L : ℝ) := Nat.le_ceil _
  have hl1 : 1 ≤ (L : ℝ) := by linarith
  have hd : 1 ≤ level L θ := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hl1 hθ.le)
  have hq : 1 ≤ period L 1 := by
    apply (Nat.one_le_floor_iff _).mpr
    rw [Real.rpow_one]
    exact hscale.xone.trans (Real.log_le_log hy₀ (by linarith))
  intro N hN hNS l u
  obtain ⟨e,he,htot⟩ := (hrows N hN hNS).2 _ hd _ hq
  have hmem : 1 ∈ Icc (1:ℕ) 1 := by simp
  exact ((he 1 hmem).2 l u 1 0 le_rfl le_rfl one_pos).trans
    ((single_le_sum (fun d hd => (he d hd).1) hmem).trans htot)

theorem Typically.weaken {J : ℝ} {P Q : ℝ → ℕ → Prop} (h : Typically J P)
    (he : ∀ᶠ Y : ℝ in atTop, ∀ N ∈ targets Y, P Y N → Q Y N) :
    Typically J Q := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h,he] with Y hy h
  obtain ⟨S,hS,hg⟩ := hy
  exact ⟨S,hS,fun N hn hs => h N hn (hg N hn hs)⟩

theorem Typically.inter {J : ℝ} {P Q : ℝ → ℕ → Prop}
    (h : Typically J P) (g : Typically J Q) :
    Typically J (fun Y N => P Y N ∧ Q Y N) := by
  classical
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,g⟩ := g
  refine ⟨c+d,by positivity,?_⟩
  filter_upwards [h,g] with Y hy gy
  obtain ⟨S,hS,hp⟩ := hy
  obtain ⟨T,hT,hq⟩ := gy
  refine ⟨S ∪ T,?_,?_⟩
  · have hu : ((S ∪ T).card : ℝ) ≤ S.card + (T.card : ℝ) := by
      exact_mod_cast card_union_le S T
    rw [add_mul,add_div]
    exact hu.trans (add_le_add hS hT)
  · intro N hn h
    simp only [mem_union,not_or] at h
    exact ⟨hp N hn h.1,hq N hn h.2⟩

theorem typically_finite {ι : Type*} (s : Finset ι) {J : ℝ} (P : ι → ℝ → ℕ → Prop)
    (h : ∀ i ∈ s, Typically J (P i)) :
    Typically J (fun Y N => ∀ i ∈ s, P i Y N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,one_pos,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with Y hy hx
    exact ⟨∅,by simp only [card_empty,Nat.cast_zero]; positivity,by simp⟩
  | @insert i s hi ih =>
    have he := (h i (mem_insert_self _ _)).inter
      (ih (fun j hj => h j (mem_insert_of_mem hj)))
    exact he.weaken (Eventually.of_forall fun Y N _ h => by simpa using h)

end FixedLayers
