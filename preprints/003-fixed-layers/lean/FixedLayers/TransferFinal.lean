module

public import FixedLayers.Transfer
public import FixedLayers.TransferReduction
public import FixedLayers.TransferMajor

/-! # Conditional endpoint for the arithmetic construction

The two outstanding analytic estimates are explicit hypotheses. All steps
from those estimates to the true reflected source use the actual prime set.
-/

@[expose] public section
noncomputable section
open Filter
namespace FixedLayers

theorem arithmetic_of_arcs {K : ℕ} {θ γ b C : ℝ} {F : ℝ → Factors}
    (hK : 1 ≤ K) (hθ : 0 < θ) (hθγ : θ < γ) (hγ : γ < 1)
    (hf : AnalyticProfile K b C γ F)
    (hmajor : Transfer.MajorEstimate K θ F) (hminor : Transfer.MinorEstimate K θ F) :
    Arithmetic K θ := by
  have ho := Transfer.orderedEstimate_of_arcs hθ (hθγ.trans hγ) hmajor hminor
  apply arithmetic_of_marked ⟨hθ,hθγ.trans hγ⟩ hf.bound_pos
  intro T ht
  obtain ⟨c,hc,h⟩ := Transfer.marked_of_ordered hθ hθγ hγ hf ho T ht
  refine ⟨c,hc,?_⟩
  filter_upwards [h,hf.shape] with Y hy hs
  exact ⟨FixedLayers.change K (F Y), hs.changeAt hK hf.bound_pos.le _, hy⟩

/-- It suffices to compare the discrete major arcs to the explicit logarithmic
integral. The pointwise marginal hypothesis is applied inside the proof. -/
theorem arithmetic_of_comparison {K : ℕ} {θ γ b C : ℝ} {F : ℝ → Factors}
    (hK : 1 ≤ K) (hθ : 0 < θ) (hθγ : θ < γ) (hγ : γ < 1)
    (hf : AnalyticProfile K b C γ F)
    (hmajor : Transfer.MajorComparison K θ F) (hminor : Transfer.MinorEstimate K θ F) :
    Arithmetic K θ :=
  arithmetic_of_arcs hK hθ hθγ hγ hf
    (Transfer.majorEstimate_of_comparison hθ hθγ hγ hf hmajor) hminor

end FixedLayers

