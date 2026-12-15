module

public import FixedLayers.Minor
import FixedLayers.MinorUpVaughan

/-! # Discharging both analytic inputs to the minor-arc estimate

The Vaughan and spacing theorems come from the attributed upstream modules.
Their normalizations agree definitionally with the application. -/

public section
open Filter
namespace FixedLayers.Transfer

theorem Minor.vaughan_proved : Minor.VaughanInput := by
  filter_upwards [OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound] with N hN
  intro ξ a q h hq
  exact hN ξ a q h.pos h.cop h.approx hq

theorem Minor.spacing_proved : Minor.SpacingInput := by
  apply Minor.spacing_of_injective
  intro ξ a q hq hc hp M t f L N hf hi n
  exact OAI.Problem337.VaughanBilinear.sum_geometricBound_difference_le
    ξ a q hq hc hp M t f L N hf hi n

/-- Every analytic profile satisfies the uniform minor-arc estimate. -/
theorem minor_estimate_proved {K : ℕ} {θ γ b C : ℝ} {F : ℝ → Factors}
    (hK : 1 ≤ K) (hθ : 0 < θ) (ht : θ < γ) (hg : γ < 1)
    (p : AnalyticProfile K b C γ F) : MinorEstimate K θ F :=
  minor_estimate Minor.vaughan_proved Minor.spacing_proved hK hθ ht hg p

end FixedLayers.Transfer
