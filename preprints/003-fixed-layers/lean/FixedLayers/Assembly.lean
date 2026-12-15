module

public import FixedLayers.Necessity
public import FixedLayers.Profile
public import FixedLayers.TransferFinal

/-! # The two analytic estimates used in the arithmetic construction -/

@[expose] public section
noncomputable section
namespace FixedLayers

/-- The major arcs require a comparison with a specified integral.
The minor arcs require cancellation in the same ordered sum. -/
def ArcEstimates (K : ℕ) : Prop :=
  ∀ {θ γ b C : ℝ} {F : ℝ → Factors}, 0 < θ → θ < γ → γ < 1 →
    AnalyticProfile K b C γ F →
      Transfer.MajorComparison K θ F ∧ Transfer.MinorEstimate K θ F

theorem continuum_arithmetic_of_arcs {K : ℕ} (hK : 0 < K) (h : ArcEstimates K) :
    Below (Continuum K) (Arithmetic K) := by
  intro α θ ha hp hlt
  obtain ⟨γ,h₁,h₂⟩ := exists_between hlt
  obtain ⟨b,C,F,hf⟩ := continuum_profile hK ha (hp.trans h₁) h₂
  have hu := h₂.trans ha.1.2
  obtain ⟨hm,hn⟩ := h hp h₁ hu hf
  exact arithmetic_of_comparison hK hp h₁ hu hf hm hn

theorem main_of_arcs {K : ℕ} (hK : 0 < K) (h : ArcEstimates K) : MainResult K :=
  of_arithmetic_transfers hK (arithmetic_grid hK) (continuum_arithmetic_of_arcs hK h)

end FixedLayers
