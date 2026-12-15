module

public import FixedLayers.Assembly
public import FixedLayers.MajorComparison
public import FixedLayers.Minor

/-! # Reduction to the three prime and spacing estimates -/

public section
namespace FixedLayers

theorem arcs_of_prime_estimates {K : ℕ} (hK : 0 < K)
    (sw : Major.LogSW) (v : Transfer.Minor.VaughanInput) (s : Transfer.Minor.SpacingInput) :
    ArcEstimates K := by
  intro θ γ b C F hp hlt hu hf
  exact ⟨Major.majorComparison sw hp hlt hu hf,Transfer.minor_estimate v s hK hp hlt hu hf⟩

theorem main_of_prime_estimates {K : ℕ} (hK : 0 < K)
    (sw : Major.LogSW) (v : Transfer.Minor.VaughanInput) (s : Transfer.Minor.SpacingInput) :
    MainResult K :=
  main_of_arcs hK (arcs_of_prime_estimates hK sw v s)

end FixedLayers
