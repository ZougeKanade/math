module

public import FixedLayers.AnalyticAssembly
import FixedLayers.MajorProof
import FixedLayers.MinorProof

/-! # Arithmetic feasibility, continuum cancellation and finite grids -/

public section
namespace FixedLayers

theorem arc_estimates {K : ℕ} (hK : 0 < K) : ArcEstimates K :=
  arcs_of_prime_estimates hK Major.logSW
    Transfer.Minor.vaughan_proved Transfer.Minor.spacing_proved

theorem continuum_arithmetic {K : ℕ} (hK : 0 < K) :
    Below (Continuum K) (Arithmetic K) :=
  continuum_arithmetic_of_arcs hK (arc_estimates hK)

theorem fixed_layers (K : ℕ) (hK : 0 < K) : MainResult K :=
  main_of_arcs hK (arc_estimates hK)

end FixedLayers
