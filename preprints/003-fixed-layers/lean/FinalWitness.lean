import BalancedFromRepository

namespace FixedLayers

/-- Unconditional witness for Section 7.1 (20) obtained from the locked external
repository theorem through FixedLayers.balanced_from_repository. -/
theorem full_lower_from_repository : Calibration.FullLower :=
  Balanced.full_lower balanced_from_repository
end FixedLayers

#check FixedLayers.full_lower_from_repository
#print axioms FixedLayers.full_lower_from_repository
