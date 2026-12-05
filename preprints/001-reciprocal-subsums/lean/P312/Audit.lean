module

public import P312.Manuscript

/-! Print the claims, the conventions on which they depend, and their axioms. -/
open P312

#print P312.mass
#print P312.Good
#print P312.Bad
#print P312.Restricted
#print P312.LinearBound
#print P312.Frozen
#print P312.IndexedGeneral
#print P312.PositiveLength
#print P312.deficit
#print P312.Exponential
#print P312.PrimeEstimate
#print P312.Escaping

#check P312.theoremA
#print axioms P312.theoremA
#check P312.theoremB
#print axioms P312.theoremB
#check P312.theoremB_failure
#print axioms P312.theoremB_failure
#check P312.general_indexed
#print axioms P312.general_indexed
#check P312.reduction
#print axioms P312.reduction
#check P312.frozen_failure
#print axioms P312.frozen_failure
#check P312.general_positive
#print axioms P312.general_positive
#check P312.reduction_positive
#print axioms P312.reduction_positive
#check P312.reduction_with_length
#print axioms P312.reduction_with_length
#check P312.deficit_spec
#print axioms P312.deficit_spec
#check P312.prime_estimate_iff
#print axioms P312.prime_estimate_iff
#check P312.common_interval
#print axioms P312.common_interval
#check P312.composite_bound
#print axioms P312.composite_bound
#check P312.fourierCriterion
#print axioms P312.fourierCriterion
#check P312.frequency_cover
#print axioms P312.frequency_cover
