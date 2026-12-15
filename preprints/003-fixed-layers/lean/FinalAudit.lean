import FixedLayers.Paper
import KTwoArithmetic
import BalancedFromRepository
import PositiveFromRepository
import FixedLayers.RoughTwo
import FinalWitness

-- Theorem 1: original quantifiers and both endpoint layers
#check FixedLayers.fixed_layers
#print axioms FixedLayers.fixed_layers
#check FixedLayers.fixed_layers_programs
#print axioms FixedLayers.fixed_layers_programs
#check FixedLayers.arc_estimates
#print axioms FixedLayers.arc_estimates
#check FixedLayers.Major.logSW
#print axioms FixedLayers.Major.logSW
#check FixedLayers.Transfer.Minor.vaughan_proved
#print axioms FixedLayers.Transfer.Minor.vaughan_proved
#check FixedLayers.Transfer.Minor.spacing_proved
#print axioms FixedLayers.Transfer.Minor.spacing_proved

-- First-sentence exponential grid approximation and the prescribed-change order
#check FixedLayers.continuum_grid_exp
#print axioms FixedLayers.continuum_grid_exp
#check FixedLayers.prescribed_below
#print axioms FixedLayers.prescribed_below
#check FixedLayers.Prescribed
#check FixedLayers.both_below
#print axioms FixedLayers.both_below
#check FixedLayers.continuum_arithmetic
#print axioms FixedLayers.continuum_arithmetic

-- K=1 and K=2 endpoints
#check FixedLayers.no_grid_one
#print axioms FixedLayers.no_grid_one
#check FixedLayers.no_continuum_one
#print axioms FixedLayers.no_continuum_one
#check FixedLayers.main_one
#print axioms FixedLayers.main_one
#check FixedLayers.arithmetic_grid
#print axioms FixedLayers.arithmetic_grid
#check FixedLayers.arithmetic_continuum
#print axioms FixedLayers.arithmetic_continuum
#check FixedLayers.impossible_above
#print axioms FixedLayers.impossible_above
#check FixedLayers.main_two_endpoint_full
#print axioms FixedLayers.main_two_endpoint_full
#check FixedLayers.cutoff_two_continuum
#print axioms FixedLayers.cutoff_two_continuum
#check FixedLayers.cutoff_two_grid
#print axioms FixedLayers.cutoff_two_grid
#check FixedLayers.cutoff_two_arithmetic
#print axioms FixedLayers.cutoff_two_arithmetic
#check FixedLayers.not_continuum_two_half
#print axioms FixedLayers.not_continuum_two_half
#check FixedLayers.not_grid_two_half
#print axioms FixedLayers.not_grid_two_half
#check FixedLayers.Empirical.not_arithmetic_two_half
#print axioms FixedLayers.Empirical.not_arithmetic_two_half

-- Theorem 2 and the definitions it unfolds
#check FixedLayers.fixed_layers_quantitative
#print axioms FixedLayers.fixed_layers_quantitative
#check FixedLayers.QuantitativeObstruction
#check FixedLayers.TypicalLoss
#check FixedLayers.failure_iff_strict
#print axioms FixedLayers.failure_iff_strict
#check FixedLayers.rowsAt_iff
#print axioms FixedLayers.rowsAt_iff
#check FixedLayers.prime_source_iff
#print axioms FixedLayers.prime_source_iff
#check FixedLayers.goldbachScale
#check FixedLayers.singularSeries
#check FixedLayers.Series.converges
#print axioms FixedLayers.Series.converges
#check FixedLayers.Series.positive
#print axioms FixedLayers.Series.positive
#check FixedLayers.Series.scale_lower
#print axioms FixedLayers.Series.scale_lower

-- Section 7.1 (20): unconditional FullLower witness and downstream chain
#check FixedLayers.Calibration.FullLower
#check FixedLayers.full_lower_from_repository
#print axioms FixedLayers.full_lower_from_repository
#check FixedLayers.Balanced.Input
#check FixedLayers.balanced_from_repository
#print axioms FixedLayers.balanced_from_repository
#check FixedLayers.Balanced.full_lower
#print axioms FixedLayers.Balanced.full_lower
#check FixedLayers.Calibration.lower_reference
#print axioms FixedLayers.Calibration.lower_reference
#check FixedLayers.Calibration.reference_of_lower
#print axioms FixedLayers.Calibration.reference_of_lower
#check FixedLayers.Obstruction.finite_obstruction
#print axioms FixedLayers.Obstruction.finite_obstruction
#check FixedLayers.Obstruction.loss_of_reference
#print axioms FixedLayers.Obstruction.loss_of_reference
#check FixedLayers.Calibration.quantitative_of_lower
#print axioms FixedLayers.Calibration.quantitative_of_lower
#check FixedLayers.Balanced.quantitative_of_input
#print axioms FixedLayers.Balanced.quantitative_of_input
#check FixedLayers.Calibration.quantitative_of_rough
#print axioms FixedLayers.Calibration.quantitative_of_rough
#check FixedLayers.Calibration.RoughTwoLower

-- Appendix B positive-proportion route
#check FixedLayers.Weak.pair_obstruction
#print axioms FixedLayers.Weak.pair_obstruction
#check FixedLayers.Weak.target_obstruction
#print axioms FixedLayers.Weak.target_obstruction
#check FixedLayers.Density.second_moment
#print axioms FixedLayers.Density.second_moment
#check FixedLayers.Density.positive_of_sieve
#print axioms FixedLayers.Density.positive_of_sieve
#check FixedLayers.Density.positive_proportion
#print axioms FixedLayers.Density.positive_proportion
#check FixedLayers.Density.sieve_from_repository
#print axioms FixedLayers.Density.sieve_from_repository
#check FixedLayers.Density.SieveUpper
#check Conjectures.Goldbach.CentralSieveUpper
#print axioms Conjectures.Goldbach.CentralSieveUpper

-- External theorem actually used by the Balanced bridge, and removed GRH layer
#check Conjectures.Goldbach.BalancedRoughSmallFactorException
#print axioms Conjectures.Goldbach.BalancedRoughSmallFactorException
#check New.grh
#print axioms New.grh
#check New.zeros_on_line
#print axioms New.zeros_on_line
#check New.zeta_zeros_on_line
#print axioms New.zeta_zeros_on_line
#check LFunction_eq_zero_re
#print axioms LFunction_eq_zero_re
#check riemannHypothesis
#print axioms riemannHypothesis
#check LFunction_ne_zero_of_half_lt_re
#print axioms LFunction_ne_zero_of_half_lt_re
