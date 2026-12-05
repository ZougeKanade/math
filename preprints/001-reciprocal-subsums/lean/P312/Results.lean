module

public import P312.Assembly
public import P312.GroupBack
public import P312.RowSum
public import P312.Large
public import P312.Divisor
public import P312.Fourier
public import P312.Cover
public import P312.Scales
public import P312.MeasureCount
public import P312.Positive

/-! The two results for Erdős problem 312. The conjecture itself remains open. -/

public section
namespace P312

theorem common_interval : CommonInterval :=
  commonInterval_of_fourier fourierCriterion

theorem composite_bound : Estimate id CompositeBand :=
  Composite.composite_of_budget common_interval
    (Composite.budget_of_rows (Composite.large_rows divisorEstimate))

theorem general_indexed : IndexedGeneral :=
  general_assembly common_interval composite_bound
    (heavyA_of_fourier fourierCriterion frequency_cover)

theorem reduction : Frozen ↔ LinearBound Restricted :=
  reduction_assembly common_interval composite_bound
    (heavyB_of_fourier fourierCriterion frequency_cover)

theorem general_positive : PositiveGeneral :=
  positive_general_iff.mpr (indexed_general_iff.mp general_indexed)

theorem reduction_positive : PositiveLinear ↔ LinearBound Restricted :=
  positive_linear_iff.trans (frozen_iff.symm.trans reduction)

theorem reduction_with_length : PositiveLength ↔ LinearBound Restricted :=
  positive_length_iff.trans reduction_positive

end P312
