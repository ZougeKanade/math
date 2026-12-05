# Source notices

The problem statement used in [Index.lean](Index.lean) derives from [Erdős problem 312 in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/312.lean#L33).

Copyright 2025 The Formal Conjectures Authors.

The [upstream license](https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/LICENSE) is Apache 2.0. A [copy of that license](../Apache-2.0.txt) accompanies these materials.

**Changes in Index.lean.** The statement is taken from the frozen task formulation with a local classical decision instance and indentation changes. It is defined as a proposition named `Frozen`. The file proves equivalences with multiset formulations. It does not assert the original conjecture. Upstream task metadata and proof placeholders are omitted.

The dependency lock follows the Goldbach project's Lean environment with the root package renamed. The imported Mathlib and other dependencies remain separate projects with their own notices. [Packing.lean](Packing.lean) gives a general-radius argument with labelled centres. It cites Mathlib's special case in [BesicovitchVectorSpace.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/BesicovitchVectorSpace.lean).

These notices concern the indicated upstream material. They do not select a license for new contributions.
