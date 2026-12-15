# Prime reweighting on finitely many factor layers

[Paper](../Manuscript.md) · [Statement map](../Evidence.md) · [Verification record](Verification.md) · [Lean output](audit-output.txt) · [Source hashes](SHA256SUMS)

**Start with [Paper003.lean](Paper003.lean).** For every positive integer `K`, the declaration `FixedLayers.paper003` pairs the three characterizations of the threshold with the quantitative obstruction above it. The hypotheses concern reweighting primes. These results leave the binary Goldbach conjecture open.

## Where to read the proof

| Result | Lean entry | What to inspect |
|---|---|---|
| Theorem 1, (8) | [fixed_layers](FixedLayers/Main.lean) | [MainResult](FixedLayers/Threshold.lean) gives the implications, the two equalities of suprema and both strict ranges. |
| Finite programs | [fixed_layers_programs](FixedLayers/Paper.lean) | [FiniteProgram](FixedLayers/FiniteProgram.lean) accounts for rounding at the visibility boundary. |
| Exponential accuracy | [continuum_grid_exp](FixedLayers/BernsteinGrid.lean) | The bound holds at every sufficiently large denominator at a strictly lower positive level. |
| Common choice of weights | [prescribed_below](FixedLayers/Paper.lean) | One change at each scale works before choosing the three accuracy exponents. |
| One and two layers | [main_one](FixedLayers/Necessity.lean) · [main_two_endpoint_full](KTwoArithmetic.lean) | The empty-family convention applies at one layer. For two layers all three suprema equal 1/2 and none is attained. |
| Theorem 2, (9) | [fixed_layers_quantitative](BalancedFromRepository.lean) · [paper003_eq9](Paper003.lean) | See the strict discrepancy bound with the positive constant chosen before the exceptional-set exponent. |
| Reference count, §7.1 | [full_lower_from_repository](FinalWitness.lean) · [reference_eighth](ReferenceCount.lean) | The second file also recovers the explicit one-eighth bound. |
| Appendix B | [positive_proportion](PositiveFromRepository.lean) | A separate bridge supplies the sieve upper bound. |

The arithmetic definitions are in [RealModel](FixedLayers/RealModel.lean). [RowMaximum](FixedLayers/RowMaximum.lean) gives the finite maxima and specializes the weights to the prime source. [Domains](FixedLayers/Domains.lean) defines the continuous and grid problems.

## Reproduce the checks

Use an LF checkout, Python 3.10 or newer, Git and the Lean 4.36.0 release. Run the following commands from this directory. The first command requires only Python and checks the 116 distributed Lean files and the five build inputs. The grid example in the paper has a [separate test](../certificates/grid.py).

~~~sh
python -B verify.py --inputs-only
~~~

The external proofs come from [goldbach-proofs at bc079c28](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/bc079c289aeb68e72d51cefb41f71dac3a6fd677). Use an existing local Git repository containing that commit and its blobs. To fetch them into a new scratch directory, run the following commands once.

~~~sh
git init check-003/goldbach-input
git -C check-003/goldbach-input remote add origin https://github.com/CGandGameEngineLearner/goldbach-proofs.git
git -C check-003/goldbach-input fetch --depth=1 origin bc079c289aeb68e72d51cefb41f71dac3a6fd677
python -B verify.py --upstream check-003/goldbach-input --out check-003/source-check --prepare-only
~~~

This reads Git objects at the pinned commit, reconstructs the checked module split and verifies all 929 source hashes. The checkout of the external repository can stay on its current branch. The staging step restores the checked line endings in five local files. See [the source notes](NOTICE.md).

For the full check, use an installed toolchain and a prebuilt Mathlib cache matching [lake-manifest.json](lake-manifest.json). With Lean installed through elan, the following example uses a POSIX shell. The first command sets up dependencies and may use the network. Skip it if you already have the locked packages and their compiled files. On Windows, supply the two directories directly. Use a short output path and a new directory on each run.

~~~sh
lake exe cache get
python -B verify.py --upstream check-003/goldbach-input --out check-003/full \
  --bin "$(dirname "$(elan which lean)")" --packages .lake/packages --replay
~~~

Check that the package revisions still match the distributed lock after setup. The script checks the input hashes and each package's Git revision. It uses the Lean executable directly and does not download packages. Lake supplies the dependencies only. Omit `--replay` for a compile and axiom check. With `--replay`, the checker also requires a successful verbose replay for each module. Logs go under the chosen output directory. An optional `--prefix` at the end of the command takes a local resource guard and its arguments.

A full run is substantial. Allow several GiB for outputs in addition to the caches. The recorded runs used a 32 GiB Windows machine, serial compilation and a nominal 12 GiB job limit. See [Verification](Verification.md) for the actual measurements, the meaning of the two runs and the trusted inputs.
