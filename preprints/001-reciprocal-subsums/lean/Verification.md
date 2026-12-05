# Verification record

The source snapshot is identified by SHA-256 of [SHA256SUMS](SHA256SUMS), `ddbba3499ec31e0f67bd7cbd4cdf219e494f005ecbd232b578e865a3c96ddb74`. The list covers 56 Lean modules and three build inputs. The accompanying English manuscript at internal revision 4 has SHA-256 `e2d8e824ef7d58b38426583a61b3451675c74d010da1528d468a543a6c848369`. Subsequent editorial versions require a separate comparison.

## Scope

Both main theorems and the equivalence for a sequence of counterexamples are proved without extra mathematical assumptions. [Manuscript.lean](P312/Manuscript.lean) states these in deficit notation. [Results.lean](P312/Results.lean) includes the indexed forms. All claims use the same input snapshot.

| Check | Evidence |
| --- | --- |
| Author rebuild | The direct workflow in [verify.py](verify.py) compiled every module in a new output tree. All 56 modules exited successfully without warnings. |
| Kernel replay | The same workflow ran the Lean distribution's leanchecker separately on all 56 modules. Every replay succeeded relative to the imported environment. This checks the project declarations with Lean's own kernel. |
| Independent internal rebuild | A separate AI verifier copied and rehashed all inputs, constructed a new import order, and compiled all 56 modules in a separate output tree on the same Windows x86-64 machine. All exited successfully without warnings. |
| Statement comparison | The verifier checked definitional equality with the frozen indexed proposition and both directions of the reduction. It also checked the two manuscript statements and failure sequence. |
| Axiom reports | All 15 reports in the distributed audit and 12 further checks by the verifier returned exactly `propext`, `Classical.choice` and `Quot.sound`. See the [compiler output](audit-output.txt). |
| Dependencies | Both runs used the same Lean 4.36.0 toolchain and local dependency caches. The nine package revisions matched the lock. The upstream caches were trusted. |

The formal proofs use some different intermediate arguments, described in the [proof guide](README.md). Neither the historical discussion nor every intermediate estimate in the manuscript is claimed to have a matching Lean theorem. There was no platform adjudication, independent reimplementation of the kernel, or rebuild of the imported libraries from source. The work has not undergone external peer review. No priority claim follows from these checks.
