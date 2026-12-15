# Verification record for preprint 003

**15 December 2026 · v1.2.3 · Lean 4.36.0**

[Statement file](Paper003.lean) · [Reproduction instructions](README.md) · [Axiom reports](audit-output.txt) · [Per-module results](verification.tsv) · [Paper correspondence](../Evidence.md)

Both main theorems have Lean proofs for every positive integer layer bound. The conclusions include the order of the quantifiers in (9), the strict inequality in the discrepancy and the exponential tolerance in Theorem 1. The two-layer endpoint and the explicit bound in §7.1 have separate checks. No claim of general endpoint attainment follows.

## What was checked

| Check | Result |
|---|---|
| Original build | The first run compiled 924 proof and dependency modules into a fresh output directory, then compiled three audit modules. All 927 eventually passed. |
| Kernel replay | Lean's own `leanchecker` replayed each of those 927 modules separately. Each final successful record names the intended module and the hash of the compiled object. |
| Independent internal rebuild | A separate Codex review recovered the 111 local sources, built them in a new output tree and compared the compiled objects. All 111 matched the first run byte for byte. This included two bridges using the checked external objects. |
| Additional checks | The reviewer also compiled [FinalWitness](FinalWitness.lean), [FinalAudit](FinalAudit.lean), [Paper003](Paper003.lean) and [ReferenceCount](ReferenceCount.lean), for 115 builds in this second pass. The first two repeated prior checks. The last two added the combined statement, the expanded inequality and the explicit reference bound. |
| Second replay | The reviewer replayed 12 key modules, including both new files. Ten repeated earlier replays. Across both runs the union contains 929 distinct modules. |
| Axioms | The 54 reports in FinalAudit matched on both runs. Paper003 and ReferenceCount added 21 reports, some on the same names. The [transcript](audit-output.txt) covers 66 distinct names. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| Source checks | The original production sources contained no placeholder proofs, custom axioms or uses of native decision procedures to close a proof. [AxiomScan](AxiomScan.lean) enumerates declarations in an imported environment for diagnostics. A declaration present there need not be a dependency of a theorem. |

[verification.tsv](verification.tsv) gives one row per distinct module. The two exit columns record successful compilation and replay for that module. The last two columns indicate repeated checks. A dash means no second check of that kind. The two entries first introduced by the reviewer have one successful run each. The object hashes identify the recorded build on Windows x86-64. Other environments may produce different object bytes.

## Proof routes

Theorem 1 uses the analytic inputs proved in the local modules. It does not import the external GRH development. For Theorem 2, the paper proves an almost-all lower bound by the circle method. The formal proof uses a [formalized exceptional-set estimate](BalancedFromRepository.lean) and the finite tests of Appendix A. [BalancedInput](FixedLayers/BalancedInput.lean) reconciles the factor of two between the scales and handles the dyadic endpoints. The external proof uses `New.grh`, which is itself proved in the imported development. Its axiom report, the report for the external terminal theorem and the report for the local bridge appear in the transcript. Neither main theorem takes GRH or an analytic estimate as an assumption.

The independent [reference count proof](ReferenceCount.lean) takes the modulus-one term of the error bound and removes prime powers. It gives the explicit one-eighth lower bound for every fixed positive exceptional-set exponent. The formal verification targets the main statements and listed consequences. It does not reproduce every intermediate argument, including the full generality of the approximation discussion in §7.2. The [finite example](../certificates/grid.py) is a separate Python calculation.

## Snapshot and limits

* The [input list](SHA256SUMS) has SHA-256 `5b99c8db17b389c06e80f3b74aad079f2630da0657a1a5e3512f14fc0dfc6e3a`. It covers the 116 supplied Lean files, the verification script, the module plan and the three build configuration files. [modules.json](modules.json) fixes the order and exact source hashes after reconstruction. The paper compared with Lean was revision 1, web SHA-256 `c26686f34e07484354c77933e3426489f4da68d70bce6f3571f34578fe77a07d`. The accompanying editorial update changes verification notes and credits. The mathematical statements are unchanged.
* The recorded compiler commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Both runs trusted the installed Lean distribution and cached Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with the packages in the lock. Kernel replay rechecks each selected module's new declarations relative to its imports. The two runs used the same kernel implementation. They did not rebuild or replay the base libraries from source.
* The [external sources](NOTICE.md) were part of the first compilation and replay. One large proof was rearranged and split across four files. Eight preliminary attempts or probes around that file reached a measured peak up to 1.94 MiB above the nominal 12,288 MiB job limit. After the split, the highest recorded successful production build peak was 12,285.27 MiB. One interrupted batch lacks a final aggregate resource record. Its 40 completed modules have individual records and subsequent replay evidence. All required compilation and replay targets eventually succeeded.
* The public script reconstructs the source tree from the checked files and Git objects. The release check recovered all 929 input hashes. The build and replay results above come from the original guarded runs and the independent follow-up. They do not represent a third build with the packaging script.

These were AI-assisted internal checks. They do not establish priority, human peer review, or a resolution of the binary Goldbach conjecture.
