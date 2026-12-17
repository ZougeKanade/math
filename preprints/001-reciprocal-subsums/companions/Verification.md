# Lean verification · Parts II and III

[Part II proof map](Part-II/lean/README.md) · [Part III proof map](Part-III/lean/README.md) · [Part I verification](../lean/Verification.md) · [Verification script](verify.py)

## Scope

The Part II proofs cover Theorem 1.1, Corollary 1.2 (including failure sequences) and Theorem 1.3. The Part III proofs cover Theorems 1–4 under their stated hypotheses.

**Proposition 7.1 remains conditional in Lean.** The [Section 7 statements](Part-III/lean/P312III/Statements7.lean) distinguish the geometric estimates (7.2) and (7.3), called `Geom73`, from the lower bound (7.6), called `Hyp76`. Lean proves `Geom73 → Prop71` and `Prop71 → ConditionalSharpConsequence`. The second conclusion contains `Hyp76` as a premise. See the [scope of the two implications](Part-III/lean/README.md). The original Erdős problem 312 remains open in this work.

## Reproduction

Keep the directory layout and LF line endings from the repository. Run these commands in `preprints/001-reciprocal-subsums/companions`. The first check needs only Python 3.11 or later. It verifies input hashes, the local import graph and the recorded companion axiom lists. It does not run Lean.

```sh
python verify.py --check-only
```

For compilation and kernel replay, use Git, Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) including `leanchecker`, and a prebuilt Lake packages directory with Git checkouts at the revisions in the [Part I lockfile](../lean/lake-manifest.json). The Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [toolchain](../lean/lean-toolchain) and [Lake configuration](../lean/lakefile.toml) are shared with Part I. The script uses the existing dependency cache offline.

Substitute the paths to your toolchain and dependency cache. Choose a new output directory for each run.

```sh
python verify.py --bin /path/to/toolchain/bin --packages /path/to/.lake/packages --out check-both --jobs 2 --replay
```

Use `--part II` or `--part III` to select one supplement. Each selection includes all 56 Part I modules. The default is one worker. With `--jobs 2`, two modules can run concurrently once their imports are available. Omitting `--replay` skips the kernel replay step.

The script checks the compiler version and dependency revisions, builds local modules into the new directory, runs the axiom audits and compares the two companion reports with the saved lists. With `--replay`, it runs `leanchecker -v` on every local module relative to its imports. It checks the input hashes again before writing `verified.json`. The output directory also contains per-command logs.

## Local verification · 17 December 2026

| Source | Modules compiled | Modules replayed | Declarations audited |
|---|---:|---:|---:|
| [Part I dependency](../lean/SHA256SUMS) | 56 | 56 | [15](../lean/P312/Audit.lean) |
| [Part II](Part-II/lean/verification.tsv) | 90 | 90 | [19](Part-II/lean/audit-output.txt) |
| [Part III](Part-III/lean/verification.tsv) | 83 | 83 | [45](Part-III/lean/audit-output.txt) |

The combined run used two workers and a fresh output directory. All 229 modules compiled and replayed successfully. The tables for [Part II](Part-II/lean/verification.tsv) and [Part III](Part-III/lean/verification.tsv) record each module's source SHA-256 and the compiler and replay exit codes. A zero exit code indicates success. The [Part II manifest](Part-II/lean/SHA256SUMS) and [Part III manifest](Part-III/lean/SHA256SUMS) also cover the audit commands and saved output.

Each audited declaration depends only on axioms from the set `propext`, `Classical.choice`, `Quot.sound`. A conditional theorem can pass this check with its premises still explicit in its type. Kernel replay uses the same Lean distribution and prebuilt dependencies. These checks cover the Lean declarations. Human peer review, comparison of every manuscript argument with the formal proofs and questions of priority remain outside their scope.
