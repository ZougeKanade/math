# Revision history

## 2026-12-30 · [v1.3.1](https://github.com/ZougeKanade/math/releases/tag/v1.3.1)

[Part VII of 001](preprints/001-reciprocal-subsums/companions/Part-VII/Manuscript.md) proves mixed rank and projection estimates and gives a conditional reciprocal subsum bound with exponent $`65/118`$. The [evidence notes](preprints/001-reciprocal-subsums/companions/Part-VII/Evidence.md) separate the finite exclusion on 48 intervals from the arithmetic hypotheses. This release includes the PDF, LaTeX, web edition, Chinese summary, the two rational checks and their data. Earlier papers and Lean files are unchanged.

## 2026-12-30 · [v1.3.0](https://github.com/ZougeKanade/math/releases/tag/v1.3.0)

[Preprint 004](preprints/004-divisibility-interpolation-optimization/README.md) presents five results on divisibility, interpolation and linear optimization. Section 7 applies two of them to structured families of reciprocal sums. The release includes a web edition, standalone TeX source, offline MathML edition, Chinese guide and [two sets of finite tests](preprints/004-divisibility-interpolation-optimization/Evidence.md). The statements and verification status of 001–003 are unchanged.

A [30-page PDF](preprints/004-divisibility-interpolation-optimization/Manuscript.pdf) and a [section-by-section web edition](preprints/004-divisibility-interpolation-optimization/Manuscript.md) were added on 30 December. Both use the original revision 1 manuscript. The v1.3.0 tag and its original files are unchanged.

## 2026-12-21 · [v1.2.4](https://github.com/ZougeKanade/math/releases/tag/v1.2.4)

[Part VI of 001](preprints/001-reciprocal-subsums/companions/Part-VI/Manuscript.md) presents a conditional subsum bound, a separate bound for tables with a common integral label, and two examples about reconstruction at one centre. [Proof scope and checks](preprints/001-reciprocal-subsums/companions/Part-VI/Evidence.md) lists the three outstanding hypotheses in Section 4, the earlier inputs and the limits of the numerical verification. The release adds the PDF, source, web edition, Chinese summary and two rational checkers. Earlier manuscripts and Lean files are unchanged.

## 2026-12-17 · Lean supplements for 001 Parts II and III

[Part II](preprints/001-reciprocal-subsums/companions/Part-II/lean/README.md) adds Lean proofs of Theorem 1.1, Corollary 1.2 and Theorem 1.3. [Part III](preprints/001-reciprocal-subsums/companions/Part-III/lean/README.md) adds proofs of Theorems 1–4 and the conditional steps in Section 7. The geometric input to Proposition 7.1 remains open in Lean. The [verification record](preprints/001-reciprocal-subsums/companions/Verification.md) covers the two supplements and their shared Part I dependency. The manuscripts and the Part I proof snapshot are unchanged.

## 2026-12-15 · v1.2.3

Preprint 003 adds [Lean proofs of both main theorems](preprints/003-fixed-layers/lean/Paper003.lean), the [explicit reference bound](preprints/003-fixed-layers/lean/ReferenceCount.lean) and a [verification record](preprints/003-fixed-layers/lean/Verification.md). The web edition, PDF and Chinese summary update the verification notes and credits. The mathematical text remains at revision 1. Families 001 and 002 are unchanged.

[Source and build guide](preprints/003-fixed-layers/lean/README.md) · [File hashes](preprints/003-fixed-layers/SHA256SUMS) · [Release](https://github.com/ZougeKanade/math/releases/tag/v1.2.3)

## 2026-12-13 · v1.2.2

Family 001 adds [Part IV](preprints/001-reciprocal-subsums/companions/Part-IV/Manuscript.md) on the deficit for arbitrary lists and [Part V](preprints/001-reciprocal-subsums/companions/Part-V/Manuscript.md) on simultaneous covering and separation. Part V, Corollary 3, proves the lower bound posed in Part III, (7.6). The original paper files of Parts I–III and the Lean snapshot for Part I are unchanged. The conjectured linear exponent remains open.

[Revision and review record](preprints/001-reciprocal-subsums/companions/Review-IV-V.md) · [File hashes](preprints/001-reciprocal-subsums/companions/SHA256SUMS) · [Release](https://github.com/ZougeKanade/math/releases/tag/v1.2.2) · [Discussion](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217)

## 2026-12-12 · v1.2.1

Family 001 adds [Part II](preprints/001-reciprocal-subsums/companions/Part-II/Manuscript.pdf) on the prime tail and [Part III](preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.pdf) on approximation and separation. The revised drafts are dated 12 December. Part I, revision 6, its Lean snapshot and papers 002–003 retain their original mathematical content. The general deficit exponent is unchanged.

The [revision record](preprints/001-reciprocal-subsums/companions/Changes.md) covers the iteration costs, the two counting sets in Part III and the conditional application. One external AI reading in two stages covered the earlier drafts. Internal checks included the revised arguments, LaTeX builds, page inspection and local web math parsing. Human peer review and new formal proofs are outstanding.

[Companion files and hashes](preprints/001-reciprocal-subsums/companions/SHA256SUMS) · [Release](https://github.com/ZougeKanade/math/releases/tag/v1.2.1)

## 2026-12-06 · v1.2.0

All three papers now have typeset PDFs and LaTeX sources. See the [catalogue](CONTENTS.md) for the web editions and individual files. The mathematical revisions and the Lean verification status are unchanged.

The PDF for 002 includes all four supplements. In 002 and 003 the web editions use local vector images for displayed equations, including those in the Chinese summaries. The image descriptions preserve the original TeX. Each directory has build instructions and updated checksums. The hashes in earlier entries apply to the linked historical editions.

## 2026-12-06 · v1.1.0

First paper editions of families 002 and 003, both revision 1. Each includes the English manuscript, Chinese summary, a guide to the claims and evidence, and runnable Python checks. Family 001 and its formal verification snapshot are unchanged.

* [002](preprints/002-chen-windows/README.md) gives three fixed-window bounds for Chen representations. The review covered the sieve assignments, switched estimates and spectral inputs. The edition includes four mathematical supplements. Both lower enclosures, the upper calculation and the directed table checks were rerun. [File hashes](preprints/002-chen-windows/SHA256SUMS)
* [003](preprints/003-fixed-layers/README.md) compares three thresholds, gives a quantitative obstruction above their common value and treats the two-layer endpoint. The review checked the transfer arguments and quantifiers. The finite grid example was rerun. [File hashes](preprints/003-fixed-layers/SHA256SUMS)

These are AI-assisted preprints. Human peer review and complete Lean verification are outstanding. The two proofs leave the binary Goldbach problem open.

- 002 manuscript SHA-256 `a61da2d9585e76442c86192d977a9547fb6f33c6acce824943c7508ade5f7880`
- 003 manuscript SHA-256 `3c8748fe95cc84d201a4f6f282a117101bbe06b5950f7a757c611f5e8c3be554`

## 2026-12-05 · v1.0.0

First public edition. The release adds repository licensing terms and updates the accompanying README to point to them. The manuscript and Lean snapshot retain their verified bytes.

Family 001 pairs manuscript revision 6, attributed to ZougeKanade, with Lean snapshot 1. Revisions 5 and 6 clarify the presentation, contributions and review history. The formal verification record identifies revision 4 because that was the manuscript used for the original comparison. See [evidence](preprints/001-reciprocal-subsums/Evidence.md).

- Revision 6 manuscript SHA-256 `554f24d63ab3f81cb1cee08dad1e689ad8e0d345fff1414ebbaca107a548872f`

### Earlier internal verification baseline

Family 001 pairs manuscript revision 4 with Lean snapshot 1. The verification record and accompanying summaries supply the checks completed after the manuscript was written. The manuscript is preserved byte for byte.

- Manuscript SHA-256 `e2d8e824ef7d58b38426583a61b3451675c74d010da1528d468a543a6c848369`
- Lean input manifest SHA-256 `ddbba3499ec31e0f67bd7cbd4cdf219e494f005ecbd232b578e865a3c96ddb74`

For each public revision, record the date, affected statements, changes to proofs, and verification repeated. Preserve earlier versions by Git tag. Mark any withdrawn claim in the catalogue with a link to the explanation.
