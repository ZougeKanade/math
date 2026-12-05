# Approximating One by Reciprocal Subsums and a Reduction to Primes

**Author**  ZougeKanade

**Project**  Zouge Mathematics (project name only, no institutional affiliation implied)

**AI research contributors**  OpenAI Codex

**External AI reading of earlier material**  DeepSeek

Working manuscript · Revision 6 · 5 December 2026

[Human and AI contributions](Manuscript.md#human-and-ai-contributions) · [Configuration and review limits](Evidence.md)

## Suggested citation

ZougeKanade. *Approximating One by Reciprocal Subsums and a Reduction to Primes*. Zouge Mathematics, working manuscript, revision 6, 5 December 2026. Accompanying Lean sources, v1.

[Paper](Manuscript.md) · [Chinese summary](摘要.md) · [Claims and evidence](Evidence.md)

A improves the general deficit exponent in Korsky v2, Theorem 1, by a factor of order √(log K). B gives an exact restricted prime criterion and a sequence criterion for failure. The conjecture fails exactly when restricted families avoid the target interval along a sequence with both x and M/x tending to infinity. Whether such a sequence exists remains open. Problem 312 remains open. The paper identifies the methods borrowed and the arguments supplied here. The comparison establishes no claim of priority.

## Reading and reproduction

Start with §1, then compare [the statements](lean/P312/Manuscript.lean) and [the verification record](lean/Verification.md). The frozen project refers to v4 by design. Revision 6 adds authorship and contribution details to v5. Both preserve the v4 statements and proofs. Earlier checks do not certify this editorial revision. AI assistance and review limits are described in the paper. Human peer review and reproduction on another machine remain outstanding.

Follow [the setup instructions](lean/README.md) for Python 3.11+, Git, Lean 4.36.0 and the pinned, built dependencies. Preserve LF and use a fresh output directory. From the lean directory, substitute your local paths and run

```sh
python verify.py --bin /path/to/toolchain/bin --packages /path/to/.lake/packages --out check-one --replay
```

Original text is available under CC BY 4.0 and original code under Apache 2.0. See the [repository licenses](../../LICENSE.md) and [upstream notices](lean/P312/NOTICE.md).
