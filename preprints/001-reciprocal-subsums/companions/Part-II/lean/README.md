# Part II · Lean proofs of the prime tail estimate and reduction

[Paper](../Manuscript.md) · [Proof scope](../Evidence.md) · [Definitions](P312II/Defs.lean) · [Main results](P312II/MainResults.lean) · [Reproduce the checks](../../Verification.md)

The 90 modules in `P312II` use the [Part I snapshot](../../../lean/README.md). Import `P312II.MainResults` to access the following declarations in the namespace `P312II`.

| Paper | Lean declaration | Scope |
|---|---|---|
| Theorem 1.1 | [`theorem11`](P312II/MainResults.lean) | For all sufficiently large real $x$, an avoiding multiset of positive integers has prime tail mass at most $Cx$. The cutoff $\log p \ge Y(x)$ includes equality. |
| Corollary 1.2 | [`corollary12`](P312II/MainResults.lean) | Equivalence of `P312.Exponential` and `SharpReduction`, together with the equivalence of failure of the latter and `SharpEscaping`. |
| Corollary 1.2, failure form | [`not_exponential_iff_sharpEscaping`](P312II/MainResults.lean) | Failure of the original exponential estimate is equivalent to a sequence of restricted examples with both the scale and the mass divided by that scale tending to infinity. |
| Theorem 1.3 | [`theorem13`](P312II/MainResults.lean) | Each fixed integer $k \ge 1$ has its own constants. Both endpoints of the interval for the cutoff are included. |

In [`InRange`](P312II/Defs.lean), the inequalities $xL < p < \exp(Y(x))$ and $L/x < m_p/p < 1$ are strict, where $L=\log x$ and $m_p$ is the multiplicity of $p$. The remaining linear bound on this range is open. Corollary 1.2 proves the reduction in both directions.

The proofs are assembled in [TailEstimate](P312II/TailEstimate.lean), [Reduction](P312II/Reduction.lean) and [FixedIteration](P312II/FixedIteration.lean). The [axiom audit](AxiomAudit.lean) lists 19 declarations. See the [recorded output](audit-output.txt), [module checks](verification.tsv) and [input hashes](SHA256SUMS).

[Contributions](../../../../../ATTRIBUTION.md) · [Licenses](../../../../../LICENSE.md) · [Part I notices](../../../lean/P312/NOTICE.md)
