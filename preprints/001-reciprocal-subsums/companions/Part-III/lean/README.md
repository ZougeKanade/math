# Part III · Lean proofs of Theorems 1–4

[Paper](../Manuscript.md) · [Proof scope](../Evidence.md) · [Statements](P312III/Statements.lean) · [All imports](P312III/MainResults.lean) · [Reproduce the checks](../../Verification.md)

Import `P312III.MainResults` to load the 83 modules in `P312III`. The four main theorems use the hypotheses in [Statements](P312III/Statements.lean). All four are independent of the outstanding geometric argument in Section 7.

| Paper | Lean declaration | Scope |
|---|---|---|
| Theorem 1 | [`thm1`](P312III/Thm1Main.lean) | One ordering works for every admissible prefix length, deletion set and target. The failure probability bound is for each specified length. |
| Theorem 2 | [`thm2`](P312III/Thm2Main.lean) | The same support works for all real centres. The concentration estimate displays the factor $2x^B$ explicitly. See also [`thm2GreedyB`](P312III/Thm2GreedyB.lean) for greedy separation. |
| Theorem 3 | [`thm3`](P312III/Thm3Main.lean) | Separation holds on a product of arithmetic progressions, with $0 < b < \theta(0)$. |
| Theorem 4 | [`thm4` and `thm4_joint`](P312III/Thm4Final.lean) | Under the additional bound on the prime logarithms, one stopping prefix supports the simultaneous guarantees. The joint theorem supplies the same witness for the counting and whole-box conclusions. |

The formal proofs use finite Fourier arguments. The continuous versions of Lemmas 2.1 and 4.1 in the manuscript are outside this verification scope.

## Section 7 · What remains conditional

[Statements7](P312III/Statements7.lean) separates the two inputs to the final application.

1. **Geometry in Proposition 7.1.** For admissible configurations with sufficient multiplicities and avoidance, `Geom73` asks for witnesses $r,\rho$ satisfying (7.2) and (7.3). This existence statement remains unproved in Lean. The paper uses the covering bound of Letwin–Reis–Rothvoss, the inverse Santaló inequality and a projection and volume argument.
2. **What follows from the geometry.** [`geom73_implies_prop71`](P312III/Section7Prop71.lean) derives Proposition 7.1 from `Geom73`. The bounds in (7.4) hold uniformly over real translates. The additional bound for $W$ allows the starting point to depend on the fixed prime-size constant.
3. **The lower bound (7.6).** [`prop71_implies_conditionalSharpConsequence`](P312III/Section7Conditional.lean) derives the conditional application from `Prop71`. The definition of `ConditionalSharpConsequence` still has `Hyp76` as its premise. [Part V, Corollary 3](../../Part-V/Manuscript.md) addresses (7.6) on paper under the original coordinate restriction. This package has no Lean proof of that lower bound.

These implications introduce no new axiom. The [axiom audit](AxiomAudit.lean) covers 45 declarations, including the four main theorems and the conditional implications. See the [recorded output](audit-output.txt), [module checks](verification.tsv) and [input hashes](SHA256SUMS).

[Section7Heavy](P312III/Section7Heavy.lean) adapts the heavy-prime argument from [Part I](../../../lean/P312/Scales.lean) to bound the cardinality of the support. See also the [contributions](../../../../../ATTRIBUTION.md), [licenses](../../../../../LICENSE.md) and [Part I notices](../../../lean/P312/NOTICE.md).
