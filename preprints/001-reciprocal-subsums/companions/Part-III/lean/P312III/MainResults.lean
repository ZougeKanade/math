import P312III.Defs
import P312III.Elementary
import P312III.Hoeffding
import P312III.Lemma23
import P312III.Lemma22
import P312III.Statements
import P312III.Consequences
import P312III.Theorem4Consequence
import P312III.Statements7
import P312III.Thm2Main
import P312III.Thm3Main
import P312III.Thm2Corollaries
import P312III.Thm2GreedyB
import P312III.Thm1Main
import P312III.Thm4Basic
import P312III.Thm4WholeBox
import P312III.Thm4Final
import P312III.Section7Extra
import P312III.Section7Bounds
import P312III.Section7Prop71
import P312III.Section7Conditional

/-!
Entry point collecting the verified Part III modules.

Verified results currently include:
* `P312III.lemma22`, `P312III.lemma23`
* `P312III.thm1 : Thm1`
* `P312III.thm2 : Thm2 a` for every `a`
* `P312III.thm3 : Thm3 b` for every `b`
* unconditional Theorem 2 consequences `P312III.thm2Greedy`,
  `P312III.thm2Greedy_a0_numeric_unconditional`, and the arbitrary fixed
  `B ≥ 0` greedy-separation theorem `P312III.thm2GreedyB`
* `P312III.greedy_separated_card`, `P312III.boxSeparated_of_noShortDiff`
* `P312III.no_exclusion_when_c_logL_gt_one`
* `P312III.thm4 : Thm4`, `P312III.thm4LogCount : Thm4LogCount`,
  `P312III.thm4WholeBox : Thm4WholeBox` (unconditional), together with the
  joint-witness theorem `P312III.thm4_joint` deriving all three from one
  application of `P312III.thm4_data`
* Theorem 4 deterministic tools (`P312III.V_pos`, `P312III.exists_firstStop`,
  `P312III.wholeBoxRate_le_prod_of_noShortDiff`)
* Section 7 unconditional reductions:
  - `P312III.vupper_of_bounds73`: (7.2)+(7.3) implies the translate-uniform
    `V` bound (7.4);
  - `P312III.wupper_of_bounds73`: under fixed `C1` and `log p ≤ C1 L^2`, the
    optional `W` bound (7.4) follows from (7.2)+(7.3), uniformly over translates
    and with a start chosen after `C1`;
  - `P312III.geom73_implies_prop71`: packages the geometric input `Geom73`
    into the corrected `Prop71` (all-translate `VUpper`/`WUpper`);
  - `P312III.prop71_implies_conditionalSharpConsequence` and
    `P312III.geom73_implies_conditionalSharpConsequence`: under the explicit
    hypothesis `Hyp76`, `Prop71` implies `ConditionalSharpConsequence`.

The only unproved geometric input is `P312III.Geom73`, i.e. the existence of
`r, ρ` satisfying (7.2)+(7.3) for all admissible configurations.  In the
manuscript this comes from the geometry-of-numbers covering bound of
Letwin–Reis–Rothvoss and the inverse Santaló inequality; these two external
geometric results are not formalised here and no axiom is introduced for them.
The hypothesis (7.6) (`Hyp76`) is kept as an explicit hypothesis and is not a
target of proof.  All Part I compression/counting inputs used in the reduction
are taken from the locally verified Part I modules.
-/
