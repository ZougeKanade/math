# Claims and verification scope

[Paper](Manuscript.md) · [PDF](Manuscript.pdf) · [中文摘要](摘要.md) · [Computed output](results.txt)

**Theorem 1.1 is conditional.** A counterexample to the estimate would have to give the entire compatible family of inputs in Section 2 by an arithmetic construction that remains to be justified. The exponent one problem is open in this work.

| Claim | Justification supplied | Outstanding work |
|---|---|---|
| Common reconstruction and prefix bounds | Lemmas 3.1 and 3.2 | Produce the conditional true ranks and separation for the selected arithmetic columns |
| Transfer to the old square space | Lemmas 4.1 and 4.2 and the stopping rule | Supply the initial uniform window on that family |
| Return to the measured length | Lemma 5.1 with the original nested projections | Obtain all bounds in P on the same data, including the estimate for targets chosen afterwards |
| Incompatibility of the profiles | Proposition 6.1, [profile data](profiles.json) and [rational check](verify.py) | Derive the arithmetic parameters and the small-rank bound Z |
| Reciprocal subsums | Section 6.3, under R, Z, P, M and W in the cases specified | Prove the joint construction at the exact mass power |
| Supplementary parameter test | [Schedules](descent.json), [recurrences](Descent.md) and [replay](descent.py) | Justify the underlying arithmetic descent rules |

## Reproduction

Run in this directory with Python 3.10 or newer. Both scripts use only the standard library and read their adjacent data. They require no network. The expected output is [results.txt](results.txt).

```text
python -I -B -X utf8 verify.py
python -I -B -X utf8 descent.py
tectonic Manuscript.tex
```

The first program checks closed interval coverage, the preliminary and level tests, and both affine branches of every mixed inequality. The 45 middle rows and the three outer rows use different schedules. The minimum over the middle level tests is 228717/1300000000. For the mixed tests alone it is 3667779/1300000000. These are differences in specified inequalities. They are not allowable increments to the exponent.

The first program and [profiles.json](profiles.json) suffice to reproduce the finite exclusion in Section 6. The five supports and offsets are given in Section 6.1 and in the program. The fifth test is zero on every row and checks only the terminal inequality.

The second program performs 4,259 scalar updates, of which 3,902 are mixed. Its only data file is [descent.json](descent.json). Verification of the supplementary arithmetic recurrences would require additional theorems. In particular no negative width is used as a length.

## Review history

DeepSeek V4.1 Flash 1214 via OpenCode Go reviewed an earlier anonymized draft in two stages in one session. The second reading used the same text plus background and questions. The model ran both original scripts. The review did not establish the joint arithmetic hypotheses, check the literature for priority or examine this revision.

We clarified the joint quantifier in Theorem 1.1 and the separation required for every fixed positive gain in M. We expanded the truncation, trace and projection estimates in Sections 3–5, separated the finite check from the supplementary data, and made the terminal tests match the proof. The conditional exponent and the 45 interior rows are unchanged. The revised programs were run again locally.

The outer rows use simplified sufficient budgets and explicit prefix requirements. The middle rows record only the parameters used in the paper. We do not give a certificate for deriving the initial windows or the projection bounds from general reciprocal lists. The paper uses neither the truth of the conclusion of Part VI nor an assumption of exponent one. No formal verification or human peer review is claimed.
