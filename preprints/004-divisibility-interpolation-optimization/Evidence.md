# Review and reproducibility

*Five results on divisibility, interpolation and linear optimization*

Zouge Mathematics 004 · Revision 1 · 30 December 2026

[PDF](Manuscript.pdf) · [LaTeX source](Manuscript.tex) · [Web edition](Manuscript.md#abstract) · [Offline reading package](https://github.com/ZougeKanade/math/releases/download/v1.3.0/004-v1.3.0.zip) · [Examples](examples.py) · [Further checks](additional.py) · [Recorded output](results.txt)

## Review history

ZougeKanade selected the direction and directed the project. AI agents in OpenAI Codex worked out the arguments, prepared the manuscript and performed internal checks. Separate AI readers examined the proofs in Sections 2–7. Kimi K3.2 Flash, through OpenCode Go with the max reasoning setting, then read the preceding manuscript twice in one session. The first packet omitted the byline and contribution statement. The second retained the same mathematical text and added context, questions and computational checks. These were two stages of one AI review. The revised text has not been returned to that reviewer. There has been no independent human peer review or formal verification. No claim of priority or resolution of Erdős problem 312 is made.

## Changes after the two readings

* **Section 2.** The proof now specifies the multiplier as the modulus times a common denominator. The two slopes are then multiples of the modulus before the new primes are chosen. The proposed counterexample did not satisfy the setup. A separate example in the code illustrates why merely asking the multiplier to be divisible by the modulus can fail. The proof of the CM application explains the torsion count and the local cancellation.
* **Sections 3–4.** The moving family of seven points is now described as a dense open set. Rank drop first extends to all distinct septuples in the ambient space, then to collisions on the curve. The argument works directly over the given algebraically closed field. The text also separates the two line restrictions and identifies the intersection with the prescribed label space.
* **Section 5.** The recurrence bounding the carry coefficients is written in the direction used for induction. Each choice of the set of small leading coefficients is a separate branch of the finite procedure.
* **Section 6.** The growth estimate now sums over level sequences and paths, takes traces, and applies a triangle inequality before squaring. A trace bound and the strict fixed-choice inequality in the two-step example are explicit.
* **Section 7.** The polynomial row is defined separately from the integer data. The transfer includes equality at the bound on the positive numerator. Every reciprocal sum in the application remains strictly below one.

The five principal theorem statements are unchanged. The reading copy uses static MathML. The standalone TeX file is authoritative.

## Running the examples

Use Python 3.12 with assertions enabled, from the directory containing the two scripts. Both use only the standard library.

~~~text
python -I -B -X utf8 examples.py
python -I -B -X utf8 additional.py
~~~

The first script includes 82 matrices with successive centres in characteristics 2, 3, 5, 7, 11, 13, 17, 19 and 23. In characteristic two the equation is $`y^2+y=x^3+x`$. In the other cases it is $`y^2=x^3+x+1`$. The script checks 108 sets of evaluation denominators and all the representations in the tested numerator range for 418 pairs of rows, including 56 four-column pairs.

The second script uses 990 cubic matrices at distinct ordinary points. Of the 180 cases with seven double points on a quintic, 90 have a square evaluation matrix. In the other 90 the target already has larger dimension than the source. The fibre tests cover 32 instances over the field of seven elements. The left-inverse tests use a finite grid and fifteen iterates. The period examples include 8,500 comparisons with direct enumeration. They do not implement the general period algorithm. Finite tests do not establish the statements for arbitrary characteristic, arbitrary right-hand sides or arbitrary path lengths.
