# Five results on divisibility, interpolation and linear optimization

ZougeKanade · Zouge Mathematics 004 · Revision 1 · 30 December 2026

[PDF](Manuscript.pdf) · [LaTeX](Manuscript.tex) · [中文导读](中文导读.md) · [Review and reproducibility](Evidence.md) · [Citation](README.md#suggested-citation)

## Abstract

We give five results on simultaneous divisibility, interpolation, and
linear optimization. For up to seven integer shifts, pairwise
congruence compatibility suffices to prescribe, to arbitrary accuracy,
the limiting sizes of divisors on the square-root scale. For elliptic
normal curves of degree at least five we characterize surjectivity of
ambient interpolation with prescribed local multiplicities. On a
curve of arbitrary genus we compute the pole orders needed to realize
labels on complete fibres, including repeated fibres. For a fixed
polynomial matrix we determine the least eventual vertex period common
to all integral right-hand sides of bounded degree under a boundedness
hypothesis. For grouped linear maps we prove attainment of the optimal
spectral radius with a shared left inverse at each target. We conclude
with an application to the minimum positive gap below one in a
polynomial family of reciprocal sums.

## Contents

- [1. Introduction](#sec-intro)
- [2. Divisors near the square root at seven shifts](web/02-shifts.md#sec-shifts)
- [3. Ambient interpolation along an elliptic normal curve](web/03-normal.md#sec-normal)
- [4. Interpolation on complete fibres of a curve](web/04-fibres.md#sec-fibres)
- [5. Least common periods of parametric integer hulls](web/05-period.md#sec-period)
- [6. One left inverse for several incoming maps](web/06-channels.md#sec-channels)
- [7. An application to gaps below one](web/07-gaps.md#sec-gap)
- [References](web/07-gaps.md#refs)

<a name="sec-intro"></a>

## 1. Introduction

Consider a row of integers $`n_i=A-t_iB`$. A choice of small
integer numerators may make $`\sum_i k_i/n_i`$ close to one.
The arithmetic changes with the question being asked. Can we
prescribe divisors in several columns at once? If a polynomial is
constrained to have a constant residue in each column, what degrees
can it have? As $`A,B`$ vary polynomially with a parameter, how
often must the formula for the best numerator change?

We study these questions along with two related interpolation and
linear algebra problems. The results can be used separately. Each
section specifies its own notation. We describe the distinctions
between the problems because some apparently small changes in the
data alter the answers.

**Divisors.**
Theorem [2.1](web/02-shifts.md#thm-shifts) treats arbitrary distinct integer shifts of
one variable. It keeps fixed divisibility constraints while approximating
each prescribed positive limiting ratio. The proof uses two rational
quadratic polynomials with a common integral value, followed by one
Pell orbit. Corollary [2.6](web/02-shifts.md#sh-allocation) applies the construction to
coprime parts of denominators of multiples on two families of elliptic
curves with complex multiplication.

**Two interpolation questions.**
Theorem [3.2](web/03-normal.md#thm-normal) asks for arbitrary local data, including
normal directions in projective space. Its boundary test uses a
divisor class on an elliptic curve. Theorem [4.1](web/04-fibres.md#thm-fibres) instead
prescribes labels on a curve and varies the pole bound at a rational
point. Keeping the full fibre scheme permits a calculation at the
poles alone. On the projective line this gives all attainable
polynomial degrees from one truncated quotient.

**Periods.**
Eventual polynomial vertex lists for fixed data are known
[[12](web/07-gaps.md#ref-shen), [5](web/07-gaps.md#ref-bgw)]. Theorem [5.1](web/05-period.md#thm-period) makes the period uniform
over the right-hand sides and proves minimality via actual vertices.
It gives an evaluation formula when the right-hand degree bound is at
least the matrix degree. Proposition [5.7](web/05-period.md#pr-algorithm) treats every
degree bound. The starting parameter may depend on the right-hand
side.

**Shared inverses and tensor products.**
A different constraint occurs when several incoming maps must be
read by one left inverse. Theorem [6.1](web/06-channels.md#thm-channels) gives a pair
of semidefinite tests and constructs a minimizer even at a singular
limit. Corollary [6.2](web/06-channels.md#ch-mixed) gives a rank bound for subspaces paired
by the same index. A two-step example separates finite-time optimization
from optimization of the spectral radius.

**Return to reciprocal sums.**
Section [7](web/07-gaps.md#sec-gap) uses the power of $`B`$ from
Section [4](web/04-fibres.md#sec-fibres) to transfer small gap numerators between
integer rows. It applies Section [5](web/05-period.md#sec-period) to a polynomial
row. The conclusions concern the stated structured families.
They imply no general linear-exponent bound for reciprocal subsums.

---

[Contents](Manuscript.md#contents) · [PDF](Manuscript.pdf) · [LaTeX](Manuscript.tex) · [中文导读](中文导读.md) · [Section 2 →](web/02-shifts.md)
