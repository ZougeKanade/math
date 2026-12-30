# Five results on divisibility, interpolation and linear optimization

ZougeKanade · Zouge Mathematics 004 · Revision 1 · 30 December 2026

[中文导读](中文导读.md) · [Download the reading package](https://github.com/ZougeKanade/math/releases/download/v1.3.0/004-v1.3.0.zip) · [LaTeX source](Manuscript.tex) · [Review and reproducibility](Evidence.md) · [Checksums](SHA256SUMS)

**Reading guide.** For the link with [Erdős problem 312](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217), start with [Proposition 7.1](#gap-transfer). It transports representations of a small positive gap numerator between two structured rows of denominators. The actual gaps in the example differ. The general exponent in the problem remains open.

The full text follows below. For offline reading, extract the ZIP and open `Manuscript.html` in a browser with MathML support. The [standalone TeX file](Manuscript.tex) is authoritative. [examples.py](examples.py) and [additional.py](additional.py) reproduce the [recorded tests](results.txt).

**Suggested citation.** ZougeKanade. *Five results on divisibility, interpolation and linear optimization*. Zouge Mathematics 004, revision 1, 30 December 2026. [Repository release v1.3.0](https://github.com/ZougeKanade/math/releases/tag/v1.3.0).

© 2026 ZougeKanade to the extent applicable. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers the original text and [Apache 2.0](Apache-2.0.txt) covers the original code. Third-party rights are unchanged.

---

### Abstract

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

- [1. Introduction](#sec-intro)
- [2. Divisors near the square root at seven shifts](#sec-shifts)
- [3. Ambient interpolation along an elliptic normal curve](#sec-normal)
- [4. Interpolation on complete fibres of a curve](#sec-fibres)
- [5. Least common periods of parametric integer hulls](#sec-period)
- [6. One left inverse for several incoming maps](#sec-channels)
- [7. An application to gaps below one](#sec-gap)
- [References](#refs)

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
Theorem [2.1](#thm-shifts) treats arbitrary distinct integer shifts of
one variable. It keeps fixed divisibility constraints while approximating
each prescribed positive limiting ratio. The proof uses two rational
quadratic polynomials with a common integral value, followed by one
Pell orbit. Corollary [2.6](#sh-allocation) applies the construction to
coprime parts of denominators of multiples on two families of elliptic
curves with complex multiplication.

**Two interpolation questions.**
Theorem [3.2](#thm-normal) asks for arbitrary local data, including
normal directions in projective space. Its boundary test uses a
divisor class on an elliptic curve. Theorem [4.1](#thm-fibres) instead
prescribes labels on a curve and varies the pole bound at a rational
point. Keeping the full fibre scheme permits a calculation at the
poles alone. On the projective line this gives all attainable
polynomial degrees from one truncated quotient.

**Periods.**
Eventual polynomial vertex lists for fixed data are known
[[12](#ref-Shen), [5](#ref-BGW)]. Theorem [5.1](#thm-period) makes the period uniform
over the right-hand sides and proves minimality via actual vertices.
It gives an evaluation formula when the right-hand degree bound is at
least the matrix degree. Proposition [5.7](#pr-algorithm) treats every
degree bound. The starting parameter may depend on the right-hand
side.

**Shared inverses and tensor products.**
A different constraint occurs when several incoming maps must be
read by one left inverse. Theorem [6.1](#thm-channels) gives a pair
of semidefinite tests and constructs a minimizer even at a singular
limit. Corollary [6.2](#ch-mixed) gives a rank bound for subspaces paired
by the same index. A two-step example separates finite-time optimization
from optimization of the spectral radius.

**Return to reciprocal sums.**
Section [7](#sec-gap) uses the power of $`B`$ from
Section [4](#sec-fibres) to transfer small gap numerators between
integer rows. It applies Section [5](#sec-period) to a polynomial
row. The conclusions concern the stated structured families.
They imply no general linear-exponent bound for reciprocal subsums.

<a name="sec-shifts"></a>

## 2. Divisors near the square root at seven shifts

Let $`B`$ be a rational point of infinite order on an elliptic curve.
To make $`[k]B`$ reduce to prescribed points $`[a_i]B`$ at disjoint
sets of good primes, one can select factors of the denominators of
$`[k-a_i]B`$.  A divisor $`h_i`$ of $`k-a_i`$ supplies such primes
through the denominator of $`[h_i]B`$.  Since the canonical height of
this point grows quadratically in $`h_i`$, divisors on the scale of
$`\sqrt{k}`$ are useful for prescribing logarithmic sizes linear in
$`k`$.  We prescribe the ratios $`h_i^2/k`$ to arbitrary accuracy
while retaining divisibility conditions on the $`h_i`$.
For a related problem concerning the degrees of factors after polynomial
composition, see [[4](#ref-Bober)].

<a name="thm-shifts"></a>

**Theorem 2.1.** Let $`1\le r\le 7`$, let $`a_1,\ldots,a_r`$ be distinct integers, and
let $`L_1,\ldots,L_r`$ be positive integers.  The condition

<a name="sh-compatibility"></a>

**(2.1)**

```math
\gcd(L_i,L_l)\mid a_i-a_l \qquad (i\ne l)
```

is necessary and sufficient for the following assertion.
For every $`\lambda_1,\ldots,\lambda_r>0`$ and $`\epsilon>0`$, there
are constants $`\lambda_i'>0`$ with
$`\lvert\lambda_i'-\lambda_i\rvert<\epsilon`$, a strictly increasing
sequence of positive integers $`k_j`$, and positive integers $`h_{ij}`$
such that, simultaneously for all $`i`$,

<a name="sh-balance"></a>

**(2.2)**

```math
L_i\mid h_{ij}\mid k_j-a_i,\qquad
  h_{ij}^{\,2}=\lambda_i' k_j+O(\sqrt{k_j}).
```

In particular, $`\gcd(h_{ij},h_{lj})\mid a_i-a_l`$ for $`i\ne l`$.

The implicit constants may depend on the chosen approximation.
The construction uses two quadratic polynomials evaluated along one
Pell orbit.  We make no claim about a common polynomial parametrization
for seven shifts or about eight arbitrary shifts.

<a name="sh-example"></a>

**Example 2.2.** Write $`x+y\sqrt{2}=(3+2\sqrt{2})^j`$ and $`k=x^2=1+2y^2`$.
For the shifts $`1,4,9,16,3,19,33`$, take the divisors

```math
x-1,\quad x-2,\quad x-3,\quad x-4,\quad y-1,\quad y-3,\quad y-4
```

for $`j\ge 2`$.  The limiting ratios are $`1`$ at the first four shifts
and $`1/2`$ at the other three.  Since $`x`$ is odd and $`y`$ is even,
one may take $`L_i=2`$ at $`1,9,33`$ and $`L_i=1`$ elsewhere.
At $`j=2`$ we have $`k=289`$, and the divisors and complementary factors
are respectively

```math
(16,15,14,13,11,9,8)\quad\text{and}\quad(18,19,20,21,26,30,32).
```

### 2.1. Four shifts on a quadratic polynomial

The first step selects four shifts.  A second use of the same
construction will accommodate three other shifts and a large auxiliary
integer.  We use the standard formal group and local point groups of an
elliptic curve [[13](#ref-SilvermanAEC), Chs. IV and VII].

<a name="sh-four"></a>

**Lemma 2.3.** Let $`b_0<b_1<b_2<b_3`$ be integers, and let $`g>0`$ be an integer
dividing their differences.  Write $`a,b,c`$ for the three positive
differences from $`b_0`$, in increasing order, divided by $`g`$.
On the curve

```math
E_0\colon y^2=(x+bc)(x+ca)(x+ab)
```

put $`P=(0,abc)`$.  The point $`P`$ has infinite order if $`a+b+c`$
is odd.  For fixed $`0<a<b`$, it also has infinite order for every
sufficiently large integer $`c`$.

Whenever $`P`$ has infinite order, there are rational numbers
$`C,D,t_0,\ldots,t_3`$ satisfying

<a name="sh-squares"></a>

**(2.3)**

```math
b_i=C+D t_i^2,\qquad D=b_0-C>0,\qquad t_i>0,\qquad t_0=1,
```

where $`C`$ may be chosen in any prescribed nonempty open interval in
$`(-\infty,b_0)`$.  One may simultaneously require $`1/D`$ to be
arbitrarily small at a prescribed finite set of finite places and
$`D/D_*`$ to be a nonsquare in $`\mathbb Q`$ for one given
$`D_*\in\mathbb Q_{>0}`$.

*Proof.* The roots of the cubic are distinct.  On this integral model a rational
point with nonintegral $`x`$-coordinate has infinite order.  Indeed,
at a prime $`p`$ with $`v_p(x)<0`$ the parameter $`z=-x/y`$ at the
identity has $`v_p(z)=-v_p(x)/2>0`$.  In this formal group negation
sends $`z`$ to $`-z`$, so the multiplication series is odd and
$`[p](z)=pz+z^3 H(z)`$ with $`H\in\mathbb Z_p[[z]]`$.
Thus $`v_p([p](z))=v_p(z)+1`$, including when $`p=2`$.
Iteration gives infinitely many distinct points.

The tangent at $`P`$ gives

```math
x(2P)=\frac{(a+b+c)^2}{4}-(ab+bc+ca),
```

which proves the parity assertion.  For the other assertion put
$`d=c-a-b>0`$ and $`w=x+ab`$.  Then $`w(2P)=d^2/4`$.
On $`y^2=w(w+A)(w+B)`$, doubling replaces $`w`$ by
$`(w^2-AB)^2/(4w(w+A)(w+B))`$.
Taking $`A=b(d+b)`$ and $`B=a(d+a)`$ gives

```math
w(4P)=
  \frac{16\bigl(d^4/16-ab(d+a)(d+b)\bigr)^2}
       {d^2(d+2a)^2(d+2b)^2}.
```

This rational function has a pole at $`d=0`$.  Polynomial division
over $`\mathbb Q`$ therefore gives a polynomial with fixed coefficient
denominator and a nonzero proper fraction tending to zero.  At all
sufficiently large integers the latter is nonzero and smaller in
absolute value than the reciprocal of that denominator.  Hence
$`w(4P)`$ is nonintegral.

Now take $`Q=(2m+1)P`$ with $`m\ge 1`$ and put $`u=x(Q)/(abc)`$.
For any root $`e`$ of the cubic, the product of the three values
of $`x-e`$ on the intersections with a nonvertical line, counted with
multiplicity, is the square of the ordinate of that line at $`e`$.
This follows by subtracting the square of the line equation from the
monic cubic.  Apply it first to the tangent at $`mP`$, then to the line
through $`2mP`$ and $`P`$.  Since no nonzero multiple of $`P`$ is a
point of order two, $`(x(Q)-e)/(x(P)-e)`$ is a rational square.
The three ratios are $`1+au,1+bu,1+cu`$.
For $`u>0`$ their positive square roots give [(2.3)](#sh-squares) with
$`D=g/u`$ and $`C=b_0-D`$.

At the specified finite places take $`2mP`$ sufficiently close to the
identity.  This makes $`u`$ arbitrarily small there.  These requirements
hold for all multiples $`m`$ of some positive integer, since each
$`E_0(\mathbb Q_p)`$ is compact with arbitrarily small open subgroups.
For the square class, choose a further odd prime $`p`$ of good reduction
at which $`abc,g,D_*`$ are units.  Take one such multiple $`m_0>0`$
with $`R=2m_0P`$ sufficiently near the identity at $`p`$.
Replacing $`m_0`$ by $`pm_0`$ if necessary makes $`v_p(z(R))`$ odd,
by the multiplication formula above.  The expansion of $`x(P+R)`$
in $`z(R)`$ has constant term zero and linear coefficient $`2y(P)`$,
a unit, by the invariant differential $`dx/(2y)`$.
Consequently $`v_p(u)`$ is odd and $`D/D_*`$ is a nonsquare.
All the finite conditions persist on a sufficiently fine arithmetic
progression of $`m`$ through this choice.

Finally $`P`$ lies on the identity component of $`E_0(\mathbb R)`$,
as do all points with positive $`x`$-coordinate.  This component is
a circle group, being a compact connected one-dimensional Lie group.
On every such progression the points $`(2m+1)P`$ are dense in it,
since the step is a point of infinite order.  Indeed, positive
multiples of an irrational rotation include nonzero rotations
arbitrarily close to zero by the pigeonhole principle, and iterating
each of these gives a net with arbitrarily small gaps.
Thus $`u`$ can be chosen in any open subinterval of $`(0,\infty)`$,
giving the required freedom in $`C`$.

 □

### 2.2. Choosing a common integral value

We record the freedom to avoid finitely many constants.  It will allow
a common subsequence for several local height estimates.

<a name="sh-base"></a>

**Lemma 2.4.** Suppose that $`r=7`$ and [(2.1)](#sh-compatibility) holds.
For each $`i`$ fix an open interval $`I_i\subset(0,\infty)`$ of
positive length.  There is a partition into groups of four and three,
with group index $`\nu(i)\in\{1,2\}`$, and there are two polynomials
$`F_\nu(Z)=C_\nu+D_\nu Z^2`$ over $`\mathbb Q`$ with
$`D_\nu>0`$ and $`D_2/D_1`$ a nonsquare.  There are positive rational
numbers $`X_0,Y_0,t_i`$ and positive integers $`k_0,\ell_i`$ such that

<a name="sh-anchor"></a>

<a name="sh-fit"></a>

**(2.4)** **(2.5)**

```math
\begin{aligned}k_0&=F_1(X_0)=F_2(Y_0)>\max_i a_i,\qquad
 a_i=F_{\nu(i)}(t_i), \\
 L_i&\mid\ell_i\mid k_0-a_i,\qquad
 \frac{\ell_i}{\sqrt{k_0-C_{\nu(i)}}-\sqrt{a_i-C_{\nu(i)}}}
 \in I_i.\end{aligned}
```

Writing $`Z_{i0}=X_0`$ or $`Y_0`$ according to the group, each of

<a name="sh-constants"></a>

**(2.6)**

```math
c_0=\frac{C_1+C_2}{2},\qquad
 c_i=-\frac{\ell_i t_i}{Z_{i0}-t_i}\quad(1\le i\le 7)
```

can be required to avoid its own prescribed finite subset of $`\mathbb Q`$.

*Proof.* Translate all seven integers by their minimum and divide by the
positive gcd $`g`$ of their differences.  Both parities occur.
Choose three of one parity and one of the other for the first group.
On subtracting the minimum of these four normalized integers their
sum is still odd.  Thus Lemma [2.3](#sh-four) applies with this $`g`$
to the original four shifts.

We will use two consequences of the irrationality of $`\log p/\log q`$
for distinct primes $`p,q`$.  The ratios $`p^u/q^v`$, $`u,v\ge 0`$
integers, meet any open interval in $`(0,\infty)`$ infinitely often.
Indeed, the residues of $`u\log p`$ modulo $`\log q`$ are dense even
after discarding a finite initial segment, so one can subtract a
nonnegative multiple of $`\log q`$ to hit the desired logarithmic
interval.  Also, for fixed $`L>0`$ and any such interval $`I`$,

```math
Lp^u q^v/B\in I
```

is possible for every sufficiently large real $`B`$.  Choose finitely
many $`u\ge 0`$ whose residues have gaps smaller than the length of a
bounded open subinterval of $`\log I`$.  Some residue then meets its
translate by $`\log(B/L)`$, and the required multiple $`v\log q`$
is nonnegative for large $`B`$.

*Fixing the divisors in the second group.*
For each shift in this group choose two distinct primes $`p_i,q_i`$
avoiding all $`L_l`$, with all six primes distinct.  Fix $`B>0`$
sufficiently large and choose
$`\ell_i=L_i p_i^{u_i}q_i^{v_i}`$ with $`\ell_i/B\in I_i`$.
Replacing $`L_i`$ by $`\ell_i`$ in this group preserves
[(2.1)](#sh-compatibility).  Let $`M`$ be the least common multiple of
the resulting seven moduli.  The generalized Chinese remainder theorem
gives an integer $`k_*`$ congruent to each shift modulo its modulus.

*Fixing the first polynomial.*
Write $`b_0`$ for the smallest shift in the first group.
By Lemma [2.3](#sh-four) take $`F_1`$ representing these four shifts,
with $`C_1<\min_i a_i`$ and $`1/(4D_1)=m/n`$ in lowest terms
such that $`M\mid m`$.  This last condition follows by taking
$`1/D_1`$ sufficiently small at every prime dividing $`M`$, including
the factor $`4`$ at $`2`$.  Since $`\gcd(n,M)=1`$, there are arbitrarily
large integers $`z\equiv k_*\pmod M`$ with $`z\equiv b_0\pmod n`$.
For

```math
w=1+\frac{z-b_0}{2D_1},\qquad
 F_1(w)=z+\frac{m}{n}(z-b_0)^2
```

the value $`F_1(w)`$ is integral and congruent to $`k_*`$ modulo $`M`$.
Fix such a $`w`$ larger than the four $`t_i`$.

For each first-group shift put $`s_i=L_i/(w-t_i)`$ and factor

```math
\begin{aligned}
  F_1(w+Hn')-a_i&=f_i(n')g_i(n'),\\
  f_i(n')&=s_i(w+Hn'-t_i),\qquad
  g_i(n')=\frac{D_1}{s_i}(w+Hn'+t_i).
 \end{aligned}
```

The constant coefficients are $`L_i`$ and $`(F_1(w)-a_i)/L_i`$.
Let $`d_0`$ be a positive common denominator of all the numbers
$`s_i,D_1/s_i`$ in the first group. Set $`H=M d_0`$. Then

```math
Hs_i,\ HD_1/s_i\in M\mathbb Z,\qquad
 f_i\in L_i\mathbb Z[n'],\qquad g_i\in\mathbb Z[n'],
```

since $`L_i\mid M`$. Reducing the product of the two linear
polynomials modulo $`M`$ gives
$`F_1(w+Hn')\equiv F_1(w)\equiv k_*\pmod M`$ for every integer $`n'`$.

For each $`i`$ in this group choose two new distinct primes $`p_i,q_i`$,
all different, avoiding $`M`$ and the nonzero slopes of both linear
polynomials.  Choose $`R_i=p_i^{u_i}/q_i^{v_i}`$ with
$`R_i s_i/\sqrt{D_1}\in I_i`$.  The infinitely many choices also let
us keep $`-R_i s_i t_i`$ outside the prescribed finite set for $`c_i`$.
The congruences

```math
g_i(n')\equiv 0\pmod{p_i^{u_i}},\qquad
      f_i(n')\equiv 0\pmod{q_i^{v_i}}
```

are linear with invertible slopes and admit a common progression of
solutions by the Chinese remainder theorem.  For arbitrarily large
positive $`n'`$ in that progression put

```math
X_0=w+Hn',\qquad k_0=F_1(X_0),\qquad
     \ell_i=R_i f_i(n') \quad(\nu(i)=1).
```

Both $`\ell_i`$ and $`g_i(n')/R_i`$ are integers, and $`L_i\mid\ell_i`$
since $`q_i\nmid L_i`$.  The ratio in [(2.5)](#sh-fit) is exactly
$`R_i s_i/\sqrt{D_1}`$ and $`c_i=-R_i s_i t_i`$.
The second-group divisibilities still hold by the choice of $`M`$.

*Choosing the second polynomial last.*
Keep $`B`$ and the second-group $`\ell_i`$ fixed.  At
$`C=-k_0^2/(4B^2)`$ we have, for each second-group shift,

```math
\sqrt{k_0-C}-\sqrt{a_i-C}
  =\frac{k_0-a_i}{\sqrt{k_0-C}+\sqrt{a_i-C}}\longrightarrow B
   \qquad(k_0\longrightarrow\infty).
```

Choose $`n'`$ in the preceding progression sufficiently large and
fix $`k_0=F_1(w+Hn')`$ so that [(2.5)](#sh-fit)
holds for this group throughout an open interval of $`C`$ around
that value, below $`C_1`$.  We also require that the three fixed
shifts together with $`k_0`$ satisfy the large-$`c`$ assertion of
Lemma [2.3](#sh-four) with $`g=1`$.  For a representation by the second
polynomial the ratio $`t_i/Y_0`$ must equal
$`\sqrt{(a_i-C)/(k_0-C)}`$, which is strictly monotone in $`C`$.
Thus $`-\ell_i(t_i/Y_0)/(1-t_i/Y_0)`$ and $`(C_1+C)/2`$ each
exclude only finitely many values of $`C`$ under the restrictions
in [(2.6)](#sh-constants).  Apply Lemma [2.3](#sh-four) on a remaining
open subinterval with $`D_*=D_1`$.  This supplies $`C_2,D_2,Y_0`$
and the remaining $`t_i`$, with $`D_2/D_1`$ a nonsquare.

 □

### 2.3. The Pell orbit and simultaneous avoidance

*Proof of Theorem [2.1](#thm-shifts).*

Necessity and the assertion about common divisors follow by subtracting
two shifts.  For sufficiency, pad the list to seven distinct shifts
with new moduli $`1`$ if necessary.  For each $`i`$ take an open
interval $`I_i`$ about $`\sqrt{\lambda_i}`$ in which
$`\lvert x^2-\lambda_i\rvert<\epsilon`$.  Use Lemma [2.4](#sh-base)
and write $`D_2/D_1=d/s^2`$ with $`d,s`$ positive integers and
$`d`$ nonsquare.

Choose a unit $`\eta>1`$ of norm one in $`\mathbb Z[\sqrt d]`$.
For completeness, the pigeonhole principle applied to the fractional
parts of $`n\sqrt d`$, $`0\le n\le H`$, gives infinitely many positive
integer pairs $`x,y`$ with $`\lvert x-y\sqrt d\rvert<1/y`$ as
$`H\to\infty`$.  Their nonzero integer norms $`x^2-dy^2`$ are bounded.
Choose two distinct pairs with the same norm $`b`$ and the same
residues modulo $`\lvert b\rvert`$.  Dividing the larger $`x+y\sqrt d`$
by the smaller gives the required unit, since multiplication by the
conjugate of the denominator makes both numerator coefficients
divisible by $`b`$.

For an integer $`N>0`$ to be fixed, define

<a name="sh-orbit"></a>

**(2.7)**

```math
X_j+\frac{Y_j}{s}\sqrt d
  =A\eta^{Nj},\qquad A=X_0+\frac{Y_0}{s}\sqrt d,\qquad
 k_j=F_1(X_j)=F_2(Y_j).
```

The equality follows from $`D_1 A\overline A=C_2-C_1`$ and invariance
of the norm.  Both coordinates increase to infinity, since both
coefficients of $`\eta`$ are positive and its rational coefficient
exceeds $`1`$.  Let $`Z_{ij}=X_j`$ in the first group and $`Z_{ij}=Y_j`$
in the second.  Define

<a name="sh-factors"></a>

**(2.8)**

```math
h_{ij}=\ell_i\frac{Z_{ij}-t_i}{Z_{i0}-t_i},\qquad
 g_{ij}=\frac{k_0-a_i}{\ell_i}\frac{Z_{ij}+t_i}{Z_{i0}+t_i}.
```

They are positive, their product is $`k_j-a_i`$, and their initial
values are integers with $`L_i\mid h_{i0}`$.

To preserve these conditions, choose an integer $`T>0`$ clearing the
two coefficients of $`A`$ and all slopes in [(2.8)](#sh-factors).
Let $`M`$ be any positive multiple of all $`L_i`$.  In the finite ring
$`\mathbb Z[\sqrt d]/(T^2M)`$ the image of $`\eta`$ is a unit, so
choose $`N>0`$ with $`\eta^N\equiv 1\pmod{T^2M}`$.
Then $`X_j-X_0`$ and $`(Y_j-Y_0)/s`$ belong to $`TM\mathbb Z`$,
and both factors in [(2.8)](#sh-factors) differ from their initial
values by multiples of $`M`$.  This proves all integrality and
divisibility requirements, including $`k_j\in\mathbb Z`$.
Finally, with $`\nu=\nu(i)`$,

```math
h_{ij}=r_i\bigl(\sqrt{k_j-C_\nu}-\sqrt{a_i-C_\nu}\bigr),\qquad
  r_i=\frac{\ell_i}{\sqrt{k_0-C_\nu}-\sqrt{a_i-C_\nu}}\in I_i.
```

Squaring gives [(2.2)](#sh-balance) with $`\lambda_i'=r_i^2`$.

 □

<a name="sh-avoid"></a>

**Proposition 2.5.** In Theorem [2.1](#thm-shifts) one can impose finitely many further
requirements of the following form.  In a compact metrizable abelian
group let $`P`$ have infinite order, let $`W`$ be any point, and let
$`\mathcal T`$ be a finite set.  Choose $`f_j`$ to be $`k_j`$,
$`h_{ij}`$ or $`h_{ij}/L_i`$.  Then $`W+[f_j]P`$ stays a positive
distance from $`\mathcal T`$ along a common infinite subsequence.
The group and all the data may vary among the requirements.

*Proof.* Put $`\rho=\eta^N`$.  By [(2.7)](#sh-orbit) and [(2.8)](#sh-factors),
each sequence has the form

```math
f_j=A'\rho^{ej}+B'\rho^{-ej}+c,\qquad e\in\{1,2\}.
```

For $`k_j`$ the constant is $`C_1+D_1 A\overline A/2=c_0`$.
For $`h_{ij}`$ and $`h_{ij}/L_i`$ it is $`c_i`$ and $`c_i/L_i`$,
respectively, with the notation of [(2.6)](#sh-constants).
For every $`V\in\mathcal T`$ exclude those $`c\in\mathbb Q`$ for which

<a name="sh-exclude"></a>

**(2.9)**

```math
[m](V-W)=[mc]P
 \quad\text{for some }m\in\mathbb Z\setminus\{0\},\quad mc\in\mathbb Z.
```

At most one rational $`c`$ is excluded per target, by cross
multiplication and the infinite order of $`P`$. Fix the entire family
of requirements before choosing the orbit. For $`f_j=h_{ij}/L_i`$
an excluded $`c`$ rules out $`L_i c`$ for $`c_i`$. The union of the
resulting finite restrictions is allowed by Lemma [2.4](#sh-base).

If the total number of targets is $`t`$, take the shifts
$`u=0,1,\ldots,2t`$ of $`j`$.  By compactness there is
a common subsequence on which all $`W+[f_{j+u}]P`$ converge.
If three shifts $`u_1,u_2,u_3`$ give the same forbidden limit $`V`$
for one requirement, take an integer relation
$`\sum_{l=1}^3 n_l\rho^{eu_l}=0`$ with coefficients not all zero.
Such a relation exists in the quadratic field, and conjugation gives
the relation with negative exponents.  We have $`m=\sum_l n_l\ne 0`$,
since the three columns with entries $`x_l,1,x_l^{-1}`$ for
$`x_l=\rho^{eu_l}`$ are independent by the Vandermonde determinant.
Now $`\sum_l n_l f_{j+u_l}=mc\in\mathbb Z`$.  Passing to the limit in
the group gives [(2.9)](#sh-exclude), a contradiction.  Each target
therefore rules out at most two shifts.  One shift avoids every target,
and deleting a finite initial segment gives the stated separation.

 □

### 2.4. Allocating elliptic denominators

We give one application in which a single shift can serve any fixed
finite number of requests.  We use the ideal indices and local
annihilators of elliptic divisibility sequences with complex
multiplication. For the rank of apparition as an annihilator ideal
see [[14](#ref-Streng), Section 3]. The selection below fixes the
ideals and varies the point.  The local reduction and canonical height
facts used here are standard [[13](#ref-SilvermanAEC), Chs. VII and VIII].

Let $`E/\mathbb Q`$ have one of the integral equations

```math
y^2=x^3+b\quad\text{or}\quad y^2=x^3+bx,\qquad b\in\mathbb Z\setminus\{0\}.
```

Take $`\theta`$ to be a primitive cube root of unity in the first case
and $`\sqrt{-1}`$ in the second.  Write
$`K=\mathbb Q(\theta)`$, $`\mathcal O=\mathbb Z[\theta]`$ and
$`F_m=K\mathbb Q(E[m])`$.  For a rational point $`V\ne O`$ let
$`D(V)`$ be the positive square root of the reduced denominator of
$`x(V)`$.  This is an integer by the equation of $`E`$.  Normalize
the canonical height by $`h(x(V))=2\widehat h(V)+O_E(1)`$, with $`h`$
the absolute logarithmic height.

<a name="sh-allocation"></a>

**Corollary 2.6.** Fix $`B\in E(\mathbb Q)`$ of infinite order and $`1\le r\le 7`$ distinct
integer shifts $`a_i`$.  For each $`i`$ let $`m_i>0`$ be an integer
with $`\gcd(m_i,m_l)\mid a_i-a_l`$ for all $`i\ne l`$, and prescribe a
finite nonempty list of positive real numbers $`\xi_{i,t}`$.
For every $`\epsilon>0`$ and every finite set of rational primes,
there exist positive constants $`\xi'_{i,t}`$ with
$`\lvert\xi'_{i,t}-\xi_{i,t}\rvert<\epsilon`$ and a sequence of
integers $`k\to\infty`$ with pairwise coprime positive integers
$`M_{i,t}=M_{i,t}(k)`$ over all pairs $`(i,t)`$ such that

```math
M_{i,t}\mid D([k-a_i]B),\qquad
  \log M_{i,t}=2k\xi'_{i,t}+O(\sqrt k).
```

Every prime $`p\mid M_{i,t}`$ avoids the given set and admits an
embedding $`F_{m_i}\hookrightarrow\mathbb Q_p`$.

*Proof.* The action of $`\theta`$ is $`(x,y)\mapsto(\theta x,y)`$ in the
first case and $`(x,y)\mapsto(-x,\theta y)`$ in the second.
These automorphisms satisfy the corresponding cyclotomic relations,
by the horizontal chord law in the first case and by squaring in the
second.  Write $`[\beta]`$ for the resulting action of
$`\beta\in\mathcal O`$, and $`\mathrm N`$ for the absolute norm.
Both rings are Euclidean for this norm, as rounding the two coordinates
in the basis $`1,\theta`$ gives an error of norm at most $`3/4`$.
There are infinitely many split primes.  Indeed, evaluate
$`X^2+X+1`$ or $`X^2+1`$ at positive multiples of $`6`$ and of any
primes to be avoided.  A prime divisor of the value is new and the
corresponding polynomial has two distinct roots modulo that prime.

*Choice of ideals.*
For each $`i`$ choose $`J_i\ge 1`$ split primes, all distinct across
the groups and prime to every $`m_l`$.  Their number will determine
the precision of the allocation.  Suppress $`i`$ temporarily and write

```math
\begin{gathered}
  q_u=\pi_u\overline{\pi}_u,\qquad
  Q=\prod_{u=1}^J q_u,\qquad L=mQ,\\
  \alpha=m\prod_{u=1}^J\pi_{u,\sigma_u},
  \qquad (\pi_{u,0},\pi_{u,1})=(\pi_u,\overline{\pi}_u).
 \end{gathered}
```

Use one binary string $`\sigma`$ from each complementary pair.
The resulting $`n=2^{J-1}`$ ideals $`(\alpha)`$ are distinct, none
is invariant under conjugation, and no two are conjugate.
The moduli $`L_i`$ satisfy [(2.1)](#sh-compatibility).
Apply Theorem [2.1](#thm-shifts) for these moduli, with ratios to be
specified below, and abbreviate $`h_{ij}`$ to $`h_i`$ and $`k_j`$ to
$`k`$.  Put $`U=[h_i/L_i]B`$ for the current group.

Enlarge the excluded set $`S`$ to contain $`2,3`$, the primes of bad
reduction of the displayed model, all prime divisors of the $`L_i`$,
and the prime divisors of all $`D([a_i-a_l]B)`$ for $`i\ne l`$.
At a place $`\mathfrak p`$ of $`K`$ above $`p\notin S`$, let

```math
\mathfrak a_{\mathfrak p}
   =\{\beta\in\mathcal O\mid [\beta]\widetilde U=O\},\qquad
 d_{\mathfrak p}(V)=\max\{0,-v_{\mathfrak p}(x(V))/2\},
```

where the tilde denotes reduction and the valuation is normalized
to have value group $`\mathbb Z`$.  Keep the places with
$`\mathfrak a_{\mathfrak p}=(\alpha)`$ and form

```math
M_\sigma=\prod_{\mathfrak p\ \mathrm{kept}}
                          p^{d_{\mathfrak p}([\alpha]U)}.
```

Since $`U`$ is rational, conjugation carries its annihilator at a place
to the conjugate ideal at the conjugate place.  Thus inert primes
cannot occur, and at a split prime at most one of the two places can
be used across the chosen strings in this group. The local parameter order
$`d_{\mathfrak p}`$ of a point reducing to $`O`$ cannot decrease under
an integral endomorphism.  Since $`\alpha\mid L`$ in $`\mathcal O`$
and $`h_i\mid k-a_i`$, we have $`M_\sigma\mid D([k-a_i]B)`$.
Two groups sharing a prime would force $`[a_i-a_l]B`$ to reduce to
$`O`$, contrary to the choice of $`S`$.

At every kept place, the module generated by $`\widetilde U`$ is
isomorphic to $`\mathcal O/(\alpha)`$ inside $`E(\mathbb F_p)`$.
Multiplication by $`\alpha/m`$ identifies
$`\mathcal O/(m)`$ with the submodule $`(\alpha/m)\mathcal O/(\alpha)`$.
This gives $`m^2`$ elements killed by $`m`$, hence all the
$`m`$-torsion. As $`p\nmid m`$,
the multiplication-by-$`m`$ map is étale there, so all these points
lift uniquely to $`m`$-torsion over $`\mathbb Q_p`$ by Hensel's lemma.
Together with splitting in $`K`$ this gives $`F_m\hookrightarrow\mathbb Q_p`$.

*Size of each factor.*
Let $`\mathcal P_\alpha`$ contain one generator of each distinct prime
ideal dividing $`(\alpha)`$, and let $`S_K`$ consist of the places above
$`S`$ and the archimedean places.  For $`V\in E(K)\setminus\{O\}`$ put
$`\Sigma(V)=\sum_{\mathfrak p\notin S_K}d_{\mathfrak p}(V) \log\mathrm N\mathfrak p`$.
The inclusion–exclusion principle gives

<a name="sh-sieve"></a>

**(2.10)**

```math
\log M_\sigma
   =\sum_{A\subseteq\mathcal P_\alpha}(-1)^{|A|}
       \Sigma\left(\left[\alpha\Big/\prod_{\pi\in A}\pi\right]U\right).
```

Indeed, if $`[\alpha]\widetilde U=O`$, the annihilator strictly
contains $`(\alpha)`$ exactly when some $`\alpha/\pi`$ annihilates
$`\widetilde U`$.  For several such $`\pi`$ the intersection of these
conditions amounts to annihilation by $`\alpha/\prod\pi`$, by taking
the gcd in $`\mathcal O`$. Thus the subsets contributing at this
place are precisely all subsets of the individually removable primes.
Their alternating sum vanishes unless no prime is removable.
The local orders agree, since each
$`[\pi]`$ has invertible linear coefficient on the formal group
outside $`S`$, as follows from $`[\overline\pi][\pi]=[\mathrm N\pi]`$.
The surviving places have norm $`p`$, proving [(2.10)](#sh-sieve) with
multiplicities.

For every $`\beta=\alpha/\prod_{\pi\in A}\pi`$ in these finitely many
sums, $`[\beta]B`$ has infinite order.  Apply
Proposition [2.5](#sh-avoid) with $`f_j=h_{ij}/L_i`$, $`P=[\beta]B`$,
$`W=O`$ and forbidden point $`O`$ in each compact group $`E(K_v)`$
at the archimedean places and the places above $`S`$. These are fixed
requirements once the ideals and $`S`$ are chosen, before selecting
the orbit. The only forbidden constant is zero, whereas $`c_i/L_i<0`$.
Along the common subsequence all omitted
height contributions are bounded.  As $`[K:\mathbb Q]=2`$, the factor
two in the pole order of $`x`$ cancels the degree in the height formula.
Consequently

```math
\Sigma([\beta]U)=h(x([\beta]U))+O(1)
     =2\,\mathrm N\beta\,(h_i/L_i)^2\widehat h(B)+O(1).
```

Here $`\widehat h([\beta]V)=\mathrm N\beta\,\widehat h(V)`$ follows
by polarizing the height, which is invariant under $`[\theta]`$.
In the cubic case $`1+\theta=-\theta^2`$ gives
$`2\langle V,[\theta]V\rangle=-\widehat h(V)`$, and in the Gaussian
case $`\theta^2=-1`$ gives $`\langle V,[\theta]V\rangle=0`$.
Substitution in [(2.10)](#sh-sieve), using
$`\mathrm N\alpha/L^2=m^2Q/(mQ)^2=1/Q`$,
now gives

```math
\log M_\sigma=\gamma_i h_i^2\widehat h(B)+O(1),\qquad
 \gamma_i=\frac{2}{Q}
    \prod_{\pi\in\mathcal P_\alpha}\left(1-\frac{1}{\mathrm N\pi}\right)>0.
```

The coefficient is independent of the string within the group.

*Allocation.*
Let $`X_i=\sum_t\xi_{i,t}`$.  First choose $`J_i`$ so large that
$`n_i=2^{J_i-1}`$ can be partitioned into positive integers $`b_{i,t}`$
with $`\lvert X_i b_{i,t}/n_i-\xi_{i,t}\rvert<\epsilon/2`$, by rounding
the proportions $`\xi_{i,t}/X_i`$.  After choosing the primes take
$`\lambda_i=2X_i/(n_i\gamma_i\widehat h(B))`$ in
Theorem [2.1](#thm-shifts), with its accuracy small enough that

```math
\xi'_{i,t}=\tfrac12 b_{i,t}\gamma_i\lambda_i'\widehat h(B)
 \quad\text{satisfies}\quad
 \lvert\xi'_{i,t}-X_i b_{i,t}/n_i\rvert<\epsilon/2
```

for every pair.  Multiply disjoint groups of $`b_{i,t}`$ factors
$`M_\sigma`$ to form $`M_{i,t}`$.  Their supports are disjoint by
construction, and [(2.2)](#sh-balance) gives the claimed errors.

 □

<a name="sec-normal"></a>

## 3. Ambient interpolation along an elliptic normal curve

Let $`C`$ be a smooth elliptic curve over an algebraically closed field of
arbitrary characteristic.  A complete linear system $`|H|`$ of degree
$`D\geq 5`$ embeds $`C`$ in $`\mathbb P=\mathbb P^{D-1}`$.
We ask for the least degree in which forms on $`\mathbb P`$ realize
arbitrary local data at points of $`C`$, including coefficients in the
normal directions.  The answer uses the two largest multiplicities, the
total multiplicity, and at most one comparison in $`\operatorname{Pic}^0(C)`$.
There is one further obstruction for cubics in $`\mathbb P^4`$.

For general bounds on the regularity of fat points see
[[11](#ref-NagelTrok)].  A related restriction theorem for thickenings of
elliptic curves with general moduli in characteristic zero appears in
[[2](#ref-BallicoCossidente), Proposition 4.10].
We give a lifting argument using products of quadrics, then apply it
to finite schemes with prescribed multiplicities along $`C`$.
The criterion concerns surjectivity.  It does not compute the rank in
every degree where surjectivity fails.

### 3.1. Local data and the criterion

Write $`\mathcal I=\mathcal I_{C/\mathbb P}`$ and $`r=D-2`$.
At each of finitely many points $`P\in C`$, fix a nonincreasing list
$`m_{P,1}\geq\cdots\geq m_{P,h_P}>0`$ of integers.  In the completed
ambient local ring take parameters $`z,x_1,\ldots,x_r`$ with
$`\mathcal I_P=(x_1,\ldots,x_r)`$, so $`z`$ restricts to a parameter
on $`C`$.  Put $`a_+=\max(a,0)`$.

<a name="nr-local"></a>

**Definition 3.1.** Put $`e_P(t)=\sum_{j=1}^{h_P}(m_{P,j}-t)_+`$.
The scheme $`Y`$ of normalized successive conditions has completed
ideal at $`P`$ given by

<a name="nr-jets"></a>

**(3.1)**

```math
\sum_{\beta} x^\beta f_\beta(z)\in\mathcal I_{Y,P}
 \quad\Longleftrightarrow\quad
 \operatorname{ord}_z f_\beta\geq e_P(|\beta|)\quad\text{for every }\beta .
```

Thus the data prescribe $`f_\beta`$ modulo $`z^{e_P(|\beta|)}`$.
A single entry $`m`$ at $`P`$ gives the ordinary fat point with ideal
$`\mathfrak m_P^m`$.  Several entries at $`P`$ describe successive
centres along the strict transform of $`C`$.  Repeating the same
ordinary jet evaluation would simply duplicate its data.

To see the intrinsic meaning of [(3.1)](#nr-jets), let
$`M_j=\sum_{i=1}^j m_{P,i}`$ and $`M_0=0`$.
After $`j`$ blow-ups the chart following $`C`$ has $`x=z^j u`$.
Removing the factors prescribed at the successive centres requires

```math
\min_\beta\bigl(\operatorname{ord}_z f_\beta+j|\beta|\bigr)\geq M_j
 \qquad(1\leq j\leq h_P).
```

The minimum is invariant under adapted changes of parameters.
With $`z`$ of weight one and each $`x_i`$ of weight $`j`$, the new
curve parameter has weight at least one and the new normal parameters
belong to $`(x)`$, hence have weight at least $`j`$.  Applying the
inverse change gives equality.  The maximum of $`M_j-jt`$ over
$`0\leq j\leq h_P`$ is $`e_P(t)`$.

A sequence of positive multiplicities at successive centres that is
not yet nonincreasing can be normalized by replacing adjacent $`a<b`$ by
$`\lceil(a+b)/2\rceil,\lfloor(a+b)/2\rfloor`$.
Only the intervening prefix sum changes.  After subtraction of $`jt`$
its new value is the rounded-up average of its neighbours, bounded
by their maximum for integral $`t`$.  This preserves the ideal.
The sum of all prefix sums strictly increases and is bounded, so the
process terminates.  The resulting list is determined by the values
$`e_P(t)-e_P(t+1)=\#\{j:m_{P,j}>t\}`$.

List the normalized entries over all points as
$`m_1\geq\cdots\geq m_n`$, writing $`P_i`$ for their supports, with
repetitions.  Set

```math
Z_t=\sum_i(m_i-t)_+P_i,\qquad S_t=\deg Z_t,\qquad S=S_0 .
```

We use additive notation for line bundles and $`\sim`$ for linear
equivalence.  For $`d\geq0`$ write

```math
\mathrm{ev}_d\colon H^0(\mathbb P,\mathcal O_{\mathbb P}(d))
          \longrightarrow H^0(Y,\mathcal O_Y(d)).
```

<a name="thm-normal"></a>

**Theorem 3.2. Full interpolation.** For $`n\geq2`$, the map $`\mathrm{ev}_d`$ is surjective if and only if
all three conditions hold.

1. $`m_1+m_2\leq d+1`$.
2. $`S\leq Dd`$, and if $`S=Dd`$ then $`Z_0\not\sim dH`$.
3. If $`D=5`$ and $`d=3`$, at most six entries equal $`2`$.

In particular, put

```math
d_0=\max\{m_1+m_2-1,\lceil S/D\rceil\}.
```

The least degree is $`d_0`$ if conditions $`2`$ and $`3`$ hold there,
and $`d_0+1`$ otherwise.  For a single entry the least degree is
$`m_1-1`$, and the empty list imposes no conditions.

We record two descriptions of $`Y`$ for a nonempty list.  For $`j\geq1`$ put
$`E_j=\sum_{i:m_i\geq j}P_i`$, viewed as a divisor on $`C`$ and
as a subscheme of $`\mathbb P`$. Each index is counted, so a
point $`P`$ occurs with multiplicity
$`\#\{i:P_i=P,\ m_i\ge j\}`$. Then

<a name="nr-product"></a>

**(3.2)**

```math
\mathcal I_Y=\prod_{j=1}^{m_1}\mathcal I_{E_j/\mathbb P}.
```

Indeed, at $`P`$ the factors are $`(x,z^{c_j})`$, where
$`c_j=\operatorname{mult}_P E_j`$ decreases weakly with $`j`$.
For each monomial of normal degree $`t`$, the least attainable exponent
of $`z`$ is $`\sum_{j>t}c_j=e_P(t)`$, by using normal factors first
where $`c_j`$ is largest.

Next let $`N=N_{C/\mathbb P}`$, and write $`B(L)=B\otimes\mathcal O_C(L)`$
for a vector bundle $`B`$.  The filtration on $`\mathcal O_Y(d)`$ by
powers of $`\mathcal I`$ has graded pieces

<a name="nr-graded"></a>

**(3.3)**

```math
\frac{\mathcal I^t\mathcal O_Y(d)}{\mathcal I^{t+1}\mathcal O_Y(d)}
 \simeq F_t|_{Z_t},\qquad
 F_t=(\operatorname{Sym}^t N^\vee)(dH).
```

In fact, the normal monomials form a local basis of
$`\mathcal I^t/\mathcal I^{t+1}`$, and [(3.1)](#nr-jets) truncates each
coefficient by the same divisor $`Z_t`$.  With
$`R_t=\binom{r+t-1}{t}`$ this gives

```math
\operatorname{length}(Y)=\sum_{t\geq0}R_t S_t
                         =\sum_i\binom{m_i+D-2}{D-1}.
```

The last equality counts ambient monomials of degree less than $`m_i`$
for each entry separately.

### 3.2. Necessary conditions

For distinct $`P_1,P_2`$, the ideal at $`P_j`$ is contained in
$`\mathfrak m_{P_j}^{m_j}`$ for $`j=1,2`$. Restricting to their
secant line therefore gives a quotient of length $`m_1+m_2`$.
If $`P_1=P_2=P`$, use the tangent line at $`P`$. Each $`x_i`$
restricts to order at least two there since its differential annihilates
the tangent direction. Thus every term in
the ideal in [(3.1)](#nr-jets) restricts to order at least

```math
2t+(m_1-t)_++(m_2-t)_+\geq m_1+m_2 .
```

Again the data have a quotient of that length on the line.
Since degree $`d`$ forms on a line have dimension $`d+1`$, this proves
condition $`1`$, hence $`d\geq1`$ when interpolation is possible for
$`n\geq2`$.  The order-zero piece of [(3.3)](#nr-graded)
requires surjectivity from $`H^0(C,dH)`$ onto the data on $`Z_0`$.
Its source has dimension $`Dd`$, and when $`S=Dd`$ the kernel is
nonzero exactly for $`Z_0\sim dH`$.  This proves condition $`2`$.

For the classical cubic exception in characteristic zero see
[[6](#ref-AH)]. We prove the obstruction directly in arbitrary characteristic.
Consider ordered septuples in $`\mathbb P^4`$ for which every five
points span the space. This is a dense open condition. Indeed, send
the first five points to the coordinate points and scale the coordinates
so the sixth is $`(1:\cdots:1)`$. The seventh can then be any
$`(b_0:\cdots:b_4)`$ with nonzero, pairwise distinct coordinates.
These conditions are open by the minor tests and have solutions over
every algebraically closed field.

Put $`a_i=1/b_i`$. The binary quartics
$`q_i(U,V)=\prod_{j\ne i}(U-a_jV)`$ form a basis by evaluation
at the $`(a_i:1)`$. Their map parametrizes a rational normal quartic
through the first five points, the sixth at $`(1:0)`$ and the seventh
at $`(0:1)`$, since $`q_i(0,1)=(\prod_j a_j)b_i`$.
In standard Veronese coordinates on this quartic the matrix
$`(X_{i+j})_{0\le i,j\le2}`$ has rank one along it.
All cofactors vanish there, so its determinant vanishes to order
at least two. The coefficient of $`X_0X_2X_4`$ is one in every
characteristic.

On the locus of distinct septuples, evaluation of cubics at the
seven double points is a map between vector bundles of rank $`35`$.
For every septuple in the dense open set above we have constructed
a nonzero cubic in the kernel. Hence the closed rank-$`\le34`$
locus contains that dense open set and equals the whole distinct
locus. In particular the bound holds for all seven distinct points
on $`C`$.

For the specialization, let $`E`$ be the sum of the seven tautological
graphs on $`C\times C^7`$.  This is a relative effective divisor,
finite flat of degree seven over $`C^7`$ (adding each graph adds a
line bundle on that graph to the filtration of $`\mathcal O_E`$).
The inclusion of $`E`$ in $`\mathbb P^4\times C^7`$ is a regular
embedding of codimension four, since $`C`$ is smooth and $`E`$
is Cartier in $`C\times C^7`$.  Writing $`\mathcal J`$ for its ideal,
we have $`\mathcal J/\mathcal J^2`$ locally free of rank four on
$`E`$.  The exact sequence

```math
0\longrightarrow\mathcal J/\mathcal J^2
 \longrightarrow\mathcal O/\mathcal J^2
 \longrightarrow\mathcal O_E\longrightarrow0
```

gives a finite flat family of length $`35`$. At a point repeated
$`c`$ times the fibre ideal is $`(x_1,x_2,x_3,z^c)^2`$, the ideal
for $`c`$ successive double entries by [(3.2)](#nr-product).
The cubic evaluation target is therefore a vector bundle of rank
$`35`$ on $`C^7`$. The bound holds on its dense open locus of
distinct points and hence on all of $`C^7`$. Adding entries only
increases the truncation exponents, so the enlarged target maps
onto this one. This proves condition $`3`$.

### 3.3. Lifting normal terms by quadrics

Let $`W=H^0(\mathbb P,\mathcal I(2))`$ and $`G=N^\vee(2H)`$.
Set

```math
\nu=\frac{D^2}{D-2},\qquad \mu=2D-\nu=\frac{D(D-4)}{D-2}.
```

These are the slopes of $`N`$ and $`G`$, respectively, where slope
means degree divided by rank.

<a name="nr-lift"></a>

**Proposition 3.3.** If $`t\geq0`$ and $`d\geq2t+1`$, the normal term map

```math
H^0(\mathbb P,\mathcal I^t(d))\longrightarrow H^0(C,F_t)
```

is surjective already on the span of products of $`t`$ members of
$`W`$ with forms of degree $`d-2t`$.  For every effective divisor
$`Z`$ on $`C`$, put $`\alpha=Dd-\nu t-\deg Z`$.  Restriction
$`H^0(C,F_t)\to H^0(Z,F_t|_Z)`$ is surjective if $`\alpha>0`$
and injective if $`\alpha<0`$.  The dimension of its kernel minus
that of its cokernel is $`R_t\alpha`$.

We first describe the bundles needed to pass from fibrewise generation
to global sections.  For any line bundle $`L`$ of degree at least three
on $`C`$, the maps $`\operatorname{Sym}^q H^0(C,L)\to H^0(C,qL)`$
are surjective for $`q\geq1`$.  Indeed $`L`$ separates subschemes of
length two by Riemann–Roch.  In degree three the embedding is a plane
cubic, so quadratic multiplication is an isomorphism by dimension and
the absence of a quadric through the cubic.  For higher degree, induct
using $`L-P`$.  Products then span $`H^0(C,2L-2P)`$, and sections
of $`L`$ of orders zero and one at $`P`$ give products of orders zero
and one to finish the quadratic case.  For $`q\geq3`$, choose two
sections of $`L`$ with no common zero.  Tensoring their evaluation
sequence by $`(q-1)L`$ gives a kernel $`(q-2)L`$ with vanishing
$`H^1`$, which proves the remaining multiplication assertions.

Let $`p_1,p_2`$ be the projections of $`C\times C`$ and $`\Delta`$ the
diagonal.  For $`j=1,2`$ set

```math
K_j=p_{2*}\bigl(p_1^*\mathcal O_C(H)\otimes
                         \mathcal O_{C\times C}(-j\Delta)\bigr).
```

The fibre at $`P`$ is $`H^0(C,H-jP)`$ by base change.  The quotient
of $`H^0(C,H)\otimes\mathcal O_C`$ by $`K_j`$ has a filtration by
the $`j`$ coefficients of the jet, with factors
$`\mathcal O_C(H)\otimes(\Omega_C^1)^{\otimes i}`$, $`0\leq i<j`$.
Thus $`K_j`$ has rank $`D-j`$ and degree $`-jD`$.
The Euler sequence identifies $`K_1`$ with
$`\Omega^1_{\mathbb P}(1)|_C`$, and its map to $`\Omega_C^1(H)`$
takes the linear term along $`C`$.  The conormal sequence therefore gives

```math
K_2=N^\vee(H),\qquad G=K_2(H),
```

which verifies the stated slopes.

The first normal terms of quadrics give an exact sequence

<a name="nr-quadrics"></a>

**(3.4)**

```math
0\longrightarrow M\longrightarrow W\otimes\mathcal O_C
                   \longrightarrow G\longrightarrow0.
```

To check surjectivity at $`P=(1:0:\cdots:0)`$, a quadric in $`W`$
already has zero $`X_0^2`$ coefficient.  Its first normal term vanishes
at $`P`$ precisely when all $`X_0X_i`$ coefficients vanish for $`i>0`$,
since its tangent term along $`C`$ is zero.  This works also in
characteristic two.  Hence the fibre kernel is

<a name="nr-relations"></a>

**(3.5)**

```math
\ker\bigl(\operatorname{Sym}^2H^0(C,H-P)
                      \longrightarrow H^0(C,2H-2P)\bigr).
```

By quadratic multiplication this has dimension $`(D-1)(D-4)/2`$,
whereas $`\dim W=D(D-3)/2`$.  The difference is $`r`$, proving
[(3.4)](#nr-quadrics), and $`M`$ has slope $`-2D/(D-1)`$.
The multiplication kernels in [(3.5)](#nr-relations) form a subbundle
of $`\operatorname{Sym}^2K_1`$ by fibrewise surjectivity.  Inside the
constant bundle of quadrics this subbundle equals $`M`$.

<a name="nr-split"></a>

**Lemma 3.4.** After pullback by multiplication by $`(D-1)(D-2)`$ on $`C`$, each
of $`M`$ and $`G`$ becomes a direct sum of copies of a line bundle.
The line bundles for the two sums may differ.

*Proof.* Choose an origin $`O`$.  Write $`[a]`$ for multiplication by $`a`$
on $`C`$, $`\tau_Q`$ for translation by $`Q`$, and $`\sigma(L)`$
for the point representing $`L-(\deg L)(O)`$ in
$`\operatorname{Pic}^0(C)\simeq C`$.  Thus
$`\sigma(\tau_Q^*L)=\sigma(L)-(\deg L)Q`$.
We use the see-saw principle [[10](#ref-Mumford)] in the following form.
A line bundle on $`C\times C`$ trivial on every fibre of $`p_2`$
comes from the second factor.  Indeed, its direct image is a line
bundle by cohomology and base change, and the evaluation map from
the pullback is an isomorphism on each fibre.

Put $`a=D-j`$ and $`B_j=H-j(O)`$.  On $`C_x\times C_z`$ the family
defining $`[a]^*K_j`$ has line bundle $`H-j([a]z)`$ on the fibre
over $`z`$.  This is isomorphic to $`\tau_{[j]z}^*B_j`$, since both
have degree $`a`$ and point sum $`\sigma(H)-[aj]z`$.
By see-saw the two families differ by $`p_2^*T_j`$ for some line
bundle $`T_j`$.  Translation in $`x`$ by $`[j]z`$ is an automorphism
over the second factor, so pushing forward yields

```math
[D-j]^*K_j\simeq H^0(C,B_j)\otimes T_j .
```

The isomorphism of families for $`j=1`$ also identifies their squares,
compatibly with multiplication of sections.  Consequently

```math
[D-1]^*M\simeq
 \ker\bigl(\operatorname{Sym}^2H^0(C,B_1)\to H^0(C,2B_1)\bigr)
                  \otimes T_1^{\otimes2}.
```

The assertion follows using $`G=K_2(H)`$ and the common multiple.

 □

*Proof of Proposition [3.3](#nr-lift).*

For a bundle which becomes a sum of copies of a line bundle on this
finite cover, negative slope implies $`H^0=0`$.  Indeed a nonzero
section stays nonzero after pullback and the slope is multiplied by
the degree of the cover.  Positive slope implies $`H^1=0`$ by duality
on $`C`$.  This argument works for inseparable maps as well.
The splitting property persists under line twists, tensor products
and symmetric powers.  It also holds for the kernel of
$`G^{\otimes t}\to\operatorname{Sym}^tG`$, since after pullback
this is a fixed vector space kernel tensored by a line bundle.

Put $`L=(d-2t)H`$.  Tensor [(3.4)](#nr-quadrics) successively by
$`G^{\otimes i}(L)`$ for $`0\leq i<t`$.  Each kernel has slope

```math
-\frac{2D}{D-1}+i\mu+\deg L>0
```

because $`\deg L\geq D`$.  Taking sections therefore gives surjections

```math
W^{\otimes t}\otimes H^0(C,L)
 \longrightarrow H^0(C,G^{\otimes t}(L))
 \longrightarrow H^0(C,F_t).
```

For the second arrow the kernel bundle, when nonzero, has slope
$`t\mu+\deg L>0`$.  This uses the symmetric quotient directly,
without division by $`t!`$.  Lift the sections of $`L`$ to forms by
the multiplication assertion above.  Products map to products in
the graded algebra of $`\mathcal I`$, proving the lifting assertion.

Finally $`F_t=(\operatorname{Sym}^tG)(L)`$ has positive slope and
$`F_t(-Z)`$ has slope $`\alpha`$.  The restriction sequence identifies
the kernel and cokernel with $`H^0(C,F_t(-Z))`$ and $`H^1(C,F_t(-Z))`$,
respectively.  The vanishing statements and Riemann–Roch give the
claims.

 □

In particular, for $`u\geq1`$ and $`d\geq2u-1`$, restriction to the
whole thickening defined by $`\mathcal I^u`$ is surjective.  Given a
section there, lift its successive residual terms for
$`t=0,\ldots,u-1`$ by Proposition [3.3](#nr-lift).  Each correction
preserves all lower normal orders.

### 3.4. The zero-slope case and sufficiency

One intermediate restriction can have slope zero even when all
three conditions of Theorem [3.2](#thm-normal) hold.  Its obstruction
is detected by the divisor in condition $`2`$.

<a name="nr-nine"></a>

**Lemma 3.5.** Suppose $`D=6`$, $`d=3`$ and $`Z`$ is an effective divisor of degree
nine on $`C`$.  Then

```math
h^0(C,F_1(-Z))=
 \begin{cases}
  1 & \text{if }2Z\sim3H,\\
  0 & \text{otherwise}.
 \end{cases}
```

*Proof.* Put $`A=2H-Z`$, of degree three.  By $`F_1(-Z)=K_2(A)`$ and the
projection formula the sections in question are those of

```math
\mathcal B=p_1^*\mathcal O_C(H)\otimes p_2^*\mathcal O_C(A)
                   \otimes\mathcal O_{C\times C}(-2\Delta).
```

Consider $`f(x,y)=[2]x+y`$.  On the fibre parametrized by
$`x\mapsto(x,z-[2]x)`$ the line bundle has class

```math
H+[-2]^*\tau_z^*A-2[3]^*(z).
```

Here the pullback of the diagonal is the scheme-theoretic fibre
of $`[3]`$ over $`z`$, with its multiplicities.

Recall that $`[n]^*L`$ has degree $`n^2\deg L`$ and point sum
$`[n]\sigma(L)`$.  For clarity, the identity
$`[n]^*(O)\sim n^2(O)`$ follows by applying see-saw to the sum
of the pullbacks of $`(O)`$ under $`x+y`$ and $`x-y`$.
This sum is equivalent to $`2p_1^*(O)+2p_2^*(O)`$, as seen first
on fibres of $`p_2`$ and then at $`x=O`$.  Pulling back along
$`x\mapsto([n]x,x)`$ gives, for $`L_n=[n]^*\mathcal O_C(O)`$,

```math
L_{n+1}+L_{n-1}\sim 2L_n+2(O).
```

The initial classes are $`L_0\sim0`$ and $`L_1\sim(O)`$.
For $`n\ne0`$, choose $`Q`$ with $`[n]Q=P`$.  Pullback by
$`\tau_{-Q}`$ now gives $`[n]^*(P)\sim n^2(Q)`$.  This proves both
formulas by additivity, including in characteristics two and three.

The restriction of $`\mathcal B`$ to each fibre of $`f`$ thus has
degree $`6+4\cdot3-2\cdot9=0`$, and its point sum is

```math
\sigma(H)-2\bigl(\sigma(A)-3z\bigr)-6z
       =\sigma(2Z-3H).
```

If $`2Z\not\sim3H`$, every fibre has zero section space.
Otherwise all fibre restrictions are trivial.  The change of
coordinates $`(x,y)\mapsto(x,f(x,y))`$ makes $`f`$ a projection,
so see-saw gives a pullback from its base.  Restriction to $`x=O`$
identifies the base line bundle with $`A-2(O)`$, of degree one.
It has exactly one independent section.

 □

*Completion of the proof of Theorem [3.2](#thm-normal).*

Assume $`n\geq2`$ and conditions $`1`$–$`3`$.  Put $`b=m_2`$, so
$`d\geq2b-1`$.  To realize prescribed data, correct the pieces of
[(3.3)](#nr-graded) in order of increasing $`t`$.  For $`0\leq t<b`$
Proposition [3.3](#nr-lift) applies, and each correction by a form in
$`\mathcal I^t(d)`$ leaves the preceding pieces unchanged.
At $`t=0`$, condition $`2`$ gives surjectivity by the restriction
sequence on $`C`$ and duality.

For $`1\leq t<b`$ put $`\alpha_t=Dd-\nu t-S_t`$, and use the same
formula at $`0`$ and $`b`$.  The function $`S_t`$ is convex in $`t`$
and $`S_b=m_1-b`$.  Hence

<a name="nr-concave"></a>

**(3.6)**

```math
\alpha_t\geq (1-t/b)\alpha_0+(t/b)B,\qquad
 B=Dd-\nu b-(m_1-b),\qquad \alpha_0\geq0.
```

If $`d\geq2b`$, condition $`1`$ yields

```math
B\geq (D-1)(d-2b)+\mu b-1>0,
```

since $`\mu\geq5/3`$.  If $`d=2b-1`$, then $`m_1=b`$ and

```math
B=\mu b-D=\frac{D}{D-2}\bigl((D-4)b-(D-2)\bigr).
```

For $`b=1`$ there are no intermediate orders.  For $`b\geq2`$ the
last expression is positive except for the following cases.

- For $`D=5`$, $`b=3`$, we have $`B=0`$. Both intermediate slopes are nonnegative by [(3.6)](#nr-concave) and are nonintegral since $`\nu=25/3`$.
- For $`D=5`$, $`b=2`$, let $`k`$ count the double entries. Then $`\alpha_1=20/3-k>0`$ by condition $`3`$.
- For $`D=6`$, $`b=2`$, we have $`\alpha_1=9-k`$ with $`k`$ as above.  Since $`S\leq18`$, equality to zero requires exactly nine double entries and no others.  Then $`Z_0=2Z_1\not\sim3H`$. Lemma [3.5](#nr-nine) gives zero kernel, and the cokernel is zero by Proposition [3.3](#nr-lift).

Thus all orders below $`b`$ can be prescribed.

If $`m_1=b`$ this exhausts the target.  Otherwise the residual data
are supported at $`P_1`$, with $`e_{P_1}(t)=(m_1-t)_+`$ for $`t\geq b`$,
even when other entries have this support. In a local trivialization
write $`I=\mathcal I_{C/\mathbb P,P_1}`$ for the stalk of the curve
ideal. By [(3.1)](#nr-jets), coefficients of normal order $`t\ge b`$
are truncated exactly as for an ordinary point of multiplicity $`m_1`$.
Thus $`I^b\cap\mathcal I_{Y,P_1}=I^b\cap\mathfrak m_{P_1}^{m_1}`$.
The residual space is the image of $`I^b`$ modulo
$`\mathfrak m_{P_1}^{m_1}`$.
By [(3.4)](#nr-quadrics) and Nakayama's lemma, quadrics in $`W`$
generate $`I`$.  Write the residual data as a sum of
products of $`b`$ such quadrics with local coefficients.  Only the
coefficients modulo $`\mathfrak m_{P_1}^{m_1-b}`$ matter.  Each is
represented in an affine chart by a polynomial of degree at most
$`m_1-b-1`$, which homogenizes to degree $`d-2b`$ by condition $`1`$.
This gives a final correction vanishing to order at least $`b`$ on
the whole curve.

The first two numerical inequalities force $`d\geq d_0`$.
At $`d_0+1`$ the total inequality is strict, and seven double entries
would already force $`d_0\geq3`$.  Thus one increase always suffices.
For a single entry the affine monomials of degree below $`m_1`$ give
precisely the required local basis, proving the remaining assertion.

 □

<a name="nr-examples"></a>

**Example 3.6.** With $`H=5(O)`$, take seven successive double entries at $`O`$.
Here $`d_0=3`$ and $`S=14<15`$, yet the least degree is four by
condition $`3`$.  Adding one simple entry at the same support gives
$`Z_0=15(O)\sim3H`$.  Both obstructions now occur and the least
degree is still four.

With $`H=6(O)`$, take eight successive double entries at $`O`$ and
a ninth at $`Q`$, allowing $`Q=O`$.  Now $`d_0=3`$, $`S=18`$, and
$`Z_0-3H=2(Q)-2(O)`$.  Cubics suffice precisely when $`[2]Q\ne O`$.
For $`[2]Q=O`$ the least degree is four.

<a name="sec-fibres"></a>

## 4. Interpolation on complete fibres of a curve

Instead of prescribing independent jets in the ambient projective
space, prescribe a small space of functions on each entire fibre of
a map to the line. For instance, one may require a value to be constant
on each fibre. Such spaces occur in constructions of locally
recoverable codes [[3](#ref-BTV)]. We ask how many of the allowed data
can be realized as we increase the permitted pole order at one point.

### 4.1. A formula independent of the finite fibres

Let $`C`$ be a smooth projective geometrically integral curve of
genus $`g`$ over a field $`K`$, with $`P\in C(K)`$. Take a function
$`y\in K(C)`$ whose polar divisor is

```math
(y)_\infty=WP+D,\qquad W\ge1,\qquad
 P\notin\operatorname{supp}D,\qquad b=\deg D\ge1 .
```

Write $`d=W+b`$. For a divisor $`G`$ write $`L(G)=H^0(C,\mathcal O(G))`$
and $`\ell(G)=\dim_K L(G)`$. Let $`E`$ be a divisor of degree $`e`$
disjoint from $`P`$ and $`D`$. Fix an integer $`a`$ and an $`r`$-dimensional
space $`0\ne U\subset L(E+aP)`$ satisfying

<a name="fi-gap"></a>

**(4.1)**

```math
e+a<d .
```

For a monic $`p(Y)\in K[Y]`$ of degree $`s\ge2`$ put
$`Z=(p(y))_0`$, of degree $`sd`$, with all multiplicities retained.
Set $`\mathcal A=\sum_{j=0}^{s-1}y^j U`$. The labels are the
restrictions to $`Z`$ of the functions
$`F_0=\sum_{j=0}^{s-1}y^j H_j`$, $`H_j\in U`$. All restrictions at
$`Z`$ use the sheaf $`\mathcal O(E)`$, also when $`Z`$ meets $`E`$.
Write

```math
N_p(m)=\dim_K\bigl(\mathcal A|_Z\cap L(E+mP)|_Z\bigr).
```

Here and below the restriction of a space means its image. Each jump
in $`N_p`$ has size one since $`P`$ is rational.

Use $`u=1/y`$ and define spaces at the poles away from $`P`$ by

```math
\begin{aligned}\mathcal J&=H^0(C,\mathcal O(E-D)/\mathcal O(E-sD)),&
 V&=\sum_{j=1}^{s-1}u^j U\pmod{sD}\ \subset\mathcal J,\\
 J_k&=\operatorname{im}\bigl(L(E+kP-D)\to\mathcal J\bigr),&
 \mathcal B&=\mathcal A\cap\bigcup_{m\in\mathbb Z} L(E+mP).\end{aligned}
```

Reduction modulo $`sD`$ uses the full local multiplicity at each
point. No choice of local coordinates is necessary.

<a name="thm-fibres"></a>

**Theorem 4.1. Complete fibres.** The space of labels has dimension $`rs`$. For every integer $`m`$,

<a name="fi-count"></a>

**(4.2)**

```math
N_p(m)=\dim_K(\mathcal B\cap L(E+mP))+\dim_K(V\cap J_{m-sW}).
```

The first term reaches $`rs-\dim_K V`$ by $`m=(s-1)W+a`$.
The second vanishes for $`m<sW+b-e`$, and
$`N_p(m)=rs`$ for $`m\ge sd+2g-1-e`$. In particular the jump
positions for fixed $`s`$ are independent of the roots of $`p`$,
their multiplicities and their fields of definition. The map defined
by $`y`$ may be inseparable.

*Proof.* We first check that the label determines all $`H_j`$. Extend scalars
to split $`p`$. If a coefficient polynomial $`\sum_j H_jY^j`$
gives the zero label, evaluation at a root $`t`$ gives a section of
$`L(E+aP)`$ vanishing on the complete divisor $`(y-t)_0`$.
Its degree is insufficient by [(4.1)](#fi-gap), so that section is zero.
Divide the polynomial by $`Y-t`$ in the coefficient space $`U`$.
The resulting function vanishes on the residual divisor, with one
copy of the entire fibre removed. Iterating proves injectivity,
which descends to $`K`$.

For each label take the local class of $`F_0/p(y)`$ in $`\mathcal J`$.
At $`D`$ it is represented by

```math
\frac{\sum_{j=0}^{s-1}u^{s-j}H_j}{u^s p(1/u)} .
```

The denominator has constant term one. Multiplying by its inverse
modulo $`u^s`$ acts on the coefficients of $`u,\ldots,u^{s-1}`$
by an invertible triangular matrix over $`K`$. Thus the image is
$`V`$ even when these local coefficients have relations.
The kernel consists precisely of functions regular at $`D`$, hence
is $`\mathcal B`$.

Any representative of the same label has the form
$`F=F_0-p(y)w`$. At $`Z`$, divisibility in the sheaf
$`\mathcal O(E)`$ ensures $`w`$ is regular as a section of that
sheaf. Away from $`P,D,Z`$ this follows from the same condition
on $`F`$. At $`D`$ the exact requirement is

```math
w\equiv F_0/p(y)\pmod{sD},
```

which in particular forces vanishing at $`D`$. Conversely, these
conditions suffice away from $`P`$. If $`w\ne0`$, let
$`k=-\operatorname{ord}_P w`$. Then $`w\in L(E+kP-D)`$ implies
$`e+k-b\ge0`$, so

```math
sW+k\ge sW+b-e>(s-1)W+a .
```

The leading term at $`P`$ in $`p(y)w`$ cannot cancel against $`F_0`$.
Below this range only $`F_0`$ itself can work. Once a nonzero
correction is possible, all of $`\mathcal B`$ already fits, and
the remaining labels are exactly the preimage modulo this kernel of
$`V\cap J_{m-sW}`$. This proves [(4.2)](#fi-count). Finally
$`H^1(C,\mathcal O(E+kP-sD))=0`$ when
$`e+k-sb\ge2g-1`$, by duality, so $`J_k=\mathcal J`$ there.

 □

### 4.2. An equality criterion and two-point dimensions

<a name="fi-first"></a>

**Corollary 4.2.** Suppose $`E=0,\ U=K`$. Write $`0,d_1,\ldots,d_{s-1}`$ for the jump
positions in increasing order. Then $`d_1\ge sW+b`$. Equality holds
exactly when $`D\sim bP`$ and, for a function $`B`$ with
$`(B)=D-bP`$, the class of $`A=yB`$ modulo $`(s-1)D`$ lies in
the subalgebra generated by $`B`$ over $`K`$. In that case
$`d_j=sW+jb`$ for every $`1\le j<s`$.

*Proof.* The classes $`u^j`$, $`1\le j<s`$, are independent by order of
vanishing, so only the constants contribute at low orders. A nonzero
$`J_b`$ requires the degree-zero divisor $`bP-D`$ to be principal.
Then $`J_b`$ is spanned by the class of $`B`$. Its membership in $`V`$
means $`B=\sum_{j=1}^{s-1}c_ju^j\bmod sD`$, with $`c_1\ne0`$.
Dividing by $`u`$ and inverting the truncated change of variable with
nonzero linear term yields the asserted condition on $`A`$. Conversely
if $`A`$ is a polynomial in $`B`$ modulo $`(s-1)D`$, its constant
term is a unit since $`A`$ has order zero along $`D`$. Expand
$`u=B/A`$ and invert in the same way. The powers $`B^j`$,
$`1\le j<s`$, now give a triangular basis of $`V`$.
A nonzero linear combination with last index $`j`$ has pole order
$`jb<sb`$. Any lift of smaller pole order would give a nonzero
difference vanishing on $`sD`$, impossible by degree. This proves
the whole list.

 □

For $`D=Q`$ a second rational point and $`E=0,\ U=K`$, we get

<a name="fi-two"></a>

**(4.3)**

```math
N_p(sW+k)=\ell(kP)-\ell(kP-sQ)\qquad(k\ge0).
```

Indeed, $`V=\mathcal J`$ and the dimension of $`J_k`$ is
$`\ell(kP-Q)-\ell(kP-sQ)`$. Constants show that
$`\ell(kP-Q)=\ell(kP)-1`$. In the reverse direction, take $`s>k`$
in [(4.3)](#fi-two) to read off $`\ell(kP)`$, then recover the
two-point dimensions by subtraction, using the same constant argument
for $`s=1`$. Such a choice of $`y`$ always exists for
$`W\ge\max(1,2g)`$. By Riemann–Roch, lowering either multiplicity
in $`WP+Q`$ gives a proper subspace, and the union of two proper
subspaces cannot fill a vector space. For the divisor theory of
two-point codes see [[7](#ref-DuursmaPark)].

On an elliptic curve, put $`\xi=[P-Q]`$ in the degree-zero Picard
group. Substitution into [(4.3)](#fi-two) gives the positive jumps

```math
sW+\begin{cases}
 \{2,\ldots,s\} & s\xi\ne0,\\
 \{2,\ldots,s-1\}\cup\{s+1\} & s\xi=0 .
 \end{cases}
```

For a set $`A`$ we use $`n+A=\{n+a:a\in A\}`$, and an interval
with reversed endpoints is empty. Thus for torsion $`\xi`$ the
excess of the last jump over $`s(W+1)`$ has least eventual period
equal to the order of $`\xi`$. The same degree-zero obstruction that
governs equality in Theorem [3.2](#thm-normal) is visible here in a
different interpolation problem.

For example, embed this elliptic curve by $`H=D_0(P)`$, $`D_0\ge5`$,
over an algebraically closed field. Let $`R_l`$ be the image on
$`Z`$ of degree $`l`$ ambient forms, using the natural trivialization
of $`\mathcal O_C(lD_0P)`$ away from $`P`$.
Proposition [3.3](#nr-lift) at $`t=0`$ gives
$`R_l=L(lD_0P)|_Z`$ for $`l\ge1`$. Thus

```math
\dim_K(R_l\cap\mathcal A|_Z)=N_p(lD_0).
```

This samples the jump count at the multiples of $`D_0`$. Several
jumps may contribute to the same ambient degree.

### 4.3. Computing all degrees on the projective line

Take coprime polynomials $`A,B\in K[X]`$ of degrees $`d>b\ge1`$,
with $`A`$ monic. Use $`P=\infty,\ y=A/B,\ W=d-b,\ E=0`$,
$`U=K[X]_{<h}`$, $`1\le h\le d`$, and $`a=h-1`$.
Put $`Q=B^s p(A/B)`$, which is monic of degree $`sd`$.
As $`Q\equiv A^s\bmod B`$, the class of $`B`$ is invertible modulo
$`Q`$. Each nonzero label in $`\mathcal A|_Z`$ has a unique polynomial
representative of degree less than $`sd`$ modulo $`Q`$. Their degrees
are precisely the jumps, by polynomial division.
For $`h\le b`$, set

```math
\mathcal V_h=\sum_{i=0}^{s-2}K[X]_{<h}\frac{B^i}{A^{i+1}}
             \pmod{B^{s-1}},
```

and let $`\Delta_h`$ be the possible degrees of nonzero representatives
of this space of degree less than $`b(s-1)`$. Then the list is

<a name="fi-pencil"></a>

**(4.4)**

```math
\{0,\ldots,h-1\}\ \cup\ (sW+b+\Delta_h).
```

Indeed, a correction $`w`$ in the proof of Theorem [4.1](#thm-fibres)
must be divisible by $`B`$. Dividing by $`B`$ gives exactly
$`\mathcal V_h`$, and its reduced representatives minimize degree.
The first nonzero coefficient at $`B^i`$ cannot vanish modulo
$`B^{i+1}`$, since $`A`$ is a unit and $`h\le b`$. This accounts for
$`(s-1)h`$ independent columns, leaving precisely $`U`$ at low degrees.

For $`b\le h\le d`$ the list is

```math
[0,h-1]\ \cup\
 \bigcup_{j=1}^{s-1}[jW+b,jW+h-1]\ \cup\ [sW+b,sd-1],
```

with integer intervals. Indeed the first $`b`$ columns at each power
of $`B`$ already span the entire local quotient. For a polynomial
$`F_0`$ with largest index $`j>0`$, multiplication by $`B^j`$
and reduction modulo $`B`$ force $`B\mid H_j`$. Conversely choose
any such $`H_j`$. Working downwards, add a suitable $`H_i`$ to
each intermediate polynomial before the next multiplication by
$`A/B`$, making that polynomial divisible by $`B`$. Each step
prescribes only a residue modulo $`B`$. The highest term cannot
cancel because $`jW+b>(j-1)W+h-1`$.

<a name="fi-example"></a>

**Example 4.3.** Take $`A=X^3+1,\ B=X^2,\ h=1,\ s=3`$ over $`\mathbb Q`$.
In the quotient by $`X^4`$ the two columns are $`1-X^3`$ and
$`X^2`$. Thus $`\Delta_1=\{2,3\}`$ and the jumps are $`0,7,8`$.
The same answer holds for $`p(Y)=Y^3`$ and $`p(Y)=Y^3-2`$.
Taking only values at the distinct points of the zero set would
discard the multiplicities in the first example.

<a name="sec-period"></a>

## 5. Least common periods of parametric integer hulls

Fix $`r,s\geq1`$ and a matrix $`A(T)=(a_1,\ldots,a_s)\in\mathbb Z[T]^{r\times s}`$
such that

<a name="pr-bounded"></a>

**(5.1)**

```math
\ker A(t)\cap\mathbb R_{\geq 0}^s=\{0\}
  \qquad\text{for all sufficiently large integers }t.
```

Write $`\delta=\deg A`$, using the maximum entry degree for matrices and
vectors and $`\deg 0=-\infty`$. For each $`b\in\mathbb Z[T]^r`$ of degree
at most $`E`$, where $`E\geq 0`$ is an integer, consider

```math
P_t(b)=\operatorname{conv}\{x\in\mathbb Z_{\geq 0}^s:A(t)x=b(t)\}.
```

A positive integer $`h`$ is a *period* for $`b`$ if on each residue
class modulo $`h`$ the vertices of $`P_t(b)`$ are eventually the values
of a fixed finite set of vectors in $`\mathbb Q[T]^s`$. We allow the
empty set and always use the original parameter $`T`$.

For fixed data such descriptions are known from one-parameter integer
programming and parametric Presburger arithmetic [[12](#ref-Shen), [5](#ref-BGW)].
Here we seek the least period $`L_A(E)`$ common to *all* the above
right-hand sides. Their coefficients are unrestricted and the threshold
for the description may depend on $`b`$. The formula below uses the
denominators of polynomial *values*. The main issue in proving
minimality is to turn a nonintegral value into an obstruction witnessed
by a vertex.

### 5.1. A formula using finitely many evaluations

Put $`D=E+s\delta`$. For integers $`0\leq \ell_i\leq D`$ let $`M_\ell`$ be the
matrix whose columns are the coefficient vectors of

```math
T^j a_i(T),\qquad 1\leq i\leq s,\quad 0\leq j<\ell_i,
```

with zeros appended as needed. Thus $`M_\ell`$ represents $`u\mapsto Au`$
on vectors with $`\deg u_i<\ell_i`$. Put $`I_\ell=\{i:\ell_i>0\}`$ and
$`c_i(u)=[T^{\ell_i-1}]u_i`$ for $`i\in I_\ell`$, and define

```math
\Lambda_\ell=
   \{u\in\mathbb Q[T]^s:\deg u_i<\ell_i,\quad
                   Au\in\mathbb Z[T]^r,\quad \deg(Au)<E\}.
```

Retain $`\ell`$ if $`I_\ell\ne\varnothing`$, $`M_\ell`$ has full column
rank over $`\mathbb Q`$, and $`c(\Lambda_\ell)`$ contains a strictly
positive vector. For such $`\ell`$ choose a lattice basis $`U_\ell`$ of
$`\Lambda_\ell`$. One can compute this lattice by Smith normal form,
first taking the inverse image of the integer lattice under $`M_\ell`$,
then imposing the vanishing of the output coefficients of degrees
$`\geq E`$. Positivity can be checked in the rational span of
$`c(\Lambda_\ell)`$, since a strictly positive vector there can be
scaled into $`c(\Lambda_\ell)`$.

<a name="thm-period"></a>

**Theorem 5.1. Common period from integer values.** Under [(5.1)](#pr-bounded), if $`E\geq\delta`$, then

<a name="pr-formula"></a>

**(5.2)**

```math
L_A(E)=
  \underset{\substack{\ell\ \mathrm{retained},\ u\in U_\ell\\
               i\in I_\ell,\ 0\leq a<\ell_i}}{\operatorname{lcm}}
  \operatorname{den}\bigl(u_i(a)\bigr).
```

Here $`a`$ runs over integers, $`\operatorname{den}`$ is the positive
reduced denominator, and the empty least common multiple is $`1`$.
Every common period is a multiple of [(5.2)](#pr-formula).

<a name="pr-triangular"></a>

**Example 5.2.** Take a prime $`p`$, positive integers $`\alpha,\beta,h`$, and

```math
P=(T^p-T)^h,\qquad
  A=\begin{pmatrix}p^\alpha&P\\0&p^\beta\end{pmatrix},
  \qquad E\geq ph+1.
```

The two terms in the first row cannot cancel at their highest degree
when both input leading coefficients are positive. Thus every retained
$`\ell`$ is bounded componentwise by $`(E,E-ph)`$, itself retained.
Its lattice consists of

```math
\left(\frac{f}{p^\alpha}-\frac{Pg}{p^{\alpha+\beta}},
                      \frac{g}{p^\beta}\right),
   \qquad \deg f<E,\quad\deg g<E-ph,
```

where $`f,g\in\mathbb Z[T]`$. The least common denominator of the
coefficients is $`p^{\alpha+\beta}`$.
At every integer $`a`$, $`p^h\mid P(a)`$, and at $`a=p`$ the valuation is
exactly $`h`$. Taking $`f=1,g=0`$ and $`f=0,g=1`$ shows that

```math
L_A(E)=p^{\max\{\alpha,\beta,\alpha+\beta-h\}}.
```

For $`\alpha=\beta=h`$ the two denominators differ by a factor $`p^h`$.

### 5.2. A sufficient period and a test for shortening it

The following facts hold for every $`E\geq0`$. For each full-column-rank
$`M_\ell`$ let $`e_\ell`$ be its largest Smith invariant factor, with
$`e_0=1`$. In particular, $`e_\ell u`$ has integer coefficients whenever
$`\deg u_i<\ell_i`$ and $`Au`$ has integer coefficients. Put

```math
H=\operatorname{lcm}\{e_\ell:0\leq\ell_i\leq D,\quad
                                    M_\ell\text{ has full column rank}\}.
```

<a name="pr-sufficient"></a>

**Lemma 5.3.** For every $`b`$, $`H`$ is a period with vertex polynomials
$`x\in H^{-1}\mathbb Z[T]^s`$ of degree at most $`D`$.
For each such $`x`$, the matrix $`M_\ell`$ with
$`\ell_i=\max\{0,\deg x_i\}`$ has full column rank.

*Proof.* By [(5.1)](#pr-bounded) the real nonnegative solution polytope is bounded
when nonempty. At a vertex the positive coordinates correspond to
independent columns. Cramer's rule on a nonsingular minor bounds those
coordinates by $`O_b(t^D)`$, since the denominator is a nonzero integer.
The same bound holds throughout the polytope.

Start with bounds $`x_i\leq C_i t^{\ell_i}`$ for the integer hull
vertices, initially $`\ell_i=D`$. Here $`\ell_i`$ is a provisional
upper bound on the growth exponent. There are $`\ell_i`$ lower
digit positions, indexed from $`0`$ to $`\ell_i-1`$.
If $`M_\ell`$ has dependent columns,
take $`0\ne g\in\mathbb Z[T]^s`$ with $`Ag=0`$ and
$`\deg g_i<\ell_i`$. For large $`t`$ a vertex must have
$`x_i<|g_i(t)|`$ for some $`i`$, since otherwise $`x\pm g(t)`$ are
distinct feasible points. Branch over these indices, decreasing
$`\ell_i`$ by one with a suitable new constant $`C_i`$. This produces a
finite cover of all vertices by bounds with $`M_\ell`$ injective.

For each such bound write

```math
x_i=k_i t^{\ell_i}+\sum_{j<\ell_i}z_{ij}t^j,\qquad
 0\leq k_i\leq C_i,\quad 0\leq z_{ij}<t
```

with $`k_i=\lfloor x_i/t^{\ell_i}\rfloor`$ and integer digits
starting at $`j=0`$. Replace $`t`$ in this expansion
by $`T`$ to obtain $`X(T)`$. The polynomial $`R=AX-b`$ vanishes at $`t`$,
so $`R=(T-t)F`$ for an integral polynomial vector $`F`$. Its degree and
coefficients are bounded independently of $`t`$. Indeed
$`\deg R\leq\max\{D+\delta,E\}`$, and its coefficients are $`O_b(t)`$.
Starting with $`F_{-1}=0`$, the recurrence

```math
F_j=(F_{j-1}-R_j)/t
```

gives $`F_j=O_b(1)`$ successively through this fixed degree bound.
For each of the finitely many pairs $`k,F`$, coefficient comparison gives
$`M_\ell z=d_0+td_1`$ with fixed integral $`d_0,d_1`$. Consistency at two
parameters implies consistency identically. Discarding finitely many
exceptional parameters leaves only these consistent systems. Each has
a unique affine solution with denominators dividing $`e_\ell`$.

On each class modulo $`H`$, digit integrality is constant and all digit
inequalities stabilize. Substitution gives finitely many feasible
polynomials of the indicated degrees and denominators containing all
vertices. To remove redundant points, first discard duplicates. Membership
in the convex hull of the remaining points can be tested on affinely
independent subsets of size at most $`s+1`$, by checking affine span and
the signs of barycentric coordinates. These tests stabilize by polynomial
signs, even for large real parameters. Finally, if the actual degrees of
a vertex polynomial gave a dependent $`M_\ell`$, the same two moves
$`\pm g(t)`$ would preserve nonnegativity eventually, as each affected
coordinate has strictly higher degree than the move.

 □

Write $`\mathcal V_y(b)`$ for the resulting set of vertex polynomials
on $`t\equiv y\pmod H`$. Any two polynomial descriptions of the same
finite sets on an infinite sequence agree as sets of polynomials, since
distinct polynomial vectors coincide only finitely often.

<a name="pr-step"></a>

**Lemma 5.4. One-step integrality test.** A positive integer $`q`$ is a period for $`b`$ if and only if

<a name="pr-shift"></a>

**(5.3)**

```math
x(y+q)\in\mathbb Z^s\qquad
   (0\leq y<H,\ x\in\mathcal V_y(b)).
```

*Proof.* If $`q`$ is a period, refining both descriptions modulo
$`\operatorname{lcm}(q,H)`$ gives $`\mathcal V_y(b)=\mathcal V_{y+q}(b)`$.
Since $`Hx`$ has integral coefficients, integrality on the latter class
implies [(5.3)](#pr-shift), including at the indicated small argument.

Conversely, each $`x\in\mathcal V_y(b)`$ satisfies $`Ax=b`$ identically
and is eventually nonnegative. By [(5.3)](#pr-shift) it is feasible on the
next class $`y+q`$ for large parameters. Consequently,

```math
\operatorname{conv}\{x(T):x\in\mathcal V_y(b)\}
  \ \subseteq\
  \operatorname{conv}\{x(T):x\in\mathcal V_{y+q}(b)\}
```

for all sufficiently large real $`T`$, by the same barycentric tests as
above. Cycling through the residues modulo $`H`$ forces equality. Each
list still consists of distinct vertices for all large real $`T`$, so
the two polynomial sets agree. This also covers empty lists. The lists
are therefore constant on classes modulo $`\gcd(q,H)`$, proving the claim.

 □

In particular the common periods are the positive elements of the
subgroup of $`\mathbb Z`$ preserving all these lists by translation.
The least common period divides $`H`$ and every common period.

### 5.3. Exposing a vertex with a prescribed obstruction

We first give a sufficient test for a candidate $`x\in H^{-1}\mathbb Z[T]^s`$
of degree at most $`D`$, feasible eventually on $`y\bmod H`$.
Let $`I`$ be its support, set $`\ell_i=\deg x_i`$ on $`I`$ and
$`\ell_i=0`$ elsewhere, and suppose $`M_\ell`$ has full column rank.
Consider the rational vector space

```math
K=\{g\in\mathbb Q[T]^s:Ag=0,\quad g_i=0\ (i\notin I),\quad
                                \deg g_i\leq\ell_i\ (i\in I)\}.
```

By the rank assumption, the map
$`\pi(g)=([T^{\ell_i}]g_i)_{i\in I}`$ is injective on $`K`$. We call a nonzero
$`g\in K`$ a move if $`Hg`$ has integral coefficients and
$`g(y)\in\mathbb Z^s`$. A move is feasible at $`x`$ if $`x+g`$ is
eventually nonnegative.

<a name="pr-expose"></a>

**Lemma 5.5.** If $`w\in\mathbb Q_{>0}^{I}`$ satisfies $`w\cdot\pi(g)>0`$ for every
feasible move, then $`x(t)`$ is the unique minimizer of

<a name="pr-cost"></a>

**(5.4)**

```math
\sum_{i\in I}w_i t^{D-\ell_i}X_i+
                      t^{D+1}\sum_{i\notin I}X_i
```

over $`P_t(b)`$ for all sufficiently large $`t\equiv y\pmod H`$.

*Proof.* Compare $`x`$ with the finite list of vertex polynomials on this class.
A vertex outside the coordinate face indexed by $`I`$, or exceeding
some degree $`\ell_i`$ there, has cost of order at least $`t^{D+1}`$,
whereas $`x`$ costs $`O(t^D)`$. Every remaining vertex distinct from
$`x`$ differs from it by a feasible move, and its excess cost has
positive coefficient of $`t^D`$. Thus the feasible point $`x`$ must
itself be the unique minimizing vertex.

 □

*Proof of Theorem [5.1](#thm-period).*

Denote the right side of [(5.2)](#pr-formula) by $`Q`$. For each retained
$`\ell`$ and $`u\in\Lambda_\ell`$, $`Qu(a)`$ is integral at every integer
$`a`$. Indeed, for each basis element this follows coordinatewise by
finite differences from its first $`\ell_i`$ values, and then by integer
linearity for the whole lattice.

Take $`x\in\mathcal V_y(b)`$ and set $`\ell_i=\max\{0,\deg x_i\}`$.
If $`x`$ is constant, it is integral. Otherwise, the divided difference

```math
u(T)=\frac{x(T)-x(y)}{T-y},\qquad
  A(T)u(T)=\frac{b(T)-A(T)x(y)}{T-y}
```

belongs to $`\Lambda_\ell`$, since $`x(y)`$ is integral and
$`\delta\leq E`$. Its top coefficients on $`I_\ell`$ are positive.
Lemma [5.3](#pr-sufficient) gives the rank condition, so $`\ell`$ is
retained. Hence $`x(y+Q)=x(y)+Qu(y+Q)`$ is integral and
Lemma [5.4](#pr-step) proves sufficiency.

*A minimal choice of degrees.*
Suppose now that $`Q\nmid q`$. Fix an integer $`a`$ for which there
exist a retained $`\ell`$ and $`u\in\Lambda_\ell`$ with

<a name="pr-failure"></a>

**(5.5)**

```math
qu(a)\notin\mathbb Z^s.
```

Choose a componentwise minimal such $`\ell`$ for this $`a`$, and write
$`I=I_\ell`$. There is a $`d\in\Lambda_\ell\cap\mathbb Z[T]^s`$ with
$`c(d)>0`$, by clearing denominators. Adding a large integer multiple
of $`d`$ to a witness preserves [(5.5)](#pr-failure) and makes its top
coefficients positive.

In fact no witness in $`\Lambda_\ell`$ can have $`c(u)\geq0`$ with
any zero entry. To see this, put $`d^-(T)=(d(T)-d(0))/T`$.
Then $`d^-\in\Lambda_\ell`$, because $`\deg(Ad)<E`$ and
$`\deg(A d(0))\leq E`$. Its top coefficients vanish, and for
$`\ell_i\geq2`$ its coefficient of degree $`\ell_i-2`$ is positive.
Add a sufficiently large integer multiple of $`d^-`$ to the proposed
witness. Wherever $`c_i(u)=0`$, decrease $`\ell_i`$ by one, dropping
the coordinate from $`I`$ if $`\ell_i=1`$. The new vector still
satisfies [(5.5)](#pr-failure) and has positive top coefficients on its
remaining, necessarily nonempty, support. The new matrix has a subset
of the old columns, contradicting minimality.

*Choosing the first coordinate.*
Let $`W`$ be the real span of $`c(\Lambda_\ell)`$.
The cone $`W\cap\mathbb R_{\geq0}^I`$ is pointed and full dimensional
in $`W`$. Choose a facet $`F`$ defined by a coordinate $`i_0`$ vanishing,
using $`F=\{0\}`$ in dimension one. Let $`J`$ be the set of coordinates
vanishing throughout $`F`$. On $`W`$, each coordinate in $`J`$ is a
positive multiple of coordinate $`i_0`$, since both vanish on the same
hyperplane and are positive at an interior point. A rational relative
interior point of $`F`$ lifts, after scaling, to
$`d_F\in\Lambda_\ell\cap\mathbb Z[T]^s`$ with $`c(d_F)=0`$ on $`J`$
and $`c(d_F)>0`$ elsewhere. Indeed $`W`$ is spanned by rational lattice
images, so the lift can first be taken rational and then cleared of
denominators.

Order $`I`$ with $`i_0`$ first. Among witnesses with $`c(u)>0`$ choose
one with $`c=c(u)`$ lexicographically least. This is possible since
$`Hc(u)`$ is integral. Set $`y=a-q`$. Since $`Hx`$ has integer coefficients
for every vertex polynomial, [(5.3)](#pr-shift) allows any representative
of a class modulo $`H`$. Use the moves above for $`I,\ell,y`$, before
imposing feasibility. For such a move $`g`$ put $`v=\pi(g)\ne0`$. Then

```math
z(T)=\frac{g(T)-g(y)}{T-y}\in\Lambda_\ell,\qquad c(z)=v,
```

because $`Az=-A(T)g(y)/(T-y)`$ has integral coefficients and degree
less than $`E`$.

We claim that if $`c+v>0`$, the first nonzero entry of $`v`$ is positive.
Suppose it is negative. If $`qz(a)`$ is integral, $`u+z`$ is a witness
with smaller positive top vector. Otherwise $`-z`$ is a witness.
In the latter case $`-v_{i_0}\geq0`$. Add a large integral multiple of
$`d_F`$ to $`-z`$. If $`-v_{i_0}=0`$, we obtain a nonnegative top
vector vanishing on $`J`$, already excluded. If $`-v_{i_0}>0`$, the
top vector is positive with first entry $`-v_{i_0}<c_{i_0}`$, again a
contradiction. This proves the claim.

*Eliminating boundary moves.*
Choose positive integer weights $`w_i`$ in reverse order so that

```math
w_i/H>\sum_{j>i}w_j c_j .
```

For $`c+v\geq0`$ these weights give $`w\cdot v>0`$ whenever the first
nonzero entry of $`v`$ is positive, since $`Hv`$ is integral. Only
finitely many moves satisfy $`c+v\geq0`$ and $`w\cdot v\leq0`$.
Indeed their $`v`$'s lie in a bounded part of $`H^{-1}\mathbb Z^I`$
and $`\pi`$ is injective. By the claim, each has $`v_i=-c_i`$ for
some $`i`$.

For a positive integer $`N`$ take

```math
x(T)=(T-y-HN)u(T),\qquad b(T)=A(T)x(T).
```

Then $`b\in\mathbb Z[T]^r`$ has degree at most $`E`$, and $`x`$ is
eventually nonnegative, with $`Hx`$ integral in coefficients and
$`x(y)`$ integral. For each of the finitely many moves just listed,
choose $`i`$ with $`v_i=-c_i`$. The coefficient of degree $`\ell_i`$
in $`x_i+g_i`$ vanishes, and that of degree $`\ell_i-1`$ decreases
with $`N`$ at rate $`Hc_i>0`$. A single large $`N`$ therefore makes
all these moves infeasible. Every feasible move has $`c+v\geq0`$,
so Lemma [5.5](#pr-expose) makes $`x`$ a vertex polynomial on this class.
Finally

```math
x(y+q)=qu(a)-HNu(a)\notin\mathbb Z^s .
```

Lemma [5.4](#pr-step) excludes $`q`$, as required.

 □

<a name="pr-leading"></a>

**Remark 5.6.** Formula [(5.2)](#pr-formula) also holds for every $`E`$ if the leading
coefficient vectors of the individual columns $`a_i`$ admit no nonzero
nonnegative relation. Indeed, in $`Ax=b`$ the terms of maximal degree
from a nonzero vertex polynomial cannot cancel. Thus every column of
degree greater than $`E`$ has zero coordinate at all eventual vertices.
Deleting these columns preserves the lists up to zero coordinates
and leaves a matrix of degree at most $`E`$. If none remain the period
is $`1`$. The same leading-degree argument applied to $`Au`$ with
$`c(u)>0`$ gives $`\ell_i\leq E-\deg a_i`$ for every $`i\in I_\ell`$,
so the retained lattices agree under deletion.

### 5.4. Deciding the period for arbitrary degree bounds

When $`E<\delta`$, the divided differences above may exceed the degree
allowed in $`\Lambda_\ell`$. We give a finite alternative that tests
vertexhood directly.

<a name="pr-algorithm"></a>

**Proposition 5.7.** Under [(5.1)](#pr-bounded), for any $`E\geq0`$ one can compute $`L_A(E)`$.
For a given $`q>0`$, the coefficient vectors of all $`b`$ for which
$`q`$ is a period can be described effectively by a finite Boolean
combination of linear inequalities and congruences.

*Proof.* Fix $`y\bmod H`$. We first construct such a Boolean test for
$`x=X/H`$ to belong to $`\mathcal V_y(b)`$, in the integer coefficients
of $`X,b`$ of degrees at most $`D,E`$, respectively. Check
$`AX=Hb`$, $`X(y)\equiv0\pmod H`$, and eventual nonnegativity.
The last test uses the sign of the highest nonzero coefficient.
Branch over the support $`I`$ and degrees $`\ell_i`$ as in
Lemma [5.5](#pr-expose), keeping nonzero constant coordinates in $`I`$.
Reject deficient rank by Lemma [5.3](#pr-sufficient). The empty support
passes. Write $`\gamma_i=[T^{\ell_i}]x_i>0`$ for $`i\in I`$ and
$`V=\pi(K)`$. If $`V=0`$, Lemma [5.5](#pr-expose) applies immediately.

For each $`S\subseteq I`$ choose finite rational generators of the cone

```math
C_S=\{v\in V_{\mathbb R}:v_i\geq0\ (i\in S)\},
```

where $`V_{\mathbb R}`$ is the real span of $`V`$. Include both signs
of a basis of the lineality space. Scale all nonzero generators so their
lifts under $`\pi`$ have integer coefficients. Let $`B\geq1`$ be an
integer bounding their absolute coordinates for all $`S`$. For the
given $`x`$, take $`S=\{i:\gamma_i\leq B\}`$. In the algorithm we
branch over all $`S\subseteq I`$, imposing
$`[T^{\ell_i}]X_i\leq HB`$ on $`S`$ and
$`[T^{\ell_i}]X_i\geq HB+1`$ on $`I\setminus S`$.
Thus the tree below depends only on the fixed support, degrees and
subset, independently of the unknown coefficients of $`X,b`$.
Every nonzero generator
of this $`C_S`$ lifts to a feasible move. Indeed on $`S`$ it does not
decrease the top coefficients, and outside $`S`$ it decreases them
by at most $`B`$. Thus if $`V\to\mathbb Q^S`$ has a nonzero kernel,
two opposite moves exclude vertexhood.

Suppose this projection is injective. If $`x`$ is a vertex polynomial,
then for any finite list of feasible moves with images $`v^1,\ldots,v^m`$
there is a rational $`w>0`$ on $`S`$ with

<a name="pr-separate"></a>

**(5.6)**

```math
w\cdot v^j_S>0\qquad(1\leq j\leq m).
```

Otherwise the convex hull of the projected vectors and the coordinate
unit vectors contains zero, by strict separation. Hence some nontrivial
nonnegative combination $`z`$ of the $`v^j`$ satisfies $`z_S\leq0`$.
Express $`-z`$ using the generators of $`C_S`$. Together these give a
nontrivial nonnegative combination of feasible move images equal to
zero. Injectivity of $`\pi`$ gives the same relation among the moves.
Normalizing gives a convex decomposition of $`x(t)`$ into distinct
alternatives for large $`t`$ in the class, a contradiction.

Only finitely many weights are needed, uniformly in $`X,b`$. Start a
tree with an empty list of projected vectors. At a node choose a
rational $`w>0`$ satisfying [(5.6)](#pr-separate) for its list, terminating
the node if none exists. Save $`w`$, and make one child by appending
each possible vector

<a name="pr-tree"></a>

**(5.7)**

```math
z\in H^{-1}\mathbb Z^S\setminus\{0\},\qquad
                    z_i\geq-B,\qquad w\cdot z\leq0 .
```

There are finitely many choices since $`w>0`$. Along any path a later
vector cannot dominate an earlier one componentwise, by the inequalities
for the weight at the later step. An infinite path would thus violate
Dickson's lemma after translating by $`B`$ in each coordinate and
multiplying by $`H`$. Indeed an infinite sequence of nonnegative integer
vectors has an infinite componentwise nondecreasing subsequence by
successive extraction. Finite branching now implies that the tree is
finite.

If $`x`$ is a vertex, follow children corresponding to actual feasible
moves as long as possible. By [(5.6)](#pr-separate) this yields a saved
weight positive on every projected feasible move. Indeed, a feasible
move has $`v_i\geq-\gamma_i\geq-B`$ on $`S`$, so any violation appears
in [(5.7)](#pr-tree). Conversely such a
weight extends to a strictly positive weight on $`I`$ inducing the same
functional on $`V`$. Each omitted coordinate is a rational linear
function of $`v_S`$ on $`V`$, so give it a small positive weight and
subtract its contribution from the weights on $`S`$. Apply
Lemma [5.5](#pr-expose). To test a saved weight one need only check
[(5.7)](#pr-tree). Each $`z`$ has at most one lift $`g`$ by the two
injectivities. For that fixed lift, the move conditions and eventual
nonnegativity of $`x+g`$ use just linear tests and congruences. This
proves the asserted finite vertex test.

By Lemma [5.4](#pr-step), failure of $`q`$ is the disjunction over
$`0\leq y<H`$ of the existence of $`X`$ passing the vertex test with
$`X(y+q)\not\equiv0\pmod H`$. Eliminate the integer coefficients of
$`X`$ by Presburger elimination. Clear positive denominators and
replace each strict integer inequality $`a<b`$ by $`a+1\leq b`$.
Put the test in disjunctive normal form,
expanding negated congruences into the other residues. In each conjunction split
the next variable into residue classes modulo the least common multiple
of its congruence moduli. The new integer variable has only lower and
upper bounds. Splitting the numerators by the fixed denominators of
these bounds removes floors and ceilings. It remains to compare each
lower bound with each upper bound. If either list is empty, the
one-sided bounds on this integer variable can always be met.
This procedure also recovers
witnesses by back substitution. Eliminating the coefficients of $`b`$
as well tests whether any right-hand side excludes $`q`$. Testing the
positive divisors of $`H`$ in increasing order gives $`L_A(E)`$.

 □

<a name="pr-low"></a>

**Example 5.8. Two issues at low degree.** For $`E=0`$, $`A=\left(\begin{smallmatrix}2&-T\\0&1\end{smallmatrix}\right)`$
and $`b=(0,1)^{\mathsf T}`$, the unique real solution
$`(t/2,1)^{\mathsf T}`$ is integral exactly for even $`t`$.
The lattice in [(5.2)](#pr-formula) would require $`Au=0`$ and yield
no retained $`\ell`$. This shows why the degree hypothesis matters.

In the opposite direction, a feasible polynomial can require a longer period than all
the vertex lists, even after the rank test. Take $`E=0`$ and the matrix
specified by the system below in seven nonnegative variables.
The right-hand sides are arbitrary integer constants.

```math
\begin{aligned}
 T(j+j'-2w)&=b_1,& T(k+k'-2w)&=b_2,\\
 T(2u-k-j')&=b_3,& 2x-T(j+2w)-u&=d,\qquad w=c.
 \end{aligned}
```

With all right-hand sides zero, only the zero nonnegative real solution
is possible for $`t>0`$. Integer feasibility for arbitrarily large $`t`$
requires $`b_1=b_2=b_3=0`$ and $`c\geq0`$.
When $`c=0`$ the list is constant. For $`c>0`$, the labels
$`j,k\in[0,2c]`$ have the same parity, $`u=c+(k-j)/2`$, and $`x`$
is automatically positive for large $`t`$. If both labels are odd,
the point is the midpoint of two feasible alternatives. Change
$`(j,k)`$ by $`\pm(1,1)`$ for even $`t`$ and by $`\pm(1,-1)`$ for
odd $`t`$, adjusting the other variables by the equations. The labels
stay in range and the changes in $`x`$ are integral. For even labels
integrality is independent of $`t`$. Their finite list of affine
polynomials therefore generates the hull, and $`L_A(0)=1`$.
Yet for $`c=1,d=0`$ and $`b_1=b_2=b_3=0`$, the labels $`j=k=1`$
give $`x=(3T+1)/2`$, integral only for odd $`t`$. All other coordinates
are constant, so $`M_\ell`$ has just one nonzero column and full rank.

<a name="sec-channels"></a>

## 6. One left inverse for several incoming maps

Suppose a signal from $`F_i`$ is embedded in $`E_i`$ by $`Y_i`$. A
linear map back to $`F_i`$ must recover this signal exactly. It also acts
on contributions from several other sources. Allowing a separate map
for each contribution would change the answer. For instance, in one
group with $`Y=e_1`$ and incoming columns $`e_1+e_2,e_1-e_2`$, the
minimum sum of squared responses is $`2`$, whereas two separate left
inverses can annihilate their respective columns.

Take a finite set of groups. All spaces are finite-dimensional inner
product spaces over $`\mathbb R`$ or $`\mathbb C`$. Let $`r=\sum_i\dim F_i>0`$.
Each $`Y_i:F_i\to E_i`$ is injective. For each ordered pair $`i,j`$
take finitely many maps $`B_{ija}:F_j\to E_i`$, possibly none. Loops
are allowed. For a tuple of matrices $`X=(X_j)`$ on the $`F_j`$, set

```math
C_i(X)=\sum_{j,a}B_{ija}X_jB_{ija}^*,\qquad
 \Phi_D(X)_i=D_iC_i(X)D_i^*,\qquad D_iY_i=I_{F_i}.
```

Write $`\tau(X)=\sum_i\operatorname{tr}X_i`$. The order is the
positive semidefinite order in each block. Take the maximum operator
norm on tuples and its induced norm on maps. Spectral radii refer to the
full matrix spaces, with complexification if needed.

<a name="thm-channels"></a>

**Theorem 6.1. Optimal common left inverses.** Both extrema in the following equality are attained.

<a name="ch-opt"></a>

**(6.1)**

```math
\min_D\rho(\Phi_D)
  =\max\{u\ge0:\ \exists X\succeq0,\ \tau(X)=1,\
              C_i(X)\succeq uY_iX_iY_i^*\ \text{for all }i\}
  =:\lambda .
```

For $`u>0`$, the inequality $`\lambda<u`$ holds exactly when there
exist $`H_i\succeq0`$ such that

<a name="ch-dual"></a>

**(6.2)**

```math
uY_j^*H_jY_j-\sum_{i,a} B_{ija}^*H_iB_{ija}\succ0
 \quad\text{for all }j .
```

A strict inequality is vacuous on a zero-dimensional space. If
$`\lambda>0`$, some optimal $`D`$ satisfies, for a fixed constant $`c`$,

```math
\|\Phi_D^k\|\le c(1+k)^{2r-2}\lambda^k \qquad (k\ge0).
```

The exponent $`2r-2`$ is sharp.

The right side of [(6.1)](#ch-opt) is the reciprocal of the weak
Collatz–Wielandt quotient for the ordered pair
$`X\mapsto (Y_iX_iY_i^*)_i,\ X\mapsto(C_i(X))_i`$, with the extended
value convention of [[8](#ref-Friedland)]. The main issue in passing to the
left side is attainment when the limiting quadratic forms are singular.

*Proof.* Denote the maximum on the right by $`\lambda`$. It exists since $`0`$
is feasible, normalized positive tuples form a compact set and
$`\sum_i\operatorname{tr}(Y_iX_iY_i^*)`$ has a positive minimum there.
Any feasible pair satisfies $`\Phi_D(X)\succeq uX`$ for every $`D`$.
Iteration gives the required lower bound.

For $`u>\lambda`$, the compact convex set of tuples
$`(C_i(X)-uY_iX_iY_i^*)_i`$ over normalized $`X\succeq0`$ misses the
positive cone. Strict separation for the real trace pairing gives a
functional nonnegative on the cone and strictly negative on this set.
By self-duality it has coefficients $`H_i\succeq0`$. Testing rank-one
projections in each block gives [(6.2)](#ch-dual). Conversely, pairing
[(6.2)](#ch-dual) with a feasible $`X`$ at $`u`$ gives a contradiction.

Put $`Z_i=Y_i^*H_iY_i`$. At a strict solution $`Z_i\succ0`$, and
$`D_i=Z_i^{-1}Y_i^*H_i`$ satisfies

```math
D_i^*Z_iD_i
 =H_i^{1/2}\Pi_{\operatorname{im}(H_i^{1/2}Y_i)}H_i^{1/2}
 \preceq H_i,\qquad
 \Phi_D^*(Z)\preceq u' Z
```

for some $`0\le u'<u`$. Here $`\Pi`$ denotes orthogonal projection.
After the change of coordinates given by $`Z_i^{1/2}`$, the adjoint
takes the identity tuple to at most $`u'`$ times itself. For a map
formed by sums of $`A X_j A^*`$, its norm is its value at the identity
in norm. Indeed, concatenate the incoming blocks into a row and insert
the block diagonal matrix of the $`X_j`$, repeating entries as needed.
This works on all matrices, and proves $`\rho(\Phi_D)\le u'`$.

To attain the endpoint, argue by induction on $`r`$, with the empty
system trivial. Delete zero input groups and shrink each $`E_i`$ to the
span of the images of $`Y_i`$ and its incoming maps. Left inverses
extend by zero on a complement. Normalize the strict certificates by
$`\sum_i\operatorname{tr}H_i=1`$ and take a subsequence as
$`u\downarrow\lambda`$. The limits satisfy

<a name="ch-limit"></a>

**(6.3)**

```math
\sum_{i,a}B_{ija}^*H_iB_{ija}\preceq\lambda Z_j,\qquad
 Z_j=Y_j^*H_jY_j\succeq0 .
```

Some $`Z_j\ne0`$, since otherwise every $`H_i`$ annihilates the
spanning images just specified. Write $`K_i=\ker Z_i,\ N_i=\ker H_i`$.
Positivity gives $`Y_i^{-1}N_i=K_i`$ and $`B_{ija}K_j\subseteq N_i`$.

The restricted problem on $`K_i\to N_i`$ has smaller total input
dimension. If all $`K_i`$ vanish, take the zero maps $`D_i^0`$.
Otherwise the lower certificates of this problem extend by zero, so
its optimum is at most $`\lambda`$. Take optimal left inverses
$`D_i^0`$ there by induction. On the
quotients by $`K_i,N_i`$, the forms in [(6.3)](#ch-limit) are positive
definite and the weighted construction above gives left inverses
$`\overline D_i`$ with the non-strict adjoint inequality at $`\lambda`$.
On $`N_i+Y_i F_i`$ put

```math
D_i(n+Y_if)=D_i^0 n+f.
```

This is well defined by $`N_i\cap Y_iF_i=Y_iK_i`$ and induces
$`\overline D_i`$ on this part of the quotient. Lift the remaining
quotient values on a complement.

In splittings adapted to $`K_i`$, each $`D_iB_{ija}`$ is block upper
triangular. On the four matrix blocks the induced map is again block
upper triangular. The two diagonal-corner actions $`\Phi_0,\Phi_1`$
have spectral radii at most $`\lambda`$. For either off-diagonal
action $`\mathcal M`$, concatenate products along paths of length
$`k`$ ending at a given group. Row multiplication on the two sides gives

```math
\|\mathcal M^k\|\le
 \|\Phi_0^k(\mathbf I_0)\|^{1/2}\|\Phi_1^k(\mathbf I_1)\|^{1/2}.
```

Taking $`k`$-th roots proves the desired spectral bound, including
$`\lambda=0`$.

Assume $`\lambda>0`$. Iterating the kernel and quotient construction
gives a common triangular filtration with $`s\le r`$ levels, since
each nonzero quotient removes at least one dimension. Choose adapted
coordinates $`S_i`$ in which the positive forms on the successive
quotients are identities. Write $`\mathcal S(X)_i=S_iX_iS_i^*`$ and
$`\Psi=\mathcal S\Phi_D\mathcal S^{-1}`$. For an edge
$`e=(i,j,a)`$ from $`j`$ to $`i`$, put $`A_e=S_iD_iB_{ija}S_j^{-1}`$
and $`A_e^{qp}=P_{i,q}A_eP_{j,p}`$, using the coordinate projection
$`P_{i,q}`$ onto level $`q`$ in group $`i`$. We have $`A_e^{qp}=0`$
for $`q>p`$. For each source $`j`$ and $`q\le p`$,

```math
\sum_{e:\,j\to *}(A_e^{qp})^*A_e^{qp}
 \preceq c_{qp}P_{j,p},\qquad c_{pp}=\lambda,\quad c_{qp}=b\ (q<p).
```

The diagonal bound is the adjoint inequality on each successive
quotient, with its own threshold at most $`\lambda`$. Finiteness
gives a common $`b>0`$ for the remaining blocks.

For a path $`\gamma=(e_1,\ldots,e_k)`$, $`k\ge1`$, expand

```math
A_\gamma=A_{e_k}\cdots A_{e_1}=\sum_\alpha T_{\gamma,\alpha},
 \qquad T_{\gamma,\alpha}
 =A_{e_k}^{p_kp_{k-1}}\cdots A_{e_1}^{p_1p_0},
```

where $`\alpha=(p_0\ge\cdots\ge p_k)`$ ranges over level sequences.
If $`\alpha`$ has $`h`$ strict drops, summing first over the last
edge and then backwards gives

```math
\sum_{\gamma:\,j\to *}T_{\gamma,\alpha}^*T_{\gamma,\alpha}
 \preceq b^h\lambda^{k-h}P_{j,p_0}.
```

Taking traces and summing over $`j`$ bounds
$`\sum_\gamma\|T_{\gamma,\alpha}\|_F^2`$ by $`r b^h\lambda^{k-h}`$,
where $`\|\cdot\|_F`$ is the Frobenius norm. There are
$`\binom{s}{h+1}\binom{k}{h}`$ such sequences, determined by the
levels visited and the drop times.

Since $`\Psi^k(\mathbf I)_i=\sum_{\gamma:\,*\to i} A_\gamma A_\gamma^*`$,
the identity-tuple formula and the triangle inequality in the direct
sum of the Frobenius spaces indexed by paths give

```math
\begin{aligned}\|\Psi^k\|^{1/2}
 &\le \tau(\Psi^k(\mathbf I))^{1/2}
 =\Big(\sum_\gamma\|A_\gamma\|_F^2\Big)^{1/2}\\
 &\le\sum_\alpha\Big(\sum_\gamma\|T_{\gamma,\alpha}\|_F^2\Big)^{1/2}\\
 &\le\sqrt r\,\lambda^{k/2}
 \sum_{h=0}^{s-1}\binom{s}{h+1}\binom{k}{h}(b/\lambda)^{h/2}.\end{aligned}
```

The last sum is $`O((1+k)^{s-1})`$. Squaring and using
$`\|\Phi_D^k\|\le\|\mathcal S^{-1}\|\|\mathcal S\|\|\Psi^k\|`$
proves the claim, with $`k=0`$ covered by increasing the constant.
For one group, $`Y=I`$ and one unipotent Jordan block of size $`r`$
give $`\|\Phi_D^k\|=\|B^k\|^2`$ of order $`(1+k)^{2r-2}`$.

 □

### 6.1. Mixed tensor ranks

Here is an application in which the matrices can be chosen freely once
their images are specified. For nonzero subspaces $`U_i\subseteq E`$, set

```math
\omega(U)=\max_{0\ne V\subseteq E}
 \frac{\sum_i\dim(V\cap U_i)}{\dim V}.
```

There are only finitely many dimension tuples. Such intersection ratios
also occur in stability questions for subspace configurations
[[9](#ref-Hu)]. Choose isomorphisms $`Y_i:F_i\to U_i`$, viewed as
injections into $`E`$. Use one incoming map $`B_{ij}=Y_j`$ for each
$`j\ne i`$ and no loops.

<a name="ch-mixed"></a>

**Corollary 6.2.** In this system $`\lambda=\omega(U)-1`$. For a second family
$`V_i\subseteq E'`$ of nonzero subspaces with the same index set, put
$`T_i=U_i\otimes V_i`$. Then

```math
\begin{aligned}\omega(T)-1 &\le (\omega(U)-1)(\omega(V)-1),\\
 \dim\sum_i T_i &\ge
 \frac{\sum_i \dim U_i\dim V_i}
 {1+(\omega(U)-1)(\omega(V)-1)} .\end{aligned}
```

*Proof.* For a maximizing certificate in [(6.1)](#ch-opt) set
$`S_i=Y_iX_iY_i^*, S=\sum_iS_i`$. Then
$`(1+\lambda)S_i\preceq S`$. On $`L=\operatorname{im}S`$, let
$`R_i=S^{-1/2}S_iS^{-1/2}`$. These positive matrices sum to $`I_L`$
and satisfy $`R_i\preceq I_L/(1+\lambda)`$. Therefore
$`(1+\lambda)\operatorname{tr}R_i\le\operatorname{rank}R_i \le\dim(U_i\cap L)`$. Summing gives
$`(1+\lambda)\dim L\le\sum_i\dim(U_i\cap L)`$.

Conversely fix any left inverses and set $`P_i=Y_iD_i`$.
The map $`\mathcal T(X)=\sum_iP_iXP_i^*`$ factors through the tuple
$`(D_iXD_i^*)_i`$. The composition in reverse order is $`I+\Phi_D`$.
Thus $`\rho(\mathcal T)\le1+\rho(\Phi_D)`$ by equality of nonzero
spectra. For $`a>\rho(\mathcal T)`$ the convergent series
$`H=\sum_{k\ge0}a^{-k}(\mathcal T^*)^k(I)`$ gives
$`\sum_iP_i^*HP_i\prec aH`$. On any subspace $`V`$, sum the quadratic
forms over an $`H`$-orthonormal basis. Each summand contributes at
least $`\dim(V\cap U_i)`$, by adapting the basis separately to this
intersection, where $`P_i`$ acts identically. Letting $`a`$ decrease
and choosing optimal inverses gives the reverse bound.

Use tensor products of the optimal inverses for the two families.
The new off-diagonal maps are the tensor products of the corresponding
old maps. For a system with path products $`A_\gamma`$, the sum over
length $`k`$ paths of $`\|A_\gamma\|_F^2`$ equals
$`\tau(\Phi_D^k(\mathbf I))`$. Its $`k`$-th root therefore tends to
$`\rho(\Phi_D)`$, by norm equivalence and the identity-tuple formula.
For the tensor system the path sum is bounded by the product of the
two path sums, since it only uses matching paths. This proves the first
inequality. Apply the definition of $`\omega(T)`$ to the whole span
to get the second.

 □

### 6.2. Finite time and a singular endpoint

For a positive semidefinite $`C`$ and an injection $`Y`$ define

```math
S_Y(C)=\max\{Q\succeq0:YQY^*\preceq C\}=\min_{DY=I}DCD^* .
```

The extrema are in the semidefinite order. This is the shorted
operator in coordinates [[1](#ref-Shorted)]. By a change of basis put
$`Y=(I,0)^t`$ and write $`C=\left(\begin{smallmatrix} A&B\\B^*&L\end{smallmatrix}\right)`$.
Since $`\ker L\subseteq\ker B`$, elimination gives
$`Q=A-BL^\dagger B^*`$ and $`D=(I,-BL^\dagger)`$, with $`\dagger`$
the Moore–Penrose inverse. In fact $`C-YQY^*\succeq0`$, and
congruence by any left inverse bounds any feasible $`Q`$ from above.
The same elimination gives
$`\operatorname{im} S_Y(C)=Y^{-1}(\operatorname{im}C)`$.

<a name="ch-time"></a>

**Proposition 6.3.** Set $`\mathcal G(X)_i=S_{Y_i}(C_i(X))`$ for $`X\succeq0`$.
One sequence of choices, depending on $`X`$, attains the order minimum

```math
\mathcal G^k(X)=\min_{D(1),\ldots,D(k)}
 \Phi_{D(k)}\cdots\Phi_{D(1)}(X)
```

for every prefix. With $`m_k=\|\mathcal G^k(\mathbf I)\|`$ we have
$`\lim_{k\to\infty}m_k^{1/k}=\lambda`$.
If $`\lambda=0`$, the shortest time to annihilate every path product is
the first $`k`$ at which every space $`K_i^k`$ below vanishes.

```math
K_i^0=F_i,\qquad M_i^k=\sum_{j,a}B_{ija}K_j^k,\qquad
 K_i^{k+1}=Y_i^{-1}M_i^k.
```

This time is at most $`r`$ and can be attained by fixed left inverses.

*Proof.* The maximum description gives monotonicity. At each step the minimum
description supplies simultaneous minimizers for all groups, so
induction proves the prefix assertion. Normalize a maximizing lower
certificate to have norm one. It lies below $`\mathbf I`$, and its
image under every choice dominates $`\lambda`$ times itself. Thus
$`m_k\ge\lambda^k`$. The opposite bound on the root limit follows by
repeating a fixed optimal choice.

The image formula gives $`K_i^k=\operatorname{im}\mathcal G^k(\mathbf I)_i`$.
Every choice produces an image containing this one, since
$`0\preceq A\preceq B`$ implies $`\ker B\subseteq\ker A`$.
The spaces decrease. If they
stabilize at a nonzero tuple, take $`X_i`$ to be the projections onto
the stable $`K_i`$. Then $`C_i(X)`$ has image containing $`Y_i K_i`$,
so $`C_i(X)\succeq uY_iX_iY_i^*`$ for a common $`u>0`$, impossible
when $`\lambda=0`$. Hence at most $`r`$ strict drops suffice.
Start with the prescribed inverse on $`Y_iF_i`$. Add the spaces
$`M_i^k`$ from smallest to largest, sending each added complement to
zero. At each extension the intersection is

```math
(M_i^{k+1}+Y_iF_i)\cap M_i^k=M_i^{k+1}+Y_iK_i^{k+1}.
```

Its specified image lies in $`K_i^{k+1}`$ and contains that space.
Extend by zero on a final complement. These fixed inverses realize the
claimed images at every step. A single nilpotent Jordan block with
$`Y=I`$ shows sharpness.

 □

**Example 6.4.** For two scalar groups let the update be
$`(x,y)\mapsto (d^2x+(1-d)^2y,y/9)`$, with real $`d`$. Take
$`Y_1=(1,1)^t`$, incoming columns $`e_1,e_2`$ from the two groups,
and $`Y_2=1`$ with a single loop $`1/3`$. Starting at $`(1,1)`$, the
two consecutive minima are $`(1/2,1/9)`$ and $`(1/11,1/81)`$.
Minimizing the first coordinate gives $`xy/(x+y)`$, strictly increasing
in $`x`$ for $`y>0`$, so equality at step two forces $`d=1/2`$
followed by $`d=2/11`$. In fact for a fixed choice the first
coordinate after two steps exceeds $`1/11`$ by

```math
2d^2(d-1/2)^2+\frac{11}{18}(d-2/11)^2>0 .
```

Thus no fixed choice attains that two-step norm.
The fixed choice $`d=0`$ does attain the optimal spectral radius $`1/9`$.

<a name="sec-gap"></a>

## 7. An application to gaps below one

The modulus $`B^{s-1}`$ in [(4.4)](#fi-pencil) has an arithmetic
counterpart. We give the direct argument since it also explains why
the signs of the coefficients matter after polynomial interpolation.

Choose distinct integers $`t_1,\ldots,t_s`$, $`s\ge2`$, and put

```math
\gamma_i=\prod_{j\ne i}(t_i-t_j),\qquad
 \Gamma=\operatorname{lcm}_i|\gamma_i| .
```

For integers $`A,B`$ with $`B>0`$ and $`n_i=A-t_iB\ge2`$,
put $`Q=\prod_i n_i`$. We look for nonnegative integer $`k_i`$
with $`\sum_i k_i/n_i<1`$. The positive numerator
$`h=Q(1-\sum_i k_i/n_i)`$ is an integer.

<a name="gap-transfer"></a>

**Proposition 7.1.** Replace $`A`$ by $`\widetilde A=A+\Delta B^{s-1}`$, where
$`\Gamma\mid\Delta`$, and suppose all $`\widetilde n_i\ge2`$.
For every $`0<h\le\min_i\{n_i,\widetilde n_i\}`$ there is a bijection
between the two sets of representations of numerator $`h`$.
In particular, if the smaller of the two minimum positive numerators
is in this range, the minima agree.

*Proof.* Since $`Q/n_i\equiv\gamma_i B^{s-1}\pmod{n_i}`$, each number

```math
M_i=\frac{h+\gamma_i B^{s-1}k_i}{n_i}
```

is an integer. Partial fractions, or evaluation of the Lagrange
formula for the constant polynomial one, give
$`\sum_i1/(\gamma_i n_i)=B^{s-1}/Q`$.
Thus the sum condition is equivalent to $`\sum_i M_i/\gamma_i=B^{s-1}`$.
Keeping the $`M_i`$ fixed replaces $`k_i`$ by
$`\widetilde k_i=k_i+(\Delta/\gamma_i)M_i`$, still integral.
When $`\gamma_i>0`$, nonnegativity on either side means $`M_i\ge1`$.
When $`\gamma_i<0`$, it means $`M_i\le0`$.
Indeed a smallest denominator in either row occurs at the largest
$`t_i`$, where $`\gamma_i>0`$. For $`\gamma_i<0`$ the two
denominators are therefore strictly greater than $`h`$.
The sum is below one,
so the upper bounds $`k_i<n_i`$ follow. The inverse uses $`-\Delta`$.

 □

**Example 7.2.** With $`t_i=0,1,2`$, $`A=7`$, $`B=1`$, the vector $`(3,1,2)`$
has numerator one for denominators $`(7,6,5)`$. Its vector of
$`M_i`$ is $`(1,0,1)`$. Taking $`\Delta=2`$ gives $`(4,1,3)`$
for denominators $`(9,8,7)`$. The gaps are $`1/210`$ and $`1/504`$.

Suppose now that $`A,B\in\mathbb Z[T]`$ and the same inequalities
hold for all large integers $`T`$. Define

```math
n_i(T)=A(T)-t_iB(T),\qquad Q(T)=\prod_i n_i(T),\qquad
 \mathcal R=(Q/n_1,\ldots,Q/n_s,1).
```

The integer solutions of

```math
\mathcal R(k_1,\ldots,k_s,z)^t=Q-1,\qquad k_i,z\ge0
```

are precisely the representations with $`h=z+1`$.
The row has positive entries for large parameters, so
[(5.1)](#pr-bounded) holds. Theorem [5.1](#thm-period) with
$`E=\deg Q`$ supplies a period $`L_{\mathcal R}(E)`$ for the
vertex list. Minimizing $`z`$ over that list gives the minimum
positive numerator after adding one. On each residue class a finite
list of polynomials has an eventual ordering. Hence the minimum has
an eventual polynomial description on those classes, possibly with
a shorter period. This argument concerns the strict inequality throughout.

## Contributions and scope of review

ZougeKanade initiated the project, selected its direction and directed
the research. Zouge Mathematics is the project name. AI agents working
in OpenAI Codex developed the mathematical arguments, explored examples,
prepared the text and carried out internal checks. Kimi K3.2 Flash,
via OpenCode Go, gave two successive readings of an earlier draft.
The first used an unsigned copy. The second used the same text with
additional context and computational examples. We evaluated the
comments and revised the proofs. The reports concern the earlier
draft only. The work grew out of
research on reciprocal subsums. Earlier discussions of that problem
and the cited literature provide context. The statements here are
limited to their explicit hypotheses. No claim of priority, solution
of Erdős problem #312, independent human peer review or formal
verification is made.

<a name="refs"></a>

## References

<a name="ref-Shorted"></a>

**[1]** W. N. Anderson, Jr. and G. E. Trapp.
[Shorted operators. II](https://doi.org/10.1137/0128007).
*SIAM J. Appl. Math.* **28** (1975), 60–71.

<a name="ref-BallicoCossidente"></a>

**[2]** E. Ballico and A. Cossidente.
[On the homogeneous ideal of unreduced projective schemes](https://mathematica-pannonica.ttk.pte.hu/articles/mp07-1/mp07-1-131-146.pdf).
*Mathematica Pannonica* **7** (1996), 131–146.

<a name="ref-BTV"></a>

**[3]** A. Barg, I. Tamo and S. Vlăduţ.
*Locally recoverable codes on algebraic curves*.
[arXiv:1603.08876](https://arxiv.org/abs/1603.08876).

<a name="ref-Bober"></a>

**[4]** J. Bober, D. Fretwell, G. Martin and T. D. Wooley.
*Smooth values of polynomials*.
[arXiv:1710.01970](https://arxiv.org/abs/1710.01970).

<a name="ref-BGW"></a>

**[5]** T. Bogart, J. Goodrick and K. Woods.
*Parametric Presburger arithmetic: logic, combinatorics, and quasi-polynomial behavior*.
[arXiv:1608.08520](https://arxiv.org/abs/1608.08520).

<a name="ref-AH"></a>

**[6]** M. C. Brambilla and G. Ottaviani.
*On the Alexander–Hirschowitz theorem*.
[arXiv:math/0701409](https://arxiv.org/abs/math/0701409).

<a name="ref-DuursmaPark"></a>

**[7]** I. M. Duursma and S. Park.
*Coset bounds for algebraic geometric codes*.
[arXiv:0810.2789](https://arxiv.org/abs/0810.2789).

<a name="ref-Friedland"></a>

**[8]** S. Friedland.
*The Collatz–Wielandt quotient for pairs of nonnegative operators*.
[arXiv:1710.07402](https://arxiv.org/abs/1710.07402).

<a name="ref-Hu"></a>

**[9]** Y. Hu.
*Stable configurations of linear subspaces and quotient coherent sheaves*.
[arXiv:math/0401260](https://arxiv.org/abs/math/0401260).

<a name="ref-Mumford"></a>

**[10]** D. Mumford. *Abelian Varieties*.
Tata Institute of Fundamental Research Studies in Mathematics, vol. 5.
Oxford University Press, 1970.

<a name="ref-NagelTrok"></a>

**[11]** U. Nagel and B. Trok.
*Segre's regularity bound for fat point schemes*.
[arXiv:1611.06279](https://arxiv.org/abs/1611.06279).

<a name="ref-Shen"></a>

**[12]** B. Shen.
*Parametrizing an integer linear program by an integer*.
[arXiv:1510.01343](https://arxiv.org/abs/1510.01343).

<a name="ref-SilvermanAEC"></a>

**[13]** J. H. Silverman.
[*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6).
Second edition, Graduate Texts in Mathematics 106. Springer, 2009.

<a name="ref-Streng"></a>

**[14]** M. Streng.
[Divisibility sequences for elliptic curves with complex multiplication](https://msp.org/ant/2008/2-2/ant-v2-n2-p04-p.pdf).
*Algebra Number Theory* **2** (2008), 183–208.
