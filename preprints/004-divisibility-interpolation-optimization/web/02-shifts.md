[Zouge Mathematics 004](../README.md) · [← Section 1](../Manuscript.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md) · [Section 3 →](03-normal.md)

<a name="sec-shifts"></a>

# 2. Divisors near the square root at seven shifts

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
composition, see [[4](07-gaps.md#ref-bober)].

<a name="thm-shifts"></a>

**Theorem 2.1.** Let $`1\le r\le 7`$, let $`a_1,\ldots,a_r`$ be distinct integers, and
let $`L_1,\ldots,L_r`$ be positive integers.  The condition

<a name="sh-compatibility"></a>

**(2.1)**

```math
\gcd(L_i,L_l)\mid a_i-a_l \qquad (i\ne l)
```

is necessary and sufficient for the following assertion.
For every $`\lambda_1,\ldots,\lambda_r\gt 0`$ and $`\epsilon\gt 0`$, there
are constants $`\lambda_i'\gt 0`$ with
$`\lvert\lambda_i'-\lambda_i\rvert\lt \epsilon`$, a strictly increasing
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
elliptic curve [[13](07-gaps.md#ref-silvermanaec), Chs. IV and VII].

<a name="sh-four"></a>

**Lemma 2.3.** Let $`b_0\lt b_1\lt b_2\lt b_3`$ be integers, and let $`g\gt 0`$ be an integer
dividing their differences.  Write $`a,b,c`$ for the three positive
differences from $`b_0`$, in increasing order, divided by $`g`$.
On the curve

```math
E_0\colon y^2=(x+bc)(x+ca)(x+ab)
```

put $`P=(0,abc)`$.  The point $`P`$ has infinite order if $`a+b+c`$
is odd.  For fixed $`0\lt a\lt b`$, it also has infinite order for every
sufficiently large integer $`c`$.

Whenever $`P`$ has infinite order, there are rational numbers
$`C,D,t_0,\ldots,t_3`$ satisfying

<a name="sh-squares"></a>

**(2.3)**

```math
b_i=C+D t_i^2,\qquad D=b_0-C\gt 0,\qquad t_i\gt 0,\qquad t_0=1,
```

where $`C`$ may be chosen in any prescribed nonempty open interval in
$`(-\infty,b_0)`$.  One may simultaneously require $`1/D`$ to be
arbitrarily small at a prescribed finite set of finite places and
$`D/D_*`$ to be a nonsquare in $`\mathbb Q`$ for one given
$`D_*\in\mathbb Q_{\gt 0}`$.

*Proof.* The roots of the cubic are distinct.  On this integral model a rational
point with nonintegral $`x`$-coordinate has infinite order.  Indeed,
at a prime $`p`$ with $`v_p(x)\lt 0`$ the parameter $`z=-x/y`$ at the
identity has $`v_p(z)=-v_p(x)/2\gt 0`$.  In this formal group negation
sends $`z`$ to $`-z`$, so the multiplication series is odd and
$`[p](z)=pz+z^3 H(z)`$ with $`H\in\mathbb Z_p[[z]]`$.
Thus $`v_p([p](z))=v_p(z)+1`$, including when $`p=2`$.
Iteration gives infinitely many distinct points.

The tangent at $`P`$ gives

```math
x(2P)=\frac{(a+b+c)^2}{4}-(ab+bc+ca),
```

which proves the parity assertion.  For the other assertion put
$`d=c-a-b\gt 0`$ and $`w=x+ab`$.  Then $`w(2P)=d^2/4`$.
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
For $`u\gt 0`$ their positive square roots give [(2.3)](#sh-squares) with
$`D=g/u`$ and $`C=b_0-D`$.

At the specified finite places take $`2mP`$ sufficiently close to the
identity.  This makes $`u`$ arbitrarily small there.  These requirements
hold for all multiples $`m`$ of some positive integer, since each
$`E_0(\mathbb Q_p)`$ is compact with arbitrarily small open subgroups.
For the square class, choose a further odd prime $`p`$ of good reduction
at which $`abc,g,D_*`$ are units.  Take one such multiple $`m_0\gt 0`$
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
$`D_\nu\gt 0`$ and $`D_2/D_1`$ a nonsquare.  There are positive rational
numbers $`X_0,Y_0,t_i`$ and positive integers $`k_0,\ell_i`$ such that

<a name="sh-anchor"></a>

<a name="sh-fit"></a>

**(2.4)** **(2.5)**

```math
\begin{aligned}k_0&=F_1(X_0)=F_2(Y_0)\gt \max_i a_i,\qquad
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
interval.  Also, for fixed $`L\gt 0`$ and any such interval $`I`$,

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
avoiding all $`L_l`$, with all six primes distinct.  Fix $`B\gt 0`$
sufficiently large and choose
$`\ell_i=L_i p_i^{u_i}q_i^{v_i}`$ with $`\ell_i/B\in I_i`$.
Replacing $`L_i`$ by $`\ell_i`$ in this group preserves
[(2.1)](#sh-compatibility).  Let $`M`$ be the least common multiple of
the resulting seven moduli.  The generalized Chinese remainder theorem
gives an integer $`k_*`$ congruent to each shift modulo its modulus.

*Fixing the first polynomial.*
Write $`b_0`$ for the smallest shift in the first group.
By Lemma [2.3](#sh-four) take $`F_1`$ representing these four shifts,
with $`C_1\lt \min_i a_i`$ and $`1/(4D_1)=m/n`$ in lowest terms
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
$`\lvert x^2-\lambda_i\rvert\lt \epsilon`$.  Use Lemma [2.4](#sh-base)
and write $`D_2/D_1=d/s^2`$ with $`d,s`$ positive integers and
$`d`$ nonsquare.

Choose a unit $`\eta\gt 1`$ of norm one in $`\mathbb Z[\sqrt d]`$.
For completeness, the pigeonhole principle applied to the fractional
parts of $`n\sqrt d`$, $`0\le n\le H`$, gives infinitely many positive
integer pairs $`x,y`$ with $`\lvert x-y\sqrt d\rvert\lt 1/y`$ as
$`H\to\infty`$.  Their nonzero integer norms $`x^2-dy^2`$ are bounded.
Choose two distinct pairs with the same norm $`b`$ and the same
residues modulo $`\lvert b\rvert`$.  Dividing the larger $`x+y\sqrt d`$
by the smaller gives the required unit, since multiplication by the
conjugate of the denominator makes both numerator coefficients
divisible by $`b`$.

For an integer $`N\gt 0`$ to be fixed, define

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

To preserve these conditions, choose an integer $`T\gt 0`$ clearing the
two coefficients of $`A`$ and all slopes in [(2.8)](#sh-factors).
Let $`M`$ be any positive multiple of all $`L_i`$.  In the finite ring
$`\mathbb Z[\sqrt d]/(T^2M)`$ the image of $`\eta`$ is a unit, so
choose $`N\gt 0`$ with $`\eta^N\equiv 1\pmod{T^2M}`$.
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
see [[14](07-gaps.md#ref-streng), Section 3]. The selection below fixes the
ideals and varies the point.  The local reduction and canonical height
facts used here are standard [[13](07-gaps.md#ref-silvermanaec), Chs. VII and VIII].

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
integer shifts $`a_i`$.  For each $`i`$ let $`m_i\gt 0`$ be an integer
with $`\gcd(m_i,m_l)\mid a_i-a_l`$ for all $`i\ne l`$, and prescribe a
finite nonempty list of positive real numbers $`\xi_{i,t}`$.
For every $`\epsilon\gt 0`$ and every finite set of rational primes,
there exist positive constants $`\xi'_{i,t}`$ with
$`\lvert\xi'_{i,t}-\xi_{i,t}\rvert\lt \epsilon`$ and a sequence of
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
the orbit. The only forbidden constant is zero, whereas $`c_i/L_i\lt 0`$.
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
    \prod_{\pi\in\mathcal P_\alpha}\left(1-\frac{1}{\mathrm N\pi}\right)\gt 0.
```

The coefficient is independent of the string within the group.

*Allocation.*
Let $`X_i=\sum_t\xi_{i,t}`$.  First choose $`J_i`$ so large that
$`n_i=2^{J_i-1}`$ can be partitioned into positive integers $`b_{i,t}`$
with $`\lvert X_i b_{i,t}/n_i-\xi_{i,t}\rvert\lt \epsilon/2`$, by rounding
the proportions $`\xi_{i,t}/X_i`$.  After choosing the primes take
$`\lambda_i=2X_i/(n_i\gamma_i\widehat h(B))`$ in
Theorem [2.1](#thm-shifts), with its accuracy small enough that

```math
\xi'_{i,t}=\tfrac12 b_{i,t}\gamma_i\lambda_i'\widehat h(B)
 \quad\text{satisfies}\quad
 \lvert\xi'_{i,t}-X_i b_{i,t}/n_i\rvert\lt \epsilon/2
```

for every pair.  Multiply disjoint groups of $`b_{i,t}`$ factors
$`M_\sigma`$ to form $`M_{i,t}`$.  Their supports are disjoint by
construction, and [(2.2)](#sh-balance) gives the claimed errors.

 □

---

[← Section 1](../Manuscript.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md) · [Section 3 →](03-normal.md)
