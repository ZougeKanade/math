[Zouge Mathematics 004](../README.md) · [← Section 4](04-fibres.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md) · [Section 6 →](06-channels.md)

<a name="sec-period"></a>

# 5. Least common periods of parametric integer hulls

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
P_t(b)=\mathrm{conv}\{x\in\mathbb Z_{\geq 0}^s:A(t)x=b(t)\}.
```

A positive integer $`h`$ is a *period* for $`b`$ if on each residue
class modulo $`h`$ the vertices of $`P_t(b)`$ are eventually the values
of a fixed finite set of vectors in $`\mathbb Q[T]^s`$. We allow the
empty set and always use the original parameter $`T`$.

For fixed data such descriptions are known from one-parameter integer
programming and parametric Presburger arithmetic [[12](07-gaps.md#ref-Shen), [5](07-gaps.md#ref-BGW)].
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
T^j a_i(T),\qquad 1\leq i\leq s,\quad 0\leq j\lt \ell_i,
```

with zeros appended as needed. Thus $`M_\ell`$ represents $`u\mapsto Au`$
on vectors with $`\deg u_i\lt \ell_i`$. Put $`I_\ell=\{i:\ell_i\gt 0\}`$ and
$`c_i(u)=[T^{\ell_i-1}]u_i`$ for $`i\in I_\ell`$, and define

```math
\Lambda_\ell=
   \{u\in\mathbb Q[T]^s:\deg u_i\lt \ell_i,\quad
                   Au\in\mathbb Z[T]^r,\quad \deg(Au)\lt E\}.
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
               i\in I_\ell,\ 0\leq a\lt \ell_i}}{\mathrm{lcm}}
  \mathrm{den}\bigl(u_i(a)\bigr).
```

Here $`a`$ runs over integers, $`\mathrm{den}`$ is the positive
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
   \qquad \deg f\lt E,\quad\deg g\lt E-ph,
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
$`\deg u_i\lt \ell_i`$ and $`Au`$ has integer coefficients. Put

```math
H=\mathrm{lcm}\{e_\ell:0\leq\ell_i\leq D,\quad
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
$`\deg g_i\lt \ell_i`$. For large $`t`$ a vertex must have
$`x_i\lt |g_i(t)|`$ for some $`i`$, since otherwise $`x\pm g(t)`$ are
distinct feasible points. Branch over these indices, decreasing
$`\ell_i`$ by one with a suitable new constant $`C_i`$. This produces a
finite cover of all vertices by bounds with $`M_\ell`$ injective.

For each such bound write

```math
x_i=k_i t^{\ell_i}+\sum_{j\lt \ell_i}z_{ij}t^j,\qquad
 0\leq k_i\leq C_i,\quad 0\leq z_{ij}\lt t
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
   (0\leq y\lt H,\ x\in\mathcal V_y(b)).
```

*Proof.* If $`q`$ is a period, refining both descriptions modulo
$`\mathrm{lcm}(q,H)`$ gives $`\mathcal V_y(b)=\mathcal V_{y+q}(b)`$.
Since $`Hx`$ has integral coefficients, integrality on the latter class
implies [(5.3)](#pr-shift), including at the indicated small argument.

Conversely, each $`x\in\mathcal V_y(b)`$ satisfies $`Ax=b`$ identically
and is eventually nonnegative. By [(5.3)](#pr-shift) it is feasible on the
next class $`y+q`$ for large parameters. Consequently,

```math
\mathrm{conv}\{x(T):x\in\mathcal V_y(b)\}
  \ \subseteq\
  \mathrm{conv}\{x(T):x\in\mathcal V_{y+q}(b)\}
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

**Lemma 5.5.** If $`w\in\mathbb Q_{\gt 0}^{I}`$ satisfies $`w\cdot\pi(g)\gt 0`$ for every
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
$`c(d)\gt 0`$, by clearing denominators. Adding a large integer multiple
of $`d`$ to a witness preserves [(5.5)](#pr-failure) and makes its top
coefficients positive.

In fact no witness in $`\Lambda_\ell`$ can have $`c(u)\geq0`$ with
any zero entry. To see this, put $`d^-(T)=(d(T)-d(0))/T`$.
Then $`d^-\in\Lambda_\ell`$, because $`\deg(Ad)\lt E`$ and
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
and $`c(d_F)\gt 0`$ elsewhere. Indeed $`W`$ is spanned by rational lattice
images, so the lift can first be taken rational and then cleared of
denominators.

Order $`I`$ with $`i_0`$ first. Among witnesses with $`c(u)\gt 0`$ choose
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

We claim that if $`c+v\gt 0`$, the first nonzero entry of $`v`$ is positive.
Suppose it is negative. If $`qz(a)`$ is integral, $`u+z`$ is a witness
with smaller positive top vector. Otherwise $`-z`$ is a witness.
In the latter case $`-v_{i_0}\geq0`$. Add a large integral multiple of
$`d_F`$ to $`-z`$. If $`-v_{i_0}=0`$, we obtain a nonnegative top
vector vanishing on $`J`$, already excluded. If $`-v_{i_0}\gt 0`$, the
top vector is positive with first entry $`-v_{i_0}\lt c_{i_0}`$, again a
contradiction. This proves the claim.

*Eliminating boundary moves.*
Choose positive integer weights $`w_i`$ in reverse order so that

```math
w_i/H\gt \sum_{j\gt i}w_j c_j .
```

For $`c+v\geq0`$ these weights give $`w\cdot v\gt 0`$ whenever the first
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
with $`N`$ at rate $`Hc_i\gt 0`$. A single large $`N`$ therefore makes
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
$`c(u)\gt 0`$ gives $`\ell_i\leq E-\deg a_i`$ for every $`i\in I_\ell`$,
so the retained lattices agree under deletion.

### 5.4. Deciding the period for arbitrary degree bounds

When $`E\lt \delta`$, the divided differences above may exceed the degree
allowed in $`\Lambda_\ell`$. We give a finite alternative that tests
vertexhood directly.

<a name="pr-algorithm"></a>

**Proposition 5.7.** Under [(5.1)](#pr-bounded), for any $`E\geq0`$ one can compute $`L_A(E)`$.
For a given $`q\gt 0`$, the coefficient vectors of all $`b`$ for which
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
passes. Write $`\gamma_i=[T^{\ell_i}]x_i\gt 0`$ for $`i\in I`$ and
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
there is a rational $`w\gt 0`$ on $`S`$ with

<a name="pr-separate"></a>

**(5.6)**

```math
w\cdot v^j_S\gt 0\qquad(1\leq j\leq m).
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
rational $`w\gt 0`$ satisfying [(5.6)](#pr-separate) for its list, terminating
the node if none exists. Save $`w`$, and make one child by appending
each possible vector

<a name="pr-tree"></a>

**(5.7)**

```math
z\in H^{-1}\mathbb Z^S\setminus\{0\},\qquad
                    z_i\geq-B,\qquad w\cdot z\leq0 .
```

There are finitely many choices since $`w\gt 0`$. Along any path a later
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
$`0\leq y\lt H`$ of the existence of $`X`$ passing the vertex test with
$`X(y+q)\not\equiv0\pmod H`$. Eliminate the integer coefficients of
$`X`$ by Presburger elimination. Clear positive denominators and
replace each strict integer inequality $`a\lt b`$ by $`a+1\leq b`$.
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
is possible for $`t\gt 0`$. Integer feasibility for arbitrarily large $`t`$
requires $`b_1=b_2=b_3=0`$ and $`c\geq0`$.
When $`c=0`$ the list is constant. For $`c\gt 0`$, the labels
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

---

[← Section 4](04-fibres.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md) · [Section 6 →](06-channels.md)
