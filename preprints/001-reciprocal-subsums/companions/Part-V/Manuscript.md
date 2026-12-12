# Covering and separation for short samples of prime reciprocals

ZougeKanade · Zouge Mathematics

13 December 2026 · [PDF](Manuscript.pdf) · [LaTeX](Manuscript.tex) · [中文摘要](摘要.md) · [Verification record](Evidence.md)

## Abstract

From any finite set of at least $`x^{1.99}`$ distinct primes, all at least $`x^{1.99}`$, we sample $`\lfloor101x\rfloor`$ primes without replacement. At each step, given the history, we draw uniformly from at least a third of the original set, using only unused primes. With probability tending to one, on every consecutive block of length $`m\ge 10^8x/\log x`$, each real vector can be rounded to an integer vector with coordinate errors at most $`x^{-0.0001}p/m`$ and error at most $`e^{-30x}`$ in the weighted sum with weights $`1/p`$. A single nonnegative integer box then yields $`\gg e^x/(\log x)^2`$ sums at pairwise distances greater than $`e^{-x}`$. This gives the counting bound in Part III, equation (7.6), with its individual coordinate restrictions. We also bound concentration and the absolute Fourier integral for the uniform measure on the whole box. The proof uses a common set of short congruence representatives and a rank comparison for cubic tensors. The primes need no upper bound. Both lower bounds on the prime set are assumed. We give no reduction from arbitrary lists of integers.

## 1 A simultaneous covering theorem

Throughout, $`x`$ is a sufficiently large real number and

```math
L=\log x,\qquad \eta=e^{-x},\qquad \delta=10^{-5},\qquad \sigma=10\delta,\qquad C_0=10^8.
```

All logarithms are natural. For a vector indexed by primes, write $`s(y)=\sum_p y_p/p`$. Let $`E`$ be any finite set of distinct primes with

(1.1)

```math
|E|\ge x^{1.99},\qquad \min E\ge x^{1.99}.
```

Sample $`\lfloor101x\rfloor`$ primes without replacement. At each step, conditionally on the history, draw uniformly from a set of at least $`|E|/3`$ unused primes in $`E`$. The set may depend on the history.

**Theorem 1.** With probability $`1-o(1)`$, simultaneously on every consecutive block $`S`$ of this list of length $`C_0x/L\le m\le101x`$, one has

(1.2)

```math
\forall v\in\mathbb{R}^S\quad\exists n\in\mathbb{Z}^S\qquad \max_{p\in S}\frac{|n_p-v_p|}{p}\le\frac{x^{-\sigma}}m,\qquad |s(n-v)|\le e^{-30x}.
```

The probability estimate is uniform in $`E`$ and the sampling rule.

The event is chosen once. The integer vector may depend on both the block and the real vector. The theorem asserts no such property for an arbitrary prescribed small subset of $`E`$. The lower threshold for $`x`$ can be very large.

**Corollary 2.** Let $`S`$ consist of the first $`m=\lceil100x\rceil`$ sampled primes. Put

```math
\lambda=L^{-2},\qquad b_p=\lfloor\lambda p/m\rfloor,\qquad \mathcal B_S=\prod_{p\in S}\{0,\ldots,b_p\}.
```

Let $`X=s(U)`$ for $`U`$ uniform on $`\mathcal B_S`$, and $`\psi(t)=\mathbb{E} e^{itX}`$, with the sample held fixed. With probability $`1-o(1)`$ the following hold simultaneously.

**1.** The largest size of a subset of $`s(\mathcal B_S)`$ with pairwise distances strictly greater than $`\eta`$ is $`\asymp e^x/L^2`$.

**2.** For each fixed $`A>0`$,

(1.3)

```math
\sup_{z\in\mathbb{R}}\Pr(|X-z|\le A\eta) \le \exp\big(-x+O_A(x^{1-\sigma}L^2)\big).
```

This also holds on either of the two consecutive halves of $`S`$, retaining the original values of $`b_p`$.

**3.** With $`A_0=x^{1-\delta}\log L/L^{3/2}`$,

(1.4)

```math
\int_{-e^x}^{e^x}|\psi(t)|\,dt \le\exp\big(O(x^{1-\sigma}L^2)\big)=\exp(o(A_0)).
```

Here and below the halves have lengths differing by at most one. The choice $`\lambda=L^{-2}`$ is the case $`a=0`$ of the box parameter in [4, §1]. The last two conclusions concern the full product measure. In particular, (1.4) is a weighted estimate after sampling and gives no corresponding measure estimate for an unweighted set of simultaneous near multiples in the original set of primes.

### 1.1 The counting condition with a bound on every coordinate

For comparison with [4, §7] take

(1.5)

```math
N=\left\lceil\frac{\lceil x^{2-\delta}\rceil}{L}\right\rceil,\qquad |E|=N,\qquad \min E\ge NL^2,\qquad \alpha=x^{-2\delta}.
```

Let $`\mathcal N_\eta(F)`$ count half-open intervals $`[j\eta,(j+1)\eta)`$, $`j\in\mathbb{Z}`$, meeting $`F\subset\mathbb{R}`$, and put

```math
\mathcal V_\lambda(E)= \left\{s(a): a\in\mathbb{Z}^E,\quad \sum_{p\in E}|a_p|/p\le\lambda,\quad \max_{p\in E}|a_p|/p\le\alpha\lambda\right\}.
```

**Corollary 3.** For every $`E`$ as in (1.5), with no upper bound on its primes,

(1.6)

```math
\log\mathcal N_\eta(\mathcal V_{L^{-2}}(E)) \ge x-2\log L-O(1)\ge x-\frac{x^{1-\delta}}{L^{3/2}} .
```

If in addition each $`p`$ supplies an integer number $`M_p`$ of copies of $`1/p`$ with $`M_p/p\ge\alpha`$, there are integers $`0\le n_p\le M_p`$ with $`1-\eta<s(n)<1`$.

*Proof.* Both lower bounds in (1.1) follow from (1.5). For each such $`E`$ choose one successful sample and take $`S`$ as in Corollary 2.

*Counting at small total mass.* With $`\lambda=L^{-2}`$, the separated sums in Section 2.1 use $`v_p=Tp/m`$ for $`T`$ on a grid of mesh $`3\eta`$ in $`[\lambda/3,2\lambda/3]`$. Extend every row of $`\mathcal B_S`$ by zero off $`S`$. Its absolute mass is at most $`m\lambda/m=\lambda`$, and every individual mass is at most $`\lambda/m\le\alpha\lambda`$. Separated sums occupy distinct cells. The first part of Corollary 2 gives (1.6) since $`2\log L+O(1)=o(x^{1-\delta}/L^{3/2})`$. This proves precisely the sufficient counting condition of [4, (7.6)], independently of the availability of any copies.

*Approaching one with prescribed multiplicities.* Now assume $`M_p/p\ge\alpha`$ for every $`p\in E`$. Apply (1.2) on $`S`$ to the different target $`v_p=(1-\eta/2)p/m`$. The resulting coordinates satisfy $`0\le n_p/p\le2/m\le\alpha\le M_p/p`$. Extend by zero off $`S`$. The error in the sum is strictly less than $`\eta/2`$, so $`1-\eta<s(n)<1`$. This sum exceeds $`\lambda`$ and is outside the counting box. The argument also covers the case with an additional bound $`\log p\le C_1L^2`$ for fixed $`C_1`$. ∎

The argument requires a lower bound on the number of distinct primes. Superlinear growth of the mass alone gives no such count at the scale in (1.1). These estimates leave open the general Erdős–Graham question of a linear bound for the mass of multisets avoiding $`(1-e^{-x},1]`$.

## 2 Separation, concentration and the absolute integral

We prove Corollary 2 on the event in Theorem 1. For large $`x`$, the first $`m`$ positions and both halves satisfy the length constraints.

### 2.1 Separated real sums

For any $`T\in[\lambda/3,2\lambda/3]`$, take $`v_p=Tp/m`$. Since $`x^{-\sigma}=o(\lambda)`$, (1.2) gives an integer point of $`\mathcal B_S`$ with sum within $`e^{-30x}`$ of $`T`$. Use a grid of mesh $`3\eta`$ in this interval. The sums are strictly more than $`\eta`$ apart and number $`\gg e^x/L^2`$. Conversely, all sums lie in $`[0,\lambda]`$, giving an upper bound $`1+\lambda/\eta`$.

### 2.2 Uniform measure without discarding any row

Let $`I`$ be either half, of length $`m'`$, and let $`\mathcal B_I`$ be the corresponding factor of $`\mathcal B_S`$. Use (1.2) on $`I`$ with $`v_p=Tp/m'`$, where $`2x^{-\sigma}\le T\le3x^{-\sigma}`$. We obtain integer translations $`u(T)`$ with

```math
0\le u_p(T)\le4x^{-\sigma}p/m',\qquad |s(u(T))-T|\le e^{-30x}.
```

Use a grid of mesh $`(2A+2)\eta`$, with $`\gg_A x^{-\sigma}e^x`$ points. For any fixed closed interval of length $`2A\eta`$, translate all rows whose sums lie in that interval by each $`u(T)`$. The translated sets are disjoint, since their intervals of sums are disjoint. They lie in a common enlarged integer box. Its cardinality divided by $`|\mathcal B_I|`$ is at most

```math
\prod_{p\in I}\left(1+ \frac{4x^{-\sigma}p}{m'(b_p+1)}\right) \le \exp\big(O(x^{1-\sigma}L^2)\big),
```

using $`b_p+1\ge p/(mL^2)`$. Dividing by the grid size gives (1.3) for $`I`$, absorbing $`x^\sigma`$ in the error. Condition on the other half to obtain the same bound for $`X`$.

### 2.3 The Fourier integral

Write $`X_I`$ for the sum on $`I`$, $`\psi_I`$ for its characteristic function and $`X'_I`$ for an independent copy. For $`U_0=e^x`$,

```math
\int_{-2U_0}^{2U_0} \left(1-\frac{|t|}{2U_0}\right)e^{ity}\,dt =2U_0\left(\frac{\sin(U_0y)}{U_0y}\right)^2 .
```

The quotient is one at zero. The weight is at least $`1/2`$ on $`[-U_0,U_0]`$, so

```math
\int_{-U_0}^{U_0}|\psi_I(t)|^2\,dt \ll U_0\,\mathbb{E}\min\{1,\eta^2/|X_I-X'_I|^2\} \le \exp\big(O(x^{1-\sigma}L^2)\big).
```

At equality $`X_I=X'_I`$ the minimum is interpreted as one. Condition on $`X'_I`$ and split each half-line from it into intervals of length $`\eta`$. Apply (1.3) on each interval and sum the weights using $`\sum_{j\ge1}j^{-2}<\infty`$. Independence gives $`\psi=\psi_{I_1}\psi_{I_2}`$. Cauchy–Schwarz proves (1.4), since $`x^{1-\sigma}L^2/A_0=x^{-9\delta}L^{7/2}/\log L=o(1)`$.

## 3 Lattice estimates and a congruence obstruction

We collect the inputs to the proof of Theorem 1. The main point is to convert many different sets of primes satisfying individual congruences into a single table with the same columns for all rows.

### 3.1 External lattice bounds

For a lattice $`\mathcal L`$, its determinant is its covolume in its real span. We call it *weakly stable* if each nonzero sublattice has determinant at least one, including $`\mathcal L`$ itself. Write $`\rho_b(D)=\sum_{y\in D}\exp(-\pi\|y\|^2/b^2)`$ on a discrete set. We use the following three bounds in the forms given in [3, Theorems 1, 3 and 35].

**1.** For a weakly stable lattice of rank $`d`$, the reverse Minkowski theorem of Regev and Stephens-Davidowitz gives $`\rho_b(\mathcal L)\le3/2`$ for $`b^{-1}\ge C\log(2d)`$, with $`C`$ an absolute constant.

**2.** For a full-dimensional convex body $`K\subset\mathbb{R}^m`$, its covering radius relative to $`\mathbb{Z}^m`$ satisfies

```math
\mu(\mathbb{Z}^m,K)\ll \log^3(2m)\sup_W \left(\frac{\det(\Pi_W\mathbb{Z}^m)} {\operatorname{vol}_{\dim W}(\Pi_W K)}\right)^{1/\dim W}.
```

Here $`\Pi_W`$ is orthogonal projection onto a nonzero subspace $`W`$ for which the projected lattice is discrete. The covering radius is the infimum of $`t>0`$ for which $`tK+\mathbb{Z}^m=\mathbb{R}^m`$.

**3.** For an origin-symmetric convex body $`D`$ of full dimension $`d`$ and its polar $`D^\circ=\{u:\sup_{v\in D}\langle u,v\rangle\le1\}`$, reverse Santaló gives $`\big(\operatorname{vol}(D)\operatorname{vol}(D^\circ)\big)^{1/d}\gg1/d`$.

We use Euclidean duality throughout. Poisson summation gives

(3.1)

```math
\rho_b(B+y)=\frac{b^D}{\det B} \sum_{\ell\in B^*}e^{-\pi b^2\|\ell\|^2}e^{2\pi i\langle\ell,y\rangle} \le\rho_b(B)
```

for a rank $`D`$ lattice $`B`$ and $`y`$ in its span. In particular, if $`G`$ has probabilities proportional to $`e^{-\pi\|G\|^2/b^2}`$ on $`B`$, completing the square gives

```math
\mathbb{E} e^{t\langle z,G\rangle} \le\exp\big(t^2 b^2\|z\|^2/(4\pi)\big) \qquad(t\in\mathbb{R}).
```

### 3.2 The table to be excluded

Set

```math
a=139/70,\qquad \omega=0.0002.
```

All ranks are over $`\mathbb{R}`$. For integer matrices they agree with rational ranks. One-sided estimates with $`o(1)`$ allow a loss tending to zero in the indicated exponent.

**Proposition 3.1 (Short congruence representatives).** Fix $`a-1\le r\le1`$. Along no sequence $`x\to\infty`$ can one find at least $`x^a`$ distinct primes $`p\ge x^{1.99}`$, a finite set $`\mathcal{Q}`$ of distinct integers, and integer rows $`(q,(z_p(q))_p)`$ of rank at most $`x^{r+o(1)}`$ satisfying

(3.2)

```math
\begin{gathered} \log|\mathcal{Q}|\ge x^{r-o(1)},\qquad |q|\le e^{40x}\quad(q\in\mathcal{Q}),\\ z_p(q)\equiv q\pmod p,\qquad |z_p(q)|\le x^{r+\omega+o(1)} \quad(q\in\mathcal{Q},\ \text{all }p). \end{gathered}
```

Sections 4 and 5 deduce the covering theorem from this proposition. We first give a lattice construction used there and in the proof of the proposition. The latter occupies Appendices A–E. The proof compares two estimates for the rank of the same cubic columns. A bound for coordinatewise multiplication in Appendix A lets us control the distances of the columns to subspaces. In Appendix B, congruences modulo squares of primes give the upper bound on cubic rank. Local estimates in Appendix C and Gaussian projections in Appendix D give the lower bound in Appendix E. We keep the height allowance $`\omega`$ throughout.

**Lemma 3.2 (Covariance metric).** Let $`b(q)=(q,(z_p(q))_p)`$ be integer rows with $`z_p(q)\equiv q\bmod p`$, distinct labels satisfying $`\log|\mathcal{Q}|\ge x^{r-o(1)}`$, and affine dimension at most $`x^{r+o(1)}`$. There is a subset $`\mathcal{Q}_1`$ with $`\log|\mathcal{Q}_1|\ge\frac12\log|\mathcal{Q}|`$ having the following property. Let $`\Gamma`$ be the lattice generated by all differences of its rows. The dual $`\Lambda=\operatorname{Hom}(\Gamma,\mathbb{Z})`$ has a weakly stable Euclidean metric with

```math
\|u\|=c_x \sqrt{\operatorname{Var}_{q\in\mathcal{Q}_1} u(b(q)-b(q_0))}, \qquad 1\le c_x\le x^{o(1)}
```

for uniform $`q`$ and any $`q_0\in\mathcal{Q}_1`$. The coordinate functionals $`t,Z_p`$ of the label and representatives span the real dual and satisfy $`t-Z_p\in p\Lambda`$.

*Proof.* Write $`d_1`$ for the affine dimension and put $`\lambda_1=\min(1/2,\log|\mathcal{Q}|/(2d_1))\ge x^{-o(1)}`$. Choose a nonempty subset $`\mathcal{Q}_1`$ maximizing $`\log|\mathcal{Q}_1|-\lambda_1\dim\operatorname{aff} b(\mathcal{Q}_1)`$. Comparison with the full set gives the asserted size. Comparison with any nonempty slice of relative codimension $`j`$ in that affine hull bounds its probability by $`e^{-\lambda_1 j}`$.

Initially set $`c_x=1`$. The variance is positive definite since the differences span. The coordinate restrictions span the dual, and $`(t-Z_p)/p`$ is integer-valued on the generators of $`\Gamma`$. We use this generated lattice without passing to its saturation.

Let $`\delta_0>0`$ be the minimum of $`(\det U)^{1/j}`$ over nonzero sublattices $`U\subseteq\Lambda`$ of any rank $`j`$. It is attained by discreteness of the exterior power lattices. For a minimizer of rank $`j`$, $`U/\delta_0`$ is weakly stable with determinant one, and so is its dual $`\delta_0 U^*`$. Indeed, in a unimodular lattice the determinant of a primitive sublattice equals that of its orthogonal annihilator in the dual. Extend a primitive basis and project the remaining vectors onto its orthogonal complement to see this. Passing to primitive closures can only decrease determinants.

Restrict the evaluation at the random difference $`b(q)-b(q_0)`$ to $`U`$, obtaining $`Y\in U^*`$ with identity covariance in the initial metric. Every atom has probability at most $`e^{-\lambda_1 j}`$ by the slice estimate. For $`Z=\delta_0Y`$, Jensen's inequality and (3.1) give

```math
e^{-\pi j\delta_0^2/u^2} \le\mathbb{E} e^{-\pi\|Z-\mathbb{E} Z\|^2/u^2} \le e^{-\lambda_1 j}\rho_u(\delta_0 U^*).
```

At $`u^{-2}=C^2\log^2(2j)+\pi^{-1}\log(4/\lambda_1)`$ the last Gaussian sum is at most $`1+\lambda_1/8`$, by reverse Minkowski and the lower bound one on nonzero lengths. Hence $`\delta_0^2\gg\lambda_1u^2\ge x^{-o(1)}`$. Take $`c_x=\max(1,\delta_0^{-1})`$. ∎

## 4 Failure of covering produces short rows on the sample

Put $`\Delta=x^{-\delta}`$. For each pair $`(q,R)\in\mathbb{Z}^2`$ with $`|q|\le e^{34x}`$ and $`0\le R\le x^2`$ write

```math
E(q,R)=\{p\in E:\operatorname{dist}(q,p\mathbb{Z})\le R\}.
```

With probability $`1-o(1)`$ we have simultaneously for every such pair and every permitted block $`S`$ of length $`m`$

(4.1)

```math
|S\cap E(q,R)|\ge m/2\quad\Longrightarrow\quad |E(q,R)|\ge\Delta |E|.
```

Indeed, if the conclusion fails, the conditional probability of a hit at each specified step is at most $`3\Delta`$. Specify $`\lceil m/2\rceil`$ positions and iterate conditional expectations. A union bound gives $`2^m(3\Delta)^{m/2}`$ for a fixed block. This is at most $`e^{-400x}`$ for large $`x`$, since $`C_0\delta/2=500`$. Sum over $`O(e^{34x}x^2)`$ integer pairs and $`O(x^2)`$ blocks.

Fix a sample satisfying (4.1). Suppose a block fails (1.2) along a sequence $`x\to\infty`$. Set $`b_0=x^{-\sigma}/m`$ and form the symmetric convex body

```math
K=\{y\in\mathbb{R}^S: |y_p|/p\le b_0\ (p\in S),\quad |s(y)|\le e^{-30x}\}.
```

A translate misses $`\mathbb{Z}^S`$, so the covering radius is at least one. Choose a projection as in Section 3 within a factor two of the needed lower bound. In a lattice basis it is represented by a matrix $`A`$ with $`A\mathbb{Z}^S=\mathbb{Z}^d`$, $`d\ge1`$, and $`\operatorname{vol}(AK)^{1/d}\ll L^3`$. This change of coordinates divides the projected volume by the projected lattice determinant.

Vary the $`d`$ mass coordinates $`y_p/p`$ on independent columns in $`[-b_0,b_0]`$, fixing the others at zero. The sum of independent uniform variables on these intervals has an even density decreasing weakly on the positive half-line, by successive convolution. Its support is in $`[-1,1]`$ since $`db_0\le1`$. The central restriction therefore retains a fraction at least $`e^{-30x}`$. The independent integer minor has absolute determinant at least one. Consequently,

```math
e^{-30x}(2b_0 x^{1.99})^d\le\operatorname{vol}(AK)\le (C L^3)^d, \qquad d\ll x/L,
```

where $`b_0\gg x^{-1-\sigma}`$. By reverse Santaló take $`H=C' d L^3`$ with $`C'`$ sufficiently large that $`\mathcal D=H(AK)^\circ`$ has volume at least $`e^{10d}`$.

For $`u\in\mathcal D`$ put $`w_p=p(A^\top u)_p`$, and let $`w`$ be a median of these real numbers. Then

(4.2)

```math
\sum_p|w_p-w|\le H/b_0,\qquad |w_p|\le H e^{30x}.
```

For the first bound, choose masses $`b_0`$ above the median, $`-b_0`$ below it, and fill in at ties to make the sum zero. For the second use a single mass $`e^{-30x}\le b_0`$.

### 4.1 Fixing common columns before taking lattice points

For uniform $`u`$ in $`\mathcal D`$, averaging the triangle inequality over an anchor column shows that some fixed $`p_0`$ satisfies $`\sum_p\mathbb{E}|w_p-w_{p_0}|\le2H/b_0`$. There is a fixed $`J\subseteq S`$ of size at least $`0.9m`$ on which each expectation is at most $`20Hx^\sigma`$.

For any linear functional $`X`$ of a uniform point in a symmetric convex body, $`\Pr(|X|>C t\mathbb{E}|X|)\le2e^{-t}`$ for $`t\ge1`$. Indeed, unless it vanishes identically, $`\Pr(X\ge z)`$ is log-concave by Brunn–Minkowski applied to the intersections with parallel half-spaces. At zero this probability is $`1/2`$, and at $`4\mathbb{E}|X|`$ it is at most $`1/4`$. Extrapolate and use symmetry. A union bound shows that on a subset of at least half the volume,

```math
|w_p-w_{p_0}|\le C_2 H x^\sigma L\qquad(p\in J).
```

Average the count in translates of $`\mathbb{Z}^d`$ over a fundamental cell. At least $`e^{9d}`$ points of this subset lie in one coset. Subtract one fixed such point from all of them. The resulting integer vectors belong to $`2\mathcal D`$ and have integer labels and representatives

```math
q=w_{p_0},\qquad z_p=q-w_p\equiv q\bmod p\quad(p\in J).
```

Here $`|q|\le e^{31x}`$, and $`|z_p|\le R_0=\lceil2C_2Hx^\sigma L\rceil`$.

### 4.2 Counting repetitions of a label

For a difference of two of these integer vectors with the same label, $`|w_p|\le 2R_0`$ on $`J`$. The same bound holds for any one vector with $`|q|\le R_0`$. In either case the median has absolute value at most $`2R_0`$. Applying (4.2) with $`4H`$ gives $`\sum_{p\in S}|w_p|\ll m R_0`$. The $`w_p`$ are multiples of the respective primes, so at most $`O(mR_0/x^{1.99})`$ are nonzero, and each has polynomially many choices. As $`A^\top`$ is injective, specifying positions and values bounds the logarithm of each fibre size, and also that of the entire set of vectors with $`|q|\le R_0`$, by

```math
O(mR_0 L/x^{1.99})=o(d).
```

If the bound on the number of nonzero entries is less than one, only the zero pattern is possible. Remove these small labels and take one representative for each remaining label. At least $`e^{7d}`$ rows remain for large $`x`$, of rank at most $`d`$ by linearity in $`u`$.

Since $`R_0\le x^2`$, apply (4.1) to any remaining label. For at least $`\Delta |E|`$ primes $`p\in E`$, there exists a nonzero integer $`a_p\in[q-R_0,q+R_0]`$ divisible by $`p`$. Each integer in this interval has at most $`O(x/L)`$ prime factors from $`E`$, so $`\Delta |E|\ll R_0 x/L`$. Passing to a subsequence we have

```math
d=x^{r+o(1)},\qquad a-1<0.99-\delta-\sigma\le r\le1.
```

## 5 Recovering common congruences on many primes

### 5.1 Testing the original set by a discrete Gaussian

Apply Lemma 3.2 to the table on $`J`$. It gives a weakly stable lattice $`\Lambda`$, with $`B=\Lambda^*`$, and

```math
\|t\|\le e^{32x},\qquad \|Z_p\|\le x^{r+\sigma+o(1)},\qquad t-Z_p\in p\Lambda\qquad(p\in J).
```

Its dimension $`D\le d`$ also satisfies $`D\ge x^{r-o(1)}`$. Indeed, the retained short rows distinguish their labels since $`\prod_{p\in J}p>2e^{31x}`$, using $`|J|\ge0.9 C_0x/L`$. At most $`D`$ coordinates determine such a row on its affine hull. Each takes only polynomially many integer values, while the logarithm of the number of retained rows is at least $`x^{r-o(1)}`$.

Take $`G`$ on $`B`$ with discrete Gaussian parameter $`b=x^{3\delta}`$. Set

```math
R=\left\lceil bL^2\max\left(1,\max_{p\in J}\|Z_p\|\right)\right\rceil \le x^{r+\sigma+3\delta+o(1)}.
```

By the moment bound following (3.1), with probability $`1-o(1)`$ we have $`|\langle t,G\rangle|\le e^{33x}`$ and $`|\langle Z_p,G\rangle|\le R`$ throughout $`J`$. All evaluations are integers. Thus (4.1) applies to $`\langle t,G\rangle`$ and $`R`$, with at least $`\Delta|E|`$ hits. On taking expectations, at least $`\Delta |E|/4`$ primes in $`E`$ satisfy

(5.1)

```math
\Pr\{\operatorname{dist}(\langle t,G\rangle,p\mathbb{Z})\le R\}\ge\Delta/4.
```

Indeed the mean of these probabilities is at least $`\Delta/2`$.

### 5.2 Recovering a short congruence from a small hit probability

Fix a prime satisfying (5.1). We claim there exist an integer $`1\le h_p\ll\Delta^{-1}`$ and $`V_p\in\Lambda`$ such that

(5.2)

```math
V_p-h_pt\in p\Lambda,\qquad \|V_p\|\ll\frac{\sqrt L\,R}{b\Delta^2}.
```

Put $`K=\lfloor p/(10R)\rfloor\ge x^{0.98}`$ for large $`x`$. Poisson summation gives

```math
\phi(k)=\mathbb{E} e^{2\pi i k\langle t,G\rangle/p} =\frac{\rho_{1/b}(\Lambda+kt/p)}{\rho_{1/b}(\Lambda)} \in[0,1].
```

On the event in (5.1), the phases for $`0\le j<K`$ lie on an arc of length at most $`2\pi/10`$. Hence the squared modulus of their exponential sum divided by $`K`$ is $`\gg K`$. Expand and take expectations to get

```math
1+2\sum_{1\le k<K}(1-k/K)\phi(k)\gg \Delta K .
```

Since $`\Delta K\to\infty`$, at least $`c\Delta K`$ indices $`1\le k<K`$ have $`\phi(k)\ge c\Delta`$ for some absolute $`c>0`$. Call these indices good. Splitting the exponent of the Gaussian in half, using (3.1) and then reverse Minkowski, gives

```math
\phi(k)\le e^{-\pi b^2\operatorname{dist}(kt/p,\Lambda)^2/2} \rho_{\sqrt2/b}(\Lambda) \le \tfrac32 e^{-\pi b^2\operatorname{dist}(kt/p,\Lambda)^2/2}.
```

Every good $`k`$ therefore has $`\operatorname{dist}(kt/p,\Lambda)\le D_0`$, where $`D_0=C_3\sqrt L/b=o(\Delta)`$.

Two good indices differ by some $`1\le h\ll1/\Delta`$, by averaging successive gaps. Choose $`\ell\in\Lambda`$ so that $`v=ht/p-\ell`$ has length $`u\le2D_0`$. If $`u=0`$ the claim follows immediately. Otherwise some progression modulo $`h`$ of length $`M\asymp K/h`$ contains at least $`c'\Delta M`$ good indices, by averaging. Cut it into blocks of length $`\lfloor1/(4u)\rfloor`$ with a possibly shorter final block. For two good indices in one block $`j`$ steps apart, $`\operatorname{dist}(jv,\Lambda)\le2D_0`$ and $`\|jv\|\le1/4`$. Weak stability gives minimum nonzero length at least one, forcing $`ju\le2D_0`$. Thus each block contains at most $`1+2D_0/u`$ good indices, and

```math
c'\Delta M\ll(1+Mu)(1+D_0/u)\ll MD_0+D_0/u.
```

Absorb the first term using $`D_0=o(\Delta)`$. We get $`u\ll D_0/(\Delta M)\ll D_0/(\Delta^2K)`$. Set $`h_p=h`$ and $`V_p=ht-p\ell`$. Since $`p/K\le20R`$, the estimate in (5.2) is uniform even for arbitrarily large $`p`$.

### 5.3 A single multiplier and a second Gaussian

Since $`h_p\ll\Delta^{-1}`$, one integer $`h`$ occurs as $`h_p`$ on at least $`c_4 |E|\Delta^2\ge c_4 x^{1.99-2\delta}`$ primes for an absolute $`c_4>0`$. As $`1.99-2\delta>a`$, retain $`\lceil x^a\rceil`$ of those primes as $`E'`$. For them,

```math
V_p-ht\in p\Lambda,\qquad \|V_p\|\le x^{r+\sigma+2\delta+o(1)} .
```

Take a second discrete Gaussian $`G'`$ on $`B`$, at scale $`L^2`$. With probability at least $`1/2`$ we have

```math
\begin{aligned} |\langle ht,G'\rangle|&\le e^{40x},& \|G'\|&\le\sqrt D\,L^4,\\ |\langle V_p,G'\rangle|&\le x^{r+\sigma+2\delta+o(1)}\quad(p\in E'),& |\langle Z_p,G'\rangle|&\le x^{r+\sigma+o(1)}\quad(p\in J). \end{aligned}
```

For example, bound each scalar product by $`L^4`$ times the norm of its functional, including an orthonormal basis. The set of such points is finite. Each atom has probability at most $`L^{-2D}`$, by (3.1) at zero and $`\det B=1/\det\Lambda\le1`$. The labels $`\langle ht,G'\rangle`$ distinguish these points. Equal labels give equal $`t`$-values, so the differences of the old $`Z_p`$-values are divisible by $`p`$ and smaller than $`p`$ in absolute value on $`J`$. They all vanish. Together these functionals span by Lemma 3.2.

Use these labels with entries $`\langle V_p,G'\rangle`$ on $`E'`$. The row rank is at most $`D`$, and the logarithm of the number of rows is at least $`2D\log L-\log 2\ge x^{r-o(1)}`$. As $`\sigma+2\delta<\omega`$, this contradicts Proposition 3.1. Thus every block satisfying the common sampling event has (1.2) for sufficiently large $`x`$. This proves Theorem 1 subject to the proposition, whose proof follows.

## A Multiplication on the space of integer rows

We prove Proposition 3.1 by contradiction, keeping only $`\lceil x^a\rceil`$ columns and putting $`\rho=1-r`$. In all appendices we may take subsequences on which a finite number of bounded exponents converge. Powers used as dimensions or numbers of groups are rounded down, unless otherwise stated. All estimates for arbitrary column subsets are uniform. If one fails on chosen subsets, we can take the offending subsets along a subsequence.

### A.1 Two elementary tools

For a matrix $`X=(x_i)_i`$ specified by its columns, write

```math
\mathcal{E}_k(X)=\inf_{\dim F\le k}\sum_i\operatorname{dist}(x_i,F)^2 .
```

This equals the sum of squared singular values after the first $`k`$, or the squared Frobenius distance to matrices of rank at most $`k`$. Suppose $`l`$ batches $`I_j`$ have sizes between half and twice their average and $`\mathcal{E}_k(X_j)\ge h|I_j|`$ in each. Place the batches in mutually orthogonal summands to form $`X_\oplus`$. Then

(A.1)

```math
\mathcal{E}_{\lfloor lk/4\rfloor}(X_\oplus) \ge (h/4)\sum_j |I_j|.
```

The singular values are pooled, and in at least half the batches at most $`k`$ values can have been taken. Thus any perturbation of squared Frobenius norm $`o(h\sum_j|I_j|)`$ has rank above this threshold when added to $`X_\oplus`$.

For each point $`i`$, designate some eligible centres $`c`$, and write $`a_{ic}`$ for a scalar coefficient defined for every centre. Select centres independently with probability $`\pi`$. If, given selection of an eligible $`c`$, the remaining sum $`\sum_{\ell\ne c,\ \ell\ {\rm selected}}|a_{i\ell}|^2`$ has expectation $`o(H)`$ and $`|a_{ic}|^2>H`$ on all eligible pairs, then the expected number of points assigned to a selected eligible centre with remaining sum at most $`H`$ is at least $`(1-o(1))\pi`$ times the number of eligible pairs. Use Markov's inequality and disjointness for different eligible centres at a point.

Assign each such point to its unique centre. If the maximum load on any centre is $`o(1)`$ times the average load per desired batch, putting centres one at a time in a least loaded batch balances all sizes within a factor $`1+o(1)`$. For independent uniform signs $`\xi_c`$ and arbitrary vectors $`z_c`$, we will repeatedly use

```math
\mathbb{E}_\xi\sum_j\left\|\sum_{c\in C_j}\xi_c z_c\right\|^2 =\sum_{c\ {\rm selected}}\|z_c\|^2 ,
```

where $`C_j`$ are the batches of selected centres. We may normalize columns by nonzero scalars when comparing ranks.

### A.2 A lower bound with few multipliers

Products of row vectors are coordinatewise. For subspaces, $`UV`$ denotes the span of all products $`uv`$ with $`u\in U`$, $`v\in V`$. Write $`U^b`$ for the span of all coordinatewise products of $`b`$ vectors from $`U`$. Consider $`n=\lceil x^{1+\tau}\rceil`$ distinct prime columns $`p\ge x^{1.99}`$. Let integer rows $`v(q)`$ have distinct labels $`|q|\le e^{O(x)}`$, with $`\log\#\{q\}\ge x^{r-o(1)}`$, $`v_p(q)\equiv q\bmod p`$ and $`|v_p(q)|\le x^{1+\omega+o(1)}`$. Assume their span $`V`$, without the label coordinate, has dimension at most $`x^{r+o(1)}`$. We shall use either parameter range in the following table.

| $`\tau`$ | $`\rho`$ | $`\nu`$ |
|---|---:|---:|
| 0.5 | $`[0,1/70]`$ | 1.04 |
| $`0.146+14\rho\ \text{or}\ 0.1459+14\rho`$ | $`[0,1/105]`$ | 1.016 |

**Lemma A.1.** For any fixed $`0<\epsilon\le10^{-5}`$ and $`k=\lceil x^{\rho+\epsilon}\rceil`$, it is impossible along a sequence that

(A.2)

```math
m=\max_{u_1,\ldots,u_k\in V}\dim\left(\sum_j u_j V\right) \le x^{1+o(1)} .
```

The same holds with more columns by restriction.

*Proof.* Assume (A.2). We have $`m>0`$, since two labels can agree in their representatives on only $`O(x/L)`$ columns and hence some row has a nonzero square. Choose $`u_j`$ such that $`T\colon V^{\oplus k}\to V^2`$, $`T(w)=\sum_j u_j w_j`$, has rank $`m`$. In a basis of original rows the coefficients of the $`u_j`$ may be taken in $`\{0,\ldots,m\}`$. A nonvanishing minor of size $`m`$ is a nonzero polynomial of degree at most $`m`$, and the univariate root bound applies successively to each variable.

Write $`U=\operatorname{span}\{u_j\}`$ and let $`W`$ be the span of all components of tuples in the kernel. For $`b=14`$,

(A.3)

```math
\begin{gathered} WV\subseteq UV,\qquad W^{b+1}\subseteq U^b V,\\ \dim W^{b+1}\le(\dim V)\binom{k+b-1}{b} \le x^{r+14(\rho+\epsilon)+o(1)} . \end{gathered}
```

Indeed, if $`v w_i`$ lies outside the image for $`v\in V`$ and $`w\in\ker T`$, varying $`u_i`$ by $`t v`$ increases rank. The wedge of the images of preimages of a basis of the old image and of $`w`$ has nonzero linear coefficient in $`t`$. This proves the first inclusion. Iterate using $`W\subseteq V`$ and count monomials.

Let $`Q`$ be the label set. On the tuples of original rows from $`Q^k`$, the output of $`T`$ is determined by $`m`$ coordinates. Each is an integer of absolute value at most $`km(\dim V)x^{2+2\omega+o(1)}<x^8`$, so there are at most $`x^{9m}`$ outputs. In a largest fibre some component attains at least $`|Q|x^{-9m/k}`$ distinct labels. Call their set $`Q_0`$. Since $`k\log|Q|/(mL)\to\infty`$, for any fixed $`q_0\in Q_0`$,

```math
w(q)=v(q)-v(q_0)\in W\quad(q\in Q_0),\qquad \log|Q_0|\ge x^{r-o(1)} .
```

**Separation after projection.** Let $`X_p=(w_p(q))_{q\in Q_0}`$ in $`L^2`$ for uniform probability on $`Q_0`$. For every set $`I`$ of $`M\ge x`$ columns,

(A.4)

```math
\mathcal{E}_{\lfloor x^{r-0.0001}\rfloor}((X_p)_{p\in I}) \ge10^{-4}M .
```

Indeed, for two different labels at most $`O(x/L)`$ primes can divide their difference. The corresponding integer rows on $`I`$ have Euclidean distance at least $`0.9\sqrt M`$. If (A.4) fails, project to a witnessing space. At least half the rows have residual norm at most $`0.1\sqrt M`$, by averaging. The projected parts of these rows have norm at most $`x^3`$, by adding the residual to the original norm. They lie in a row space of dimension at most $`x^{r-0.0001}`$. A Euclidean ball there of radius $`x^3`$ can be covered by $`\exp(O(x^{r-0.0001}L))`$ balls of radius $`0.1\sqrt M`$, by the volume bound on a maximal separated set. Two projected rows lie in one ball, a contradiction.

On $`n'=n x^{-o(1)}`$ columns one can find a common orthogonal projection taking $`X_p`$ to $`Y_p\ne0`$ such that $`Z_p=Y_p/\|Y_p\|`$ satisfy

(A.5)

```math
\left\|\sum_p Z_p Z_p^\top\right\|_{\mathrm{op}} \le n x^{-r+o(1)} .
```

Here $`Z_p`$ is local to this proof. Choose $`\zeta\to0`$ slowly with $`\zeta\ge L^{-1/2}`$ and $`\log|Q_0|\ge x^{r-\zeta/2}`$. At each step, given the current norm bound $`M_0`$ (initially $`x^{1+\omega+o(1)}`$), project off the leading $`\lfloor x^{r-2\zeta}\rfloor`$ directions of the current second moment, or all directions if fewer remain. By the trace bound the remaining average square in each direction is at most $`2M_0^2x^{-r+2\zeta}`$. If at least half the columns retain length at least $`M_0 x^{-\zeta}`$, keep those and normalize to get (A.5). Otherwise keep the shorter half and lower the norm bound by $`x^\zeta`$. Work in the successive orthogonal complements. After $`\lceil5/\zeta\rceil`$ failures there would remain $`n x^{-o(1)} \ge x`$ columns of length below $`x^{-3}`$, with total removed dimension at most $`x^{r-\zeta}`$. The proof of (A.4) still applies at this dimension, since $`x^{r-\zeta}L=o(\log|Q_0|)`$. This rules out repeated failure.

**Selecting centres by inner products.** Write $`a_{pc}=|\langle Z_p,Z_c\rangle|^2`$, $`B_p(t)=\{c:a_{pc}\ge x^{-t}\}`$ for $`t\ge0`$. By (A.3), $`\dim W^2\le m`$. The columns $`Z_p^{\otimes2}`$ have rank at most $`m`$, since before the individual rescalings their rows are products of elements of $`W`$ on this subset. At least half the points $`p`$ satisfy $`\sum_c a_{pc}^2\ge n'/(4m)`$. Otherwise the Gram matrix on the failing set $`J_0`$, $`|J_0|>n'/2`$, would have trace $`|J_0|`$ and squared Frobenius norm below $`|J_0|n'/(4m)`$, implying rank greater than $`m`$.

For each of the satisfying points choose $`t_p`$ maximizing $`|B_p(t)|x^{-\nu t}`$. The maximum occurs at a breakpoint. Set $`b_p=|B_p(t_p)|`$. Summing dyadic ranges of $`a_{pc}`$ gives

```math
x^{\tau-o(1)}\le n'/(4m) \le\sum_c a_{pc}^2\ll b_p x^{-\nu t_p}.
```

Indeed $`2^{-j-1}<a_{pc}\le2^{-j}`$ contributes at most $`2^{-2j+(j+1)\nu} b_p x^{-\nu t_p}`$, and $`\nu<2`$. By the maximizing property and (A.5),

```math
|B_p(t_p+y)|\le b_p x^{\nu y}\ (y\ge0),\qquad t_p\le t_*+o(1),\qquad t_*=\rho/(\nu-1).
```

The last bound follows from $`|B_p(t)|\le n x^{-r+t+o(1)}`$. With $`D_1=0.143`$, dyadic summation below $`x^{-D_1}`$ similarly gives

```math
\sum_{c\notin B_p(t_p+D_1)} (a_{pc}/x^{-t_p})^b\ll b_p x^{-(b-\nu)D_1},
```

since in the range $`2^{-j-1}x^{-D_1}<a_{pc}/x^{-t_p}\le2^{-j}x^{-D_1}`$ the number of centres is at most $`b_p x^{\nu D_1}2^{(j+1)\nu}`$.

Choose a dyadic range $`b_0/2<b_p\le b_0`$ containing $`n x^{-o(1)}`$ points. Select each of the $`n'`$ centres independently with probability $`1/(2b_0 x^{\nu D_1})`$. The probability of exactly one selected centre $`c_p`$ in $`B_p(t_p)`$ and none in $`B_p(t_p+D_1)\setminus B_p(t_p)`$ is $`\gg x^{-\nu D_1}`$. Conditionally, selections outside the larger set are still independent. The expected sum of the displayed powers over these selected centres is $`O(x^{-bD_1})=O(x^{-2.002})`$. We may require that sum to be at most $`x^{-2.001}`$, still assigning $`m_0\ge x^{1+\tau-\nu D_1-o(1)}`$ points for some selection.

By symmetry and (A.5), each centre receives at most $`x^{1+\tau-r+t_*+o(1)}`$ points. Balance the centres in $`K_0=\lfloor x^{14\rho+0.00035}\rfloor`$ batches, each receiving at least $`x`$ points. Indeed

```math
14\rho+0.00035+\nu D_1 < \min(\tau,r-t_*).
```

For the first parameter range the left side is at most $`0.34907`$ and the right side at least $`0.5`$. For the second the left side is $`14\rho+0.145638`$, and $`r-t_*\ge1-63.5/105>0.395`$.

For each batch of centres $`C_j`$ put $`g_j(p)=\sum_{c\in C_j}\xi_c\langle Y_p,Z_c\rangle^b`$. Each row $`g_j`$ belongs to the restriction of $`W^b`$, as the projection defining $`Y_p`$ is common. Divide the column $`g(p)\otimes X_p`$ by $`\xi_{c_p}\langle Y_p,Z_{c_p}\rangle^b`$. Compared with the ideal column $`X_p`$ in its assigned block and zero elsewhere, the expected total squared error is at most

```math
m_0 x^{-2.001}x^{2+2\omega+o(1)} =m_0 x^{-0.0006+o(1)}=o(m_0).
```

Indeed $`\|Y_p\|^b`$ cancels and the squared coefficient ratios are bounded by the powers just estimated. Choose signs achieving this bound. Equations (A.1) and (A.4) imply $`\dim W^{b+1}\gg K_0\lfloor x^{r-0.0001}\rfloor`$. Its exponent $`r+14\rho+0.00025`$ exceeds the upper exponent $`r+14\rho+0.00014`$ from (A.3), a contradiction. ∎

## B Rounding real directions and bounding ranks

### B.1 Unbiased rounding with a rank bound

We give the rounding and rank estimates needed below. The coupling uses the method of [2, §4.3], with a logarithmic loss sufficient here. The scaling and random-sign fourth moment argument has a precedent in [1, §3.1, Lemma 3.3, Claim 3.4 and Theorem 3.5]. We prove the mixed inner product estimate below using conditional unbiasedness and a second moment bound for the rounded matrix. Only the original sign matrix needs a fourth moment estimate.

Let $`B=\Lambda^*`$, where $`\Lambda`$ is weakly stable of dimension $`D`$. Take $`s=C\log(2D)`$. By (3.1) and reverse Minkowski the Gaussian mass of every coset $`B+y`$ lies between $`s^D/(2\det B)`$ and $`3s^D/(2\det B)`$. Choose a uniform coset modulo $`B`$, then a representative $`X`$ in it with weights $`e^{-\pi\|X\|^2/s^2}`$. The resulting even density is at most twice the normalized continuous Gaussian density. For fixed $`y`$, lift the coset of $`y+X`$ by the same conditional rule to $`Z`$. As translation preserves the uniform law, $`X,Z`$ have the same distribution. Therefore

```math
b=y+X-Z\in B,\qquad \mathbb{E} b=y,\qquad \Pr(|\langle b-y,u\rangle|>v)\ll e^{-c v^2/s^2}
```

for every unit vector $`u`$ and $`v\ge0`$, by a union bound on the two tails. In particular the covariance of the error is $`\preceq O(s^2)I`$.

Let $`T`$ be a linear map from a Euclidean space to real matrices, of maximum matrix rank $`m>0`$. Take $`g`$ with coordinates independent uniform signs in an orthonormal basis. If $`b`$ is random with $`\mathbb{E}(b\mid g)=g`$ and $`\mathbb{E} bb^\top\preceq C I`$, $`C\ge1`$, then

(B.1)

```math
\Pr\{\operatorname{rank} T(b)\ge m/(12C^2)\}\ge1/(12C^2).
```

To prove this restrict to a minor attaining rank $`m`$ and write the restricted map as $`\sum_\nu z_\nu A_\nu`$. By invertible left and right transformations and a common scaling arrange that

(B.2)

```math
\sum_\nu\|A_\nu\|_F^2=m,\qquad \sum_\nu A_\nu A_\nu^\top\preceq 2I,\qquad \sum_\nu A_\nu^\top A_\nu\preceq 2I .
```

Indeed minimize the squared norm sum over determinant-one left and right transformations. The infimum $`J`$ is positive, since a fixed combination has nonzero invariant determinant, by Hadamard and Cauchy–Schwarz. On a minimizing sequence let $`G=\sum A_\nu A_\nu^\top`$. It is positive definite. Left multiplication by $`(\det G)^{1/(2m)}G^{-1/2}`$ gives $`J\le m(\det G)^{1/m}\le\operatorname{tr} G\to J`$. By compactness and the equality case of arithmetic-geometric mean, $`G/(\operatorname{tr} G/m)\to I`$. The right Gram sum behaves identically on the same sequence. Take a sufficiently late term in this fixed dimension and scale to get (B.2).

For the transformed minor, denote the outputs at $`g,b`$ by $`X,Y`$. Conditional unbiasedness, the second moment bound and the sign fourth moment give respectively

```math
\mathbb{E}\langle X,Y\rangle_F=m,\quad \mathbb{E}\|Y\|_F^2\le Cm,\quad \mathbb{E}\operatorname{tr}((XX^\top)^2)\le6m .
```

For the last estimate, expand into three pairings, subtracting the two extra nonnegative diagonal terms when all four indices agree. The noncrossing terms are traces of the squares of the two Gram sums, each at most $`2m`$. Bound the crossed pairing by $`|\operatorname{tr}(D^2)|\le\|D\|_F^2`$ with $`D=A_\nu A_\mu^\top`$, giving at most $`2m`$ after summation. Project $`X`$ onto the column space of $`Y`$ and apply Cauchy–Schwarz twice to get

```math
|\langle X,Y\rangle_F|\le \|Y\|_F(\operatorname{rank} Y)^{1/4} \operatorname{tr}((XX^\top)^2)^{1/4}.
```

Hölder's inequality gives $`m\le(Cm)^{1/2}(\mathbb{E}\operatorname{rank} Y)^{1/4}(6m)^{1/4}`$. Thus $`\mathbb{E}\operatorname{rank} Y\ge m/(6C^2)`$. Since $`\operatorname{rank} Y\le m`$ this gives (B.1), also for the full matrix.

Apply this argument to linear matrix families $`T`$ on the $`k`$-fold orthogonal sum of $`B_{\mathbb{R}}=\operatorname{span}_{\mathbb{R}} B`$, where $`k,D`$ are at most polynomial in $`x`$. Round each block of signs independently by the above coupling. The conditional errors have zero mean and covariance $`\preceq O(L^2) I`$, so (B.1) holds with $`C=O(L^2)`$. For any polynomial-size list of vectors $`Z_i`$ we can thus choose $`b_1,\ldots,b_k\in B`$ with

(B.3)

```math
\operatorname{rank} T((b_j)_j)\ge m/L^{O(1)},\qquad |\langle b_j,Z_i\rangle|\le L^2\|Z_i\|\qquad(\text{all }i,j).
```

Indeed the sign sums have subgaussian tails by the elementary bound $`\cosh u\le e^{u^2/2}`$, and the rounding errors have the preceding tail bound. The union of the exceptional events for the inner products has probability $`e^{-\Omega(L^2)}`$, smaller than the inverse power of $`L`$ in (B.1).

### B.2 Determinants of quadratic columns

Consider any subtable of (3.2) retaining $`\log|\mathcal{Q}|\ge x^{r-o(1)}`$ and enough columns for either range of Lemma A.1. Apply Lemma 3.2. Suppose $`\|Z_p\|\le x^{y+o(1)}`$ on these columns. We have $`\|t\|\le e^{O(x)}`$. The rows formed by evaluating the $`Z_p`$ on all real dual vectors span exactly the space $`V`$ of differences of the retained rows without the label. Indeed evaluation on the generators of $`\Gamma`$ gives those differences, and they span the domain. Subtracting one fixed row and its label gives a translated label set with all the hypotheses of Lemma A.1.

Use $`k=\lceil x^{\rho+\epsilon}\rceil`$ as in that lemma and the linear matrix family with columns

```math
Y_p=(\langle b_j,Z_p\rangle Z_p)_{j=1}^k .
```

Its maximum rank is that of (A.2), by the description of $`V`$. Choose the $`b_j`$ by (B.3), testing also $`t`$. The lattice vectors satisfy

```math
\begin{aligned} Y_p-Y_*&\in p\Lambda^{\oplus k},\qquad Y_*=(\langle b_j,t\rangle t)_{j=1}^k,\\ \|Y_*\|&\le e^{O(x)},\qquad \|Y_p\|\le x^{2y+(\rho+\epsilon)/2+o(1)} . \end{aligned}
```

The congruence follows on both factors from $`t-Z_p\in p\Lambda`$. The orthogonal direct sum is weakly stable. For any sublattice in a sum of two factors, take a basis of the kernel of projection to the first factor and lifts of a basis of the image. The volume is at least the product of the kernel and image volumes, by orthogonal projection. Induct on the number of factors.

Start with $`Y_*`$ if nonzero, and append a maximal independent selection of $`j`$ columns $`Y_p`$. Subtract $`Y_*`$ from each appended column and divide it by $`p`$. Weak stability followed by Hadamard's inequality for the original columns gives

```math
x^{1.99 j}\le e^{O(x)} x^{(2y+(\rho+\epsilon)/2+o(1))j}.
```

If $`2y+\rho/2<1.99`$, take $`\epsilon`$ small enough to preserve strictness. Then $`j\ll x/L`$, so (B.3) implies (A.2), a contradiction. This argument includes the case $`Y_*=0`$, with no initial column.

### B.3 A lower bound on distances to subspaces

Use Lemma 3.2 on the full table and retain this lattice and its set $`\mathcal{Q}_1`$. Here $`y=r+\omega`$. If $`2r+\rho/2<a`$, the preceding comparison applies by the first range of Lemma A.1, since $`a+2\omega+0.000005<1.99`$. Thus

```math
0\le\rho\le1/105,\qquad \tau=0.146+14\rho,\qquad g=r-a/2+\rho/4=1/140-3\rho/4\ge0 .
```

For any fixed $`\epsilon_1>0`$ we claim

(B.4)

```math
\#\{p:\operatorname{dist}(Z_p,F)\le x^{r+\omega-g-\epsilon_1}\}<x^{1+\tau} \qquad(\dim F\le x^{r-\epsilon_1}).
```

Suppose the contrary on a set of columns $`I`$. In the covariance representation the original centred functions on $`\mathcal{Q}_1`$ are within $`R=x^{r+\omega-g-\epsilon_1}`$ of a common such space in probability $`L^2`$, since $`c_x\ge1`$. Project to it. If $`e_p(q)`$ is the residual at column $`p`$, then $`\mathbb{E}_q |I|^{-1}\sum_{p\in I}|e_p(q)|^2\le R^2`$. Use the root-mean-square norm on rows over $`I`$. At least half the rows have residual norm at most $`2R`$ in this metric. Their projected parts have norm $`x^{O(1)}`$ or less and lie in a row space of dimension at most $`x^{r-\epsilon_1}`$. A covering by radius $`R`$ balls costs at most $`\exp(O_{\epsilon_1}(x^{r-\epsilon_1}L))`$ balls. One ball gives a set of labels with logarithmic size at least $`x^{r-o(1)}`$, whose original rows have pairwise root-mean-square distance at most $`6R`$ over $`I`$.

Apply Lemma 3.2 again to these original rows on $`I`$. On any further subset the mean of the column variances is at most $`36R^2`$, by averaging pairwise squared differences. Thus on at least half the columns the new norms are $`\le x^{r+\omega-g-\epsilon_1+o(1)}`$. Restrict to these columns, keeping the same lattice, which may have directions unused by the restriction. This causes no change in the description of the resulting row space as the restricted differences. The second range of Lemma A.1 applies with $`\tau-0.0001`$. The determinant comparison contradicts $`2(r+\omega-g-\epsilon_1)+\rho/2=a+2\omega-2\epsilon_1<1.99`$. This proves (B.4).

### B.4 An upper bound for cubic products

Set

```math
\theta=10^{-5},\qquad \beta=0.5+5\theta,\qquad s=\lceil x^\beta\rceil .
```

On the full covariance lattice take any three real linear maps $`R_1,R_2,R_3`$ into $`\mathbb{R}^s`$. For any subset of its columns,

(B.5)

```math
\operatorname{rank}\big(R_1 Z_p\otimes R_2 Z_p\otimes R_3 Z_p\big)_p \le x^{1+\beta+o(1)} .
```

Indeed $`3(1+\omega)+(1+\beta)/2=3.750625<2\cdot1.99`$. If the rank exceeds $`x^{1+\beta+2\epsilon}`$ along a subsequence, shrink the fixed $`\epsilon>0`$ so that $`3(r+\omega)+(1+\beta+\epsilon)/2<2\cdot1.99`$. Holding two maps fixed, the displayed family is linear in the third. Use (B.3) for each map in turn, testing $`t`$ as well. The rank loses at most a power of $`L`$ each time.

After rounding select $`l=\lceil x^{1+\beta+\epsilon}\rceil`$ independent rows of cubic monomials. Concatenate the three sets of integer evaluations on $`Z_p`$ into $`y_p\in\mathbb{Z}^{3s}`$, writing $`z`$ for the corresponding evaluations on $`t`$. Then $`y_p\equiv z\bmod p`$, all entries of $`y_p`$ are bounded by $`x^{r+\omega+o(1)}`$, and those of $`z`$ by $`e^{O(x)}`$. Let $`F(y)`$ consist of $`1`$, the $`3s`$ linear coordinates, and just the selected $`l`$ monomials. Then

```math
\|F(y_p)\|\le x^{3(r+\omega)+(1+\beta+\epsilon)/2+o(1)}.
```

Start with $`F(z)`$ and all $`3s`$ first derivatives there. They are independent on the constant and linear coordinates. Append a maximal independent selection of $`j`$ vectors $`F(y_p)`$, where $`j\ge l-3s-1`$. In a nonzero maximal minor subtract the first-order Taylor expansion at $`z`$ from each appended vector. Every resulting entry of that vector is divisible by $`p^2`$. The determinant has absolute value at least $`x^{2\cdot1.99 j}`$. Applying Hadamard before subtraction, the initial vectors have norm at most $`e^{O(x)}`$ each. The strict exponent gap gives $`j\ll(1+3s)x/L`$, a contradiction.

## C Local estimates for unit columns

### C.1 Normalization

A projection followed by individual rescaling gives $`n=x^{a+o(1)}`$ unit columns $`u_i`$ with

(C.1)

```math
\left\|\sum_i u_i u_i^\top\right\|_{\mathrm{op}}\le n x^{-r+o(1)},
```

(C.2)

```math
\#\{i:\operatorname{dist}(u_i,F)\le x^{-g-\epsilon}\}<x^{1+\tau} \quad(\dim F\le x^{r-\epsilon})
```

for each fixed $`\epsilon>0`$. They inherit (B.5), since the projected maps compose with the original ones and nonzero column rescalings preserve rank.

For details, choose $`\zeta\to0`$ sufficiently slowly, with $`\zeta\ge L^{-1/2}`$, that (B.4) holds for $`\epsilon_1=\zeta`$ and the initial norm bound is $`x^{r+\omega+\zeta}`$. This is possible by diagonal selection. Use the projection procedure of (A.5), now removing $`\lfloor x^{r-4\zeta}\rfloor`$ directions at each step. Again $`\lceil5/\zeta\rceil`$ failures are impossible, since the total removed dimension would be at most $`x^{r-3\zeta}`$ and $`x^{a-o(1)}`$ residual lengths would be below $`x^{r+\omega-g-\zeta}`$, contrary to (B.4). On success discard also the fewer than $`x^{1+\tau}`$ columns below this last threshold. The remaining lengths $`d_i`$ satisfy

```math
x^{r+\omega-g-o(1)}\le d_i\le x^{r+\omega+o(1)} .
```

Normalize to obtain (C.1) by the same trace estimate. To get (C.2), multiply back by $`d_i`$ and add the removed space to the projection of $`F`$ onto the remaining space. Its dimension is at most $`x^{r-\epsilon}+x^{r-3\zeta}\le x^{r-\zeta}`$, and the distance bound becomes at most $`x^{r+\omega-g-\zeta}`$.

Set $`B_0=1+\tau+2\rho+2g+13\theta`$. For any $`I`$ of size $`|I|\ge x^{B_0}`$, repeat the same procedure on $`(u_i)_{i\in I}`$ using (C.2) and a fresh slowly decreasing margin. On $`M=|I|x^{-o(1)}`$ retained columns we obtain a projection $`P_I`$ and lengths $`e_i`$ such that

(C.3)

```math
P_I u_i=e_i v_i,\quad \|v_i\|=1,\quad x^{-g-o(1)}\le e_i\le1,\quad \left\|\sum_i v_i v_i^\top\right\|_{\mathrm{op}}\le M x^{-r+o(1)}.
```

The same distance bound (C.2) holds for $`v_i`$, by adding back the removed space as before. Here $`M\ge x^{B_0-o(1)}`$, so the fewer than $`x^{1+\tau}`$ exceptional columns have negligible size. The selections can have uniform losses over the allowed $`I`$, since the input bounds for the iteration hold simultaneously on all subsets.

### C.2 Quadratic tensors with an approximation error

With $`k_2=\lfloor x^{1+\theta}\rfloor`$ and $`A=\rho+2g+8\theta`$, we claim

(C.4)

```math
\mathcal{E}_{k_2}((v_i^{\otimes2})_i)\ge M x^{-A}.
```

Write $`b_{ic}=\langle v_i,v_c\rangle`$, $`a_{ic}=|b_{ic}|^2`$. Every row sum of $`a_{ic}`$ is at most $`M x^{-r+o(1)}`$. If $`\sum_{i,c}a_{ic}^2<M^2/(4k_2)`$, the Gram matrix $`(a_{ic})`$ has trace $`M`$ and its largest $`k_2`$ eigenvalues sum to at most $`M/2`$, as required.

Otherwise one dyadic range $`w\le a_{ic}<2w`$ contains at least $`M^2 x^{-1-\theta-o(1)}/w^2`$ ordered pairs. Values below $`x^{-2}`$ have negligible contribution and the remaining values occupy $`O(L)`$ ranges. Suppose (C.4) fails. Orthogonally project $`v_i v_i^\top`$ into a space of matrices of dimension at most $`k_2`$ to get $`B_i`$, with $`R_i=v_i v_i^\top-B_i`$ satisfying $`\sum_i\|R_i\|_F^2<M x^{-A}`$.

Select centres with probability $`\pi=w x^{r-2g-4\theta}/M`$. Take the chosen range as the eligible pairs, with coefficients $`b_{ic}`$. The conditional expectation of the remaining squared coefficient sum is at most $`w x^{-2g-4\theta+o(1)}`$. Requiring a bound $`w x^{-2g-3\theta}`$ thus gives expected assignment count at least $`M x^{-\rho-2g-5\theta-o(1)}/w`$. Also, by (C.3),

```math
\mathbb{E}\sum_{i,\ c\ {\rm selected}}\|R_i v_c\|^2 \le \pi M x^{-r+o(1)}\sum_i\|R_i\|_F^2 \le wM x^{-A-2g-4\theta+o(1)} .
```

Subtract $`x^{2g+2\theta}/w`$ times this random error sum from the assignment count. The expected loss is at most $`M x^{-A-2\theta+o(1)}`$, of smaller order than the expected count. Some selection thus gives $`m_0`$ assigned points with

```math
m_0\ge M x^{-\rho-2g-6\theta}/w,\qquad \sum_{i,\ c\ {\rm selected}}\|R_i v_c\|^2\le m_0 w x^{-2g-2\theta}.
```

Every centre receives at most $`M x^{-r+o(1)}/w`$ points. Balance in $`k_1=\lfloor x^{\rho+4\theta}\rfloor`$ batches. This is possible since $`r-\rho-2g-6\theta>\rho+4\theta`$. Each has at least $`x^{1+\tau+2\theta}`$ points by $`B_0-2\rho-2g-10\theta=1+\tau+3\theta`$. Let $`h_j=\sum_{c\in C_j}\xi_c v_c`$. The columns $`(B_i h_j)_{j\le k_1}`$ have rank at most $`k_2`$, by linearity in $`B_i`$. For $`v_i v_i^\top`$ in place of $`B_i`$, the $`j`$-th block would be $`\sum_{c\in C_j}\xi_c b_{ic}v_i`$. Divide each assigned column by $`\xi_{c_i}b_{ic_i}`$ and compare with $`v_i`$ placed in its own block. Averaging signs, the sum of squared errors is at most

```math
2m_0(x^{-2g-3\theta}+x^{-2g-2\theta})
```

for some signs. The terms bound respectively the contribution of other centres and the contraction of $`R_i`$, using $`|b_{ic_i}|^2\ge w`$. In every ideal batch, (C.2) for $`v_i`$ at $`\epsilon=\theta/2`$ gives average squared distance at least $`(1-x^{-2\theta})x^{-2g-\theta}`$ to any subspace of dimension $`\le x^{r-\theta}`$. Apply (A.1) and $`k_1\lfloor x^{r-\theta}\rfloor/4>k_2`$ to contradict the error bound. This proves (C.4).

## D Gaussian maps on separate tensor factors

Let $`X`$ have columns in a tensor product of $`d_0=2`$ or $`3`$ Euclidean spaces. On each factor take an independent matrix $`R_j`$ with $`s`$ rows and independent $`N(0,1/s)`$ entries. Put $`R=\bigotimes_j R_j`$. For a positive semidefinite operator $`C`$ on the tensor product, let $`\operatorname{Tr}_J C`$ denote partial trace over the factors indexed by $`J`$, summing diagonal blocks in orthonormal bases. It preserves positive semidefinite order and trace, with $`\operatorname{Tr}_\varnothing C=C`$ and full partial trace equal to $`\operatorname{tr} C`$.

For $`D=RCR^\top`$ and $`T'=\operatorname{tr} C`$,

(D.1)

```math
\begin{aligned} \mathbb{E}\operatorname{tr} D&=T',&\operatorname{Var}(\operatorname{tr} D)&\ll T'^2/s,\\ \mathbb{E}\operatorname{tr}(D^2)&\ll \sum_{J\subseteq\{1,\ldots,d_0\}}s^{-|J|}\|\operatorname{Tr}_J C\|_F^2 . \end{aligned}
```

For one factor write $`C=(C_{ab})`$ in blocks. With $`R_j=(r_{ia})`$, the new $`il`$ block is $`\sum_{a,b}r_{ia}r_{lb}C_{ab}`$. The trace is the sum over rows of the quadratic form with matrix $`(\operatorname{tr} C_{ab})`$, positive semidefinite of trace $`T'`$. Its mean is $`T'`$ and its variance at most $`2T'^2/s`$. For the squared Frobenius norm, distinct rows give a total $`(1-1/s)\|C\|_F^2`$. Equal rows give at most

```math
s^{-1}\left(2\|C\|_F^2+ \left\|\sum_a C_{aa}\right\|_F^2\right)
```

by the three Gaussian fourth moment pairings, using Cauchy–Schwarz on the exchanged indices. Condition successively, noting that partial traces on remaining factors commute with the maps already applied. Expansion gives the second line of (D.1), and the trace second moment is at most $`(1+2/s)^{d_0}T'^2`$.

Suppose $`k=o(k')`$, $`k=o(s^{d_0})`$, $`T=\mathcal{E}_{k'}(X)>0`$, and for every nonempty proper $`J`$

(D.2)

```math
k s^{-|J|}\|\operatorname{Tr}_J(XX^\top)\|_F^2=o(T^2).
```

Then with probability $`1-o(1)`$,

(D.3)

```math
\mathcal{E}_k(RX)\ge T/2.
```

Indeed cap the eigenvalues of $`XX^\top`$ at $`T/k'`$, giving $`C`$. Its trace $`T'`$ is at least $`T`$, since either $`k'`$ capped values suffice or the tail is intact. We have $`\|C\|_F^2\le T'^2/k'`$. The partial trace norms cannot increase by eigenvalue monotonicity. Thus (D.1) gives $`\operatorname{tr} D=(1+o(1))T'`$ and $`\sqrt{k\operatorname{tr}(D^2)}=o(T')`$ with probability tending to one. The latter bounds the sum of the leading $`k`$ eigenvalues. Use $`D\preceq(RX)(RX)^\top`$ for (D.3). Any polynomial number of fixed unit vectors may also be required to have image norms at most two under each $`R_j`$, by the exponential tail for $`\chi_s^2/s`$ and $`s=\lceil x^\beta\rceil`$.

### D.1 One pair of maps for many batches

Given any prescribed disjoint batches $`I`$ with $`|I|\ge x^{B_0}`$, one pair $`R_1,R_2`$ can be chosen so that every $`f_i=R_1u_i\otimes R_2u_i`$ has norm at most four, and at least one fifth of the batches satisfy

(D.4)

```math
\mathcal{E}_{\lfloor x^{1+\theta/2}/5\rfloor}((f_i)_{i\in I}) \ge |I|x^{-A-4g-o(1)} .
```

For each fixed batch take its local columns in (C.3). Apply (D.3) to the quadratic columns $`v_i^{\otimes2}`$ with $`k'=k_2`$, $`k=\lfloor x^{1+\theta/2}\rfloor`$. We have $`T\ge M x^{-A}`$ by (C.4). Both single-factor partial traces are $`\sum_i v_i v_i^\top`$, with squared Frobenius norm at most $`M^2 x^{-r+o(1)}`$ by the operator bound times the trace. The two required inequalities are

```math
1+\theta/2<2\beta,\qquad 1+\theta/2-\beta-r+2A<0.
```

Restoring the lengths $`e_i`$ multiplies the lower bound on squared error by at least $`x^{-4g-o(1)}`$. Restoring omitted columns cannot decrease it.

To remove the local projection, set $`O_\pm=P_I\pm(\mathrm{Id}-P_I)`$. These are orthogonal. The columns $`R_1P_Iu_i\otimes R_2P_Iu_i`$ are the average of the four choices $`R_1O_\pm u_i\otimes R_2 O_\pm u_i`$ with signs chosen separately. If all four matrices had approximations of rank at most $`\lfloor k/4\rfloor`$ with smaller Frobenius error, their average would admit one of rank at most $`k`$ with smaller error. With probability $`1-o(1)`$ at least one choice therefore retains the lower bound. By orthogonal invariance each choice has the same law. For the original maps the success probability in each batch is at least $`1/4-o(1)`$, uniformly by the preceding estimates. The expectation of the fraction of successes, restricted to the event bounding all image norms, is still at least $`1/4-o(1)`$. This proves (D.4) without any independence between batches.

## E The cubic rank contradiction

For the unit vectors of (C.1) put $`b_{ic}=\langle u_i,u_c\rangle`$, $`a_{ic}=|b_{ic}|^2`$. The diagonal is one and row sums are at most $`x^{a-r+o(1)}`$.

### E.1 Choosing a range of inner products

After deleting $`o(n)`$ columns, still denoting the size by $`n`$, and passing to a subsequence we may assume, for $`j=2,3`$,

(E.1)

```math
\sum_{i,c}a_{ic}^j=n x^{D_j+o(1)},\qquad \max_i\sum_c a_{ic}^j\le x^{D_j+o(1)} .
```

Indeed, with $`\zeta=L^{-1/2}`$ remove in each round all indices whose row sum for either power exceeds its average by a factor $`x^\zeta`$, and remove the corresponding columns. The loss is at most $`2x^{-\zeta}`$ of the current size. Stop if neither average falls by a factor exceeding $`x^\zeta`$. In any round each average can increase by at most $`(1-2x^{-\zeta})^{-1}`$. Their product starts at most $`n^2`$ and is at least one, so at most $`O(1/\zeta)`$ rounds are needed. The final maxima are at most $`x^{2\zeta}`$ times the final averages, proving (E.1).

Define

```math
\begin{aligned} q_*&=0.5+\tau+4\rho+8g+30\theta,& d_*&=a-1.5-10\theta,\\ v&=\rho+6g+11\theta,& \kappa&=\beta+\rho+5\theta . \end{aligned}
```

We have $`0.703<q_*<0.818`$ and $`0.4856<d_*<0.4857`$. When $`D_3<d_*`$ go directly to Section E.4. Otherwise take $`j=2`$ if $`D_2\ge(q_*+d_*)/2`$, and $`j=3`$ in the remaining case. Select a dyadic range $`w\le a_{ic}<2w`$ accounting for a fraction $`\gg1/L`$ of the $`j`$-th sum in (E.1), after ignoring the negligible terms below $`x^{-3}`$. Pass to a subsequence and write

```math
w=x^{-z+o(1)},\quad \#\{(i,c):w\le a_{ic}<2w\}=n x^{F+o(1)},\qquad F=D_j+jz.
```

Every centre has at most $`x^{F+o(1)}`$ such neighbours by (E.1). The row sum bound gives $`F-z\le a-r`$. For $`j=2`$, $`z\le a-r-(q_*+d_*)/2<0.402`$. For $`j=3`$, $`2z\le a-r-d_*<0.51`$.

### E.2 The case of many large coefficients

If $`F-z\ge q_*`$, take these pairs as eligible with coefficients $`b_{ic}`$ and selection probability $`\pi=w x^{-(a-r)-v}`$. The conditional expected remaining squared coefficient sum is at most $`w x^{-v+o(1)}`$. Requiring a bound $`w x^{-v+\theta}`$ allows $`m_0\ge x^{r+F-z-v-o(1)}`$ assignments. Balance in $`s`$ batches, since $`r-z-v>\beta`$ by the preceding bounds. Each batch receives at least $`x^{B_0}`$ points, as $`r+q_*-v-\beta=B_0+\theta`$.

Choose the common pair of maps giving (D.4) and restrict to the successful batches, which retain a fixed positive fraction of the points. Set $`g_j(i)=\sum_{c\in C_j}\xi_c b_{ic}`$. Divide the columns $`g(i)\otimes f_i`$ by $`\xi_{c_i} b_{ic_i}`$. By averaging signs, the total squared error relative to the ideal block columns $`f_i`$ is at most

```math
16m_0 x^{-v+\theta}=o(m_0 x^{-A-4g-o(1)}), \qquad v-\theta-(A+4g)=2\theta .
```

By (A.1) and (D.4) the rank is $`\gg s x^{1+\theta/2}`$. But each $`g_j(i)`$ is a linear functional of $`u_i`$, so (B.5) bounds the rank by $`x^{1+\beta+o(1)}`$, a contradiction.

### E.3 A lower bound for the uncompressed cubic tensors

Assume $`F-z<q_*`$ and $`D_3\ge d_*`$. Let

```math
b_*=D_2-F+3z= \begin{cases} z & (j=2),\\ D_2-D_3 & (j=3), \end{cases} \qquad A_*=b_*+2g+8\theta .
```

The range contributes to the second sum, so $`D_2\ge F-2z`$. In particular,

(E.2)

```math
0\le z\le b_*\le\min(q_*-D_2,D_2-d_*),\qquad D_2+2b_*\le(3q_*-d_*)/2.
```

Indeed for $`j=2`$ we have $`D_2+z<q_*`$ and $`D_2`$ at least the midpoint. For $`j=3`$ use $`D_3\ge d_*`$ and $`D_2`$ below the midpoint. Maximizing on the two sides gives the final inequality.

Let $`X=(u_i^{\otimes3})_i`$, $`k'=\lfloor x^{1+\beta+2\theta}\rfloor`$. We claim

(E.3)

```math
\mathcal{E}_{k'}(X)\ge n x^{-A_*}.
```

Put $`c_i=u_i^{\otimes2}`$ and $`H=\sum_i c_i c_i^\top`$. Let $`P_2`$ be the spectral projection of $`H`$ onto eigenvalues at most $`x^{D_2+z+\theta}`$. By (E.1),

```math
\|(\mathrm{Id}-P_2)c_i\|^2 \le x^{-D_2-z-\theta}\langle c_i,Hc_i\rangle \le x^{-z-\theta+o(1)} .
```

Thus $`A_{il}=\langle c_i,P_2c_l\rangle`$ differs from $`a_{il}`$ by at most $`x^{-z-\theta+o(1)}`$, by Cauchy–Schwarz on the two discarded components. For eligible pairs $`A_{il}\ge w/2`$, and

```math
\sum_l A_{il}^2\le \langle c_i,Hc_i\rangle\le x^{D_2+o(1)},\qquad \left\|\sum_l(P_2c_l)(P_2c_l)^\top\right\|_{\mathrm{op}}\le x^{D_2+z+\theta}.
```

Both use commutation with $`H`$.

Suppose (E.3) fails. Project the cubic tensors onto a space of dimension at most $`k'`$, obtaining $`B_i`$ with residuals $`R_i=u_i^{\otimes3}-B_i`$, $`\sum_i\|R_i\|_F^2<n x^{-A_*}`$. Regard these as maps from the first two factors to the third, so $`u_i^{\otimes3}(P_2 c_l)=A_{il}u_i`$. Select centres with probability $`\pi=w^2x^{-D_2-2g-4\theta}`$. Conditionally on one eligible selection, the expected sum of the other selected squared coefficients is at most $`w^2 x^{-2g-4\theta+o(1)}`$. Require an upper bound $`w^2x^{-2g-3\theta}`$. The expected assignment count is at least

```math
x^{a+F-2z-D_2-2g-4\theta-o(1)} =x^{a-b_*+z-2g-4\theta-o(1)}.
```

The expected total error under contraction satisfies

```math
\mathbb{E}\sum_{i,\ l\ {\rm selected}}\|R_i P_2 c_l\|^2 \le \pi x^{D_2+z+\theta}\sum_i\|R_i\|_F^2 \le n w^2 x^{z-2g-3\theta-A_*}.
```

Subtract $`x^{2g+2\theta}/w^2`$ times this random error from the assignment count. The expected loss is at most $`n x^{z-\theta-A_*}`$, of smaller order. Thus some selection gives

```math
m_0\ge x^{a-b_*+z-2g-5\theta},\qquad \sum_{i,\ l\ {\rm selected}}\|R_i P_2 c_l\|^2 \le m_0 w^2 x^{-2g-2\theta}.
```

Balance the centres in $`\lfloor x^\kappa\rfloor`$ batches, each receiving at least $`x^{1+\tau+\theta}`$ points. The needed bounds are

(E.4)

```math
a-b_*+z-2g-5\theta-F =a-D_2-2z-2g-5\theta>\kappa,
```

(E.5)

```math
a-b_*+z-2g-5\theta-\kappa \ge a-(q_*-d_*)/2-2g-5\theta-\kappa>1+\tau+\theta .
```

These follow from (E.2) and the endpoint checks below.

Set $`h_j=\sum_{l\in C_j}\xi_l P_2 c_l`$. The columns $`(B_i h_j)_j`$ still have rank at most $`k'`$. For assigned points divide by $`\xi_{l_i}A_{il_i}`$, with $`l_i`$ the assigned centre. Compare with $`u_i`$ placed in the appropriate block. As in the proof of (C.4), the total squared error for some signs is at most

```math
8m_0(x^{-2g-3\theta}+x^{-2g-2\theta}),
```

using $`A_{il_i}\ge w/2`$ and the two preceding error bounds. By (C.2) at $`\epsilon=\theta/2`$, each ideal batch has average squared distance at least $`(1-x^{-\theta})x^{-2g-\theta}`$ to every subspace of dimension at most $`x^{r-\theta}`$. Equation (A.1) forces rank $`\gg x^{\kappa+r-\theta}=x^{1+\beta+4\theta}`$, contradicting the upper bound $`k'`$. This proves (E.3).

### E.4 Compression and numerical margins

If $`D_3<d_*`$, use the same $`X,k'`$. Its Gram matrix has trace $`n`$ and squared Frobenius norm $`n x^{D_3+o(1)}`$. Since $`1+\beta+2\theta+d_*<a`$, Cauchy–Schwarz gives $`\mathcal{E}_{k'}(X)\ge n/2`$. Also $`D_2\le(a-r+D_3)/2<0.741`$, by Cauchy–Schwarz on $`a_{ic}^{1/2}a_{ic}^{3/2}`$. In this case set $`A_*=0`$.

In both remaining cases, $`T=\mathcal{E}_{k'}(X)\ge n x^{-A_*-o(1)}`$. Apply (D.3) with $`k=\lfloor x^{1+\beta+\theta}\rfloor`$. Tracing out one factor of $`XX^\top`$ gives the quadratic covariance with squared Frobenius norm $`n x^{D_2+o(1)}`$. Tracing out two gives the linear covariance with squared Frobenius norm at most $`n^2 x^{-r+o(1)}`$ by (C.1). Thus (D.2) and the dimension condition follow from

(E.6)

```math
1+\theta+D_2+2A_*<a,\qquad 1-\beta+\theta-r+2A_*<0,\qquad 1+\beta+\theta<3\beta .
```

The first two are immediate for $`D_3<d_*`$. Otherwise define $`b_{\max}=(q_*-d_*)/2`$, $`J_*=(3q_*-d_*)/2`$. Then $`A_*\le b_{\max}+2g+8\theta`$ and $`D_2+2A_*\le J_*+4g+16\theta`$ by (E.2). The four margins needed in (E.4), (E.5) and the first two inequalities of (E.6) are affine in $`\rho`$. Substitution gives the following strict lower bounds.

| Expression | $`\rho=0`$ | $`\rho=1/105`$ |
|---|---:|---:|
| $`a-J_*-2g-5\theta-\kappa`$ | 0.6589 | 0.4922 |
| $`a-b_{\max}-2g-5\theta-\kappa-1-\tau-\theta`$ | 0.2163 | 0.0306 |
| $`a-1-\theta-J_*-4g-16\theta`$ | 0.1446 | 0.00175 |
| $`r-1+\beta-\theta-2(b_{\max}+2g+8\theta)`$ | 0.2534 | 0.1582 |

Finally $`2\beta-1-\theta=9\theta>0`$. Hence three maps can be chosen so that the rank of the compressed cubic columns exceeds $`k`$, contradicting (B.5). This proves Proposition 3.1 and completes the covering argument. $`\square`$

## Contributions and verification

ZougeKanade is the sole named author. Zouge Mathematics is the project name and implies no institutional affiliation. ZougeKanade initiated the project, chose the problem, organized the work and made the research and publication decisions. AI agents in OpenAI Codex developed the arguments, searched for counterexamples, checked portions of the proofs and prepared and revised the text. Gemini Hydrogen returned one combined report describing a two-stage AI review of the preceding drafts. This external AI review took the cited external theorems as given. It did not cover the present revision. The paper has not undergone human peer review. It contains no new Lean formalization and makes no claim of priority.

## References

- [1] F. Lakhani and P. Mukhopadhyay, *Approximating commutative rank of matrix spaces in NC*, [ECCC TR26-185, revision 1](https://eccc.weizmann.ac.il/report/2026/185/revision/1/download/).

- [2] B. Letwin, V. Reis and T. Rothvoss, *Strongly log-concave measures and lattices*, [arXiv:2610.29238v2](https://arxiv.org/abs/2610.29238v2).

- [3] V. Reis and T. Rothvoss, *The subspace flatness conjecture and faster integer programming*, [arXiv:2303.14605v5](https://arxiv.org/abs/2303.14605v5).

- [4] ZougeKanade, [*Robust Approximation and Separation of Reciprocal Subsums over Primes*](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.tex#L1441-L1468), Zouge Mathematics, Preprint 001, Part III, revised 12 December 2026, release v1.2.1, §7, equation (7.6).
