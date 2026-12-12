# Robust Approximation and Separation of Reciprocal Subsums over Primes

ZougeKanade · Zouge Mathematics

12 December 2026 (revised draft) · [PDF](Manuscript.pdf) · [LaTeX](Manuscript.tex) · [中文摘要](摘要.md) · [Verification record](Evidence.md)

## Abstract

Given $`N`$ distinct primes with minimum $`P\ge N`$, we find one ordering whose prefixes of length $`m`$ up to any fixed multiple of $`\sqrt N`$ approximate every target in $`[1/2,3/2]`$ from below with error less than $`P^{-cm}`$. This holds for all sufficiently large $`m`$, even after deletion of any set of at most $`\epsilon m`$ terms of that prefix, for a suitable $`\epsilon>0`$. At most $`\lfloor 2p/m\rfloor`$ copies of $`1/p`$ are used. We also study the number and structure of sums separated at scale $`e^{-x}`$ under a total mass budget of $`(\log x)^{-2}`$. For $`N=\lceil\lceil x^{2-10^{-5}}\rceil/\log x\rceil`$ and $`P\ge N(\log x)^2`$ we obtain a uniform short-interval bound and a separated product of arithmetic progressions of size at least $`\exp(0.99997999x)`$. With a further upper bound on the primes, one box of consecutive integer coefficients gives separation on every subset of at most $`0.5714`$ of its coordinates. We give a sufficient counting condition for improving the general approximation exponent in the Erdős–Graham problem and quantify the gap in the available bound. The condition remains unproved.

## 1 Introduction and results

For a finite set $`E`$ of distinct primes and a vector of real coefficients $`a=(a_p)_{p\in E}`$, write

```math
s(a)=\sum_{p\in E}\frac{a_p}{p}.
```

We identify vectors on a subset of $`E`$ with their extensions by zero. A nonnegative integer $`a_p`$ counts the copies of $`1/p`$ selected. The mass of an available family with multiplicities $`b_p`$ is $`s(b)`$. We use natural logarithms throughout.

### 1.1 Approximation on one ordering

There are two distinct choices in the first result. We select an ordering once. We choose the integer coefficients after learning which primes remain and which target is required.

**Theorem 1 (Robust approximation).** For every fixed $`C_0>0`$ there are $`c,c',\epsilon>0`$ and an integer $`m_0`$ with the following property. Let $`E`$ consist of $`N`$ distinct primes with $`P=\min E\ge N`$, where $`N`$ is sufficiently large. There is an ordering of $`E`$ such that for every integer $`m_0\le m\le C_0\sqrt N`$, every set $`S`$ obtained by deleting at most $`\epsilon m`$ primes from its first $`m`$ terms, and every $`\tau\in[1/2,3/2]`$, there are integers $`a_p`$ satisfying

(1.1)

```math
0\le a_p\le\lfloor 2p/m\rfloor\quad(p\in S),\qquad \tau-P^{-cm} < \sum_{p\in S}\frac{a_p}{p} < \tau .
```

For a uniform random ordering, the probability of failure at any one specified length $`m`$, allowing all such deletions and targets, is at most $`e^{-c'm}`$.

The cap $`\lfloor2p/m\rfloor`$ uses the length before deletion. The total available mass is at most two. In an application with given multiplicities one must check that they supply the required copies. There is no upper bound on $`P`$ in terms of $`N`$. If also $`\max E\le P^A`$ for fixed $`A`$, the exponent in (1.1) can grow at most by a constant factor for a common support and all targets. Indeed, at most $`(1+2P^A)^m`$ rows are available. Each sum covers an interval of targets of length at most the error tolerance, and their union must have length at least one.

### 1.2 Concentration and three kinds of separation

For the remaining results take a sufficiently large real $`x`$ and set

(1.2)

```math
\begin{gathered} L=\log x,\quad \delta=10^{-5},\quad \eta=e^{-x},\quad N=\left\lceil\frac{\lceil x^{2-\delta}\rceil}{L}\right\rceil,\\ |E|=N,\qquad P=\min E\ge NL^2 . \end{gathered}
```

The elements of $`E`$ are again distinct primes. A set of real numbers is $`h`$-separated if the distance between any two distinct members is strictly greater than $`h`$. For $`0\le a<1/2-\delta`$ put

```math
\lambda=x^{-a}L^{-2},\qquad \theta(a)=1-\frac{\delta+a}{1/2-\delta-a},\qquad \theta(0)=1-\frac{1}{49999}.
```

**Theorem 2 (Uniform concentration bound).** Assume (1.2) and fix $`a`$ in the indicated range. There is a subset $`S\subset E`$ of size $`m=\lceil100x\rceil`$ such that the uniform distribution on

```math
\mathcal B_S=\prod_{p\in S}\{0,\ldots,\lfloor\lambda p/m\rfloor\}
```

satisfies, for every fixed $`B\ge0`$,

(1.3)

```math
\sup_{z\in\mathbb R} \Pr_{u\in\mathcal B_S}(|s(u)-z|\le x^B\eta) \le \exp\bigl(-(\theta(a)-o(1))x\bigr).
```

The error term is uniform in $`E`$ for fixed $`a,B`$.

The estimate is informative when $`\theta(a)>0`$. Select one row, discard every remaining row whose sum lies in the closed $`x^B\eta`$-neighbourhood of the chosen sum, and repeat. By (1.3) this yields at least $`\exp((\theta(a)-o(1))x)`$ separated sums. For $`a=0`$ this is at least $`\exp(0.99997999x)`$ for all sufficiently large $`x`$. Discarding rows in this manner need not preserve the product structure. The following result preserves a product by allowing an integer step size for each coordinate.

**Theorem 3 (Arithmetic progressions).** Assume (1.2). Fix $`0<b<\theta(0)`$ and $`B\ge0`$. One can fix an integer $`Q\ge2`$ depending only on $`b`$ and, for all sufficiently large $`x`$, select $`m=\lfloor bx/\log Q\rfloor`$ primes $`S\subset E`$ and integers

```math
1\le w_p\le\left\lfloor\frac{p}{mQL^2}\right\rfloor \qquad(p\in S)
```

so that the $`Q^m`$ sums

```math
\sum_{p\in S}\frac{j_p w_p}{p}, \qquad j_p\in\{0,\ldots,Q-1\},
```

are pairwise $`x^B\eta`$-separated. Their maximum is at most $`L^{-2}`$ and the logarithm of their number is $`(b+o(1))x`$.

For the third separation property, keep consecutive integer coefficients and let the set of coordinates vary *after* the box has been chosen. Put

(1.4)

```math
b_0=\lceil3x/L\rceil,\qquad H_p=\lfloor p/(b_0L^2)\rfloor, \qquad D_*=x^{10^{-6}},\qquad \beta=0.5714 .
```

**Theorem 4 (Consecutive coefficients).** Assume (1.2) and $`\log p\le C_1L^2`$ for all $`p\in E`$, where $`C_1>0`$ is fixed. There is an ordering of $`E`$ with the following property. Stop at the first prefix $`S`$ for which $`V=\prod_{p\in S}(H_p+1)\ge e^x`$. Then

```math
|S|\le b_0,\qquad x\le\log V\le x+O_{C_1}(L^2).
```

For every integer vector $`d`$ on $`S`$,

(1.5)

```math
\left. \begin{gathered} |\operatorname{supp}d|\le\beta |S|,\qquad |d_p|\le D_* H_p,\\ |s(d)|\le D_*\eta \end{gathered}\right\} \quad\Longrightarrow\quad d=0 .
```

Consequently, on *every* $`I\subseteq S`$ with $`|I|\le\beta|S|`$ the full box $`0\le a_p\le H_p`$ of integer coefficients gives pairwise $`D_*\eta`$-separated sums. When $`|I|=\lfloor\beta|S|\rfloor`$, the logarithm of their number is $`(\beta+o(1))x`$.

The two constants in these separation results measure different quantities. For Theorem 2 at $`a=0`$, the logarithm of the number of sums retained by greedy selection is at least $`(\theta(0)-o(1))x`$, where

```math
0.99997999 < \theta(0)=1-1/49999 < 0.99998 .
```

Theorem 3 gives every fixed exponent $`b<\theta(0)`$ with $`b>0`$ for one product of progressions, whose steps may vary with the prime. In Theorem 4, $`0.5714`$ is the fraction of coordinates one may choose *arbitrarily* from a single stopping prefix while retaining every consecutive integer option on those coordinates. None of these guarantees puts a separated point in a prescribed interval.

### 1.3 Context and method

Erdős and Graham [4, p. 40] ask whether an absolute $`c>0`$ suffices to guarantee a subsum in $`(1-e^{-cK},1]`$ whenever a sufficiently long list of unit fractions has total mass greater than $`K>1`$, with the length threshold allowed to depend on $`K`$. Repetitions are allowed. This is problem 312 in [5]. Korsky [9, Theorem 1] obtained an exponent of order $`\sqrt{K\log K}`$ for large $`K`$. The earlier paper in this series [15, Theorems A and B] gives the exponent $`c\sqrt K\log K`$ and a reduction to a prime case. A related discussion by Neutron-ICEY [13] gives estimates for the mass of compressed families, including a bound for a tail of the prime contribution. We use no assertion from that discussion as an input.

The literature on signed reciprocal sums gives close precedents for approximation over compact target intervals. Bettin, Molteni and Sanna [2, Theorem 2.1] give a local asymptotic for independent fair signs on $`1,1/2,\ldots,1/n`$, with error $`o(|I|)`$ in the probability of an interval $`I`$ of length greater than $`\exp(-C(\log n)^2)`$ for $`0<C<1/\log4`$. Gambini, Tonon and Zaccagnini [6, (5), Theorem 1.2 and Remark 1.1] treat the first $`n`$ integers with exactly $`k`$ distinct prime factors. They obtain signed approximation using their reciprocals with error less than $`e^{-f(n)}`$ for $`f(n)=o(n^{1/(2k+1)-\varepsilon})`$, uniformly for targets in a fixed compact set. The case $`k=1`$ includes prime powers. Klurman, Munsch and Sun [8, Theorem 1.2] obtain small signed sums for sets of positive lower density in the integers.

For positive denominators $`b_j`$ and signs $`\sigma_j`$, one has

```math
\sum_j\frac{\sigma_j}{b_j} =2\sum_{\sigma_j=1}\frac1{b_j}-\sum_j\frac1{b_j}.
```

Thus signs give two choices per coordinate after translation and rescaling. To put a binary sum in $`(\tau-h,\tau)`$, it suffices to approximate $`2\tau-h-\sum_j1/b_j`$ by a signed sum with absolute error strictly less than $`h`$. The transformed target can move with $`n`$, so its membership in any prescribed compact set has to be checked. Theorem 1 combines a choice of ordering for an arbitrary input set of primes with a bound $`P^{-cm}`$ that holds for every allowed prefix length, every allowed deletion and every target in the interval. The coefficients are nonnegative integers with the prescribed caps. The fraction deleted is measured within the chosen prefix.

Exact equality and separation at a given real scale lead to different questions. For exact representations of one with distinct bounded denominators under hypotheses on total mass, see Liu and Sawhney [12] and Li and Zhang [11]. For counts of distinct rational values see Bettin, Grenié, Molteni and Sanna [1, Section 2, Lemmas 1 and 2]. Their doubling criterion also gives sets on which all binary subsums are distinct, by considering the largest denominator where two selections differ. Chen [3] studies discrete Rényi entropies of reciprocal subset sums. On our prime boxes, exact injectivity already follows for $`0\le a_p<p`$ by clearing denominators and reducing modulo each prime. The resulting spacing bound $`1/\prod p`$ can be much smaller than the distance required here. Our concentration estimate bounds the mass of every short real interval, with no asymptotic formula for its density.

**Method.** Randomization and Fourier analysis in the multiset problem appear in Korsky [9, Sections 3 and 5]. Our first two proofs adapt the Fourier criterion and the simultaneous residue count of [15, Sections 3 and 5.1]. The frequency count for Theorem 1 allows the proportion of nearby multiples to decrease with the scale. At high frequencies a small set of distinct primes suffices to recover a rounded frequency. An integral bound independent of the target permits a single ordering and deletions. For Theorem 2, we use a single scale and adjust the sample size so that the cost of keeping a frequency is subexponential in $`x`$. We give these analytic arguments in full. The proof of Theorem 4 instead uses the reduced ratio of two small sums and two independent extensions of a common set of primes. Section 7 compares the results with a sufficient counting condition for an improved general exponent. The condition remains unproved, and the Erdős–Graham question remains open.

## 2 Fourier estimates and simultaneous near multiples

Write $`\Delta_p(v)=\operatorname{dist}(v,p\mathbb Z)`$. The characteristic function of a variable uniformly distributed on $`b`$ consecutive integers, divided by $`p`$, has modulus

(2.1)

```math
\frac{|\sin(\pi b v/p)|}{b|\sin(\pi v/p)|} \le \min\left(1,\frac{p}{2b\Delta_p(v)}\right), \qquad v=\frac{|t|}{2\pi},
```

at angular frequency $`t`$. At a zero of the denominator the modulus is one. This follows by summing the geometric progression. For nonnegative numbers $`f_p`$ on a set of $`T`$ primes, a uniform sample $`S`$ of $`k\le T`$ distinct primes satisfies

(2.2)

```math
\mathbb E\prod_{p\in S} f_p \le\left(\frac{1}{T}\sum_p f_p\right)^k .
```

Indeed, the left side is the normalised elementary symmetric sum. Replacing two entries by their mean can only increase it, by grouping the terms that contain both entries, exactly one or neither. Repeatedly averaging a largest and a smallest entry converges to the constant vector, since each step reduces the sum of squared deviations by half the squared range.

### 2.1 A one-sided Fourier criterion

We record the translated form of the Fourier criterion in [15, Section 3, equation (4) and its proof]. The version there has mean one and assumes an integral of size $`o(1)`$. Here we centre at $`\tau`$, allow a bounded integral, and choose the upper frequency cutoff in terms of the required accuracy.

**Lemma 2.1.** Fix $`0<c_1<c_2`$. Let $`X`$ be a finite sum of independent random variables with $`\mathbb E X=\tau`$. Suppose each summand differs from its mean by at most $`1/m`$, and $`c_1/m\le \sigma^2=\operatorname{Var}X\le c_2/m`$. There is a fixed $`\xi>0`$ such that for all sufficiently large $`m`$ and all $`V\ge m`$, the condition

(2.3)

```math
\int_{\xi m\le |t|\le V^3} |\mathbb E e^{it(X-\tau)}|\,dt\le1
```

implies $`\Pr(\tau-V^{-1}<X<\tau)>0`$. The constants are independent of the target.

*Proof.* For a centred summand $`Z`$ of variance $`v_Z`$ one has $`\mathbb E|Z|^3\le v_Z/m`$ and $`v_Z\le m^{-2}`$. For $`|t|\le\xi m`$, Taylor expansion at zero gives

```math
\log\mathbb E e^{itZ}=-v_Zt^2/2+O(v_Z|t|^3/m).
```

Indeed the quadratic error in the logarithm is $`O(v_Z^2t^4)`$, which is absorbed in the displayed error. Taking $`\xi`$ sufficiently small, the sum of these errors has modulus at most $`\sigma^2 t^2/4`$. Thus for $`\psi(t)=\mathbb E e^{it(X-\tau)}`$,

```math
|\psi(t)-e^{-\sigma^2 t^2/2}| \ll |t|^3 m^{-2}e^{-c t^2/m}.
```

The integral of this upper bound is $`O(1)`$.

Put $`g(w)=\max(0,1-|2w+1|)`$ and $`\widehat g(t)=\int_{\mathbb R} g(w)e^{-itw}\,dw`$. The piecewise linear formula gives $`|\widehat g(t)|\ll(1+t^2)^{-1}`$. Fourier inversion yields

```math
2\pi V\,\mathbb E g(V(X-\tau)) =\int_{\mathbb R}\widehat g(t/V)\psi(t)\,dt .
```

The part with $`|t|>V^3`$ is $`O(V^{-1})`$. By (2.3) and the preceding estimate, replacing $`\psi`$ on the whole line by $`e^{-\sigma^2t^2/2}`$ costs $`O(1)`$, including the exponentially small Gaussian tail beyond $`\xi m`$. The resulting integral is positive and of order $`\sqrt m`$, by inversion for a centred Gaussian whose density is comparable to $`\sqrt m`$ on $`[-1/V,0]`$. Since $`g`$ is positive precisely on $`(-1,0)`$, the assertion follows. ∎

### 2.2 Counting rounded frequencies

In the next two lemmas take $`H,U\ge0`$ and a positive integer $`k`$. For an integer $`q`$, let $`r_p(q)`$ be its unique representative in $`(-p/2,p/2]`$ modulo $`p`$. The next two lemmas isolate the dimension and separation arguments of [15, Section 5.1, proof of (9)]. We include the version with a variable fraction of eligible primes.

**Lemma 2.2 (Dimension).** Let $`p_1,\ldots,p_k\ge P`$ be primes, with repetitions permitted. Consider the vectors $`(r_{p_i}(q))_{i=1}^k`$ for integers $`0\le q\le U`$ whose coordinates have absolute value at most $`H+1`$. For positive integers $`d,M`$ suppose that

(2.4), (2.5)

```math
\begin{aligned} 2k\exp\left(-\frac{P^2}{8dM^2(H+1)^2}\right)& < 1/2, \\ (2M+1)^d/2& > 2dMU+1. \end{aligned}
```

Then the real span of these vectors has dimension less than $`d`$.

*Proof.* Suppose that the vectors of $`q_1,\ldots,q_d`$ are independent. Take a linear combination with independent coefficients uniform on the integers from $`-M`$ to $`M`$. On each coordinate $`i`$, Hoeffding's inequality [7, Theorem 2] bounds the probability of absolute value at least $`p_i/2`$ by $`2\exp(-P^2/(8dM^2(H+1)^2))`$. By (2.4), more than half of the coefficient vectors give combinations lying strictly inside every centred range. If two such combinations give the same integer combination of the $`q_j`$, their residue sums agree modulo each $`p_i`$, hence agree exactly. Independence gives the same coefficients. The integer combinations all lie in $`[-dMU,dMU]`$, contrary to (2.5). ∎

**Lemma 2.3 (Sampling and packing).** Let $`E_0`$ have $`T`$ distinct primes, let $`0<\rho\le1`$, and call $`q\in[0,U]\cap\mathbb Z`$ eligible if at least $`\rho T`$ primes of $`E_0`$ satisfy $`|r_p(q)|\le H+1`$. Suppose that on every sample of $`k`$ positions from $`E_0`$, with replacement, the vectors satisfying all the sampled bounds span a space of dimension at most $`d`$. Let $`s\ge1`$, and suppose every nonzero integer of absolute value at most $`U+s`$ has at most $`h`$ distinct prime divisors in $`E_0`$. Put

```math
F=\left(1+\frac{2(H+1)}s\right)^d,\qquad \nu=\frac{(2s+1)h}{T},\qquad J_*=\lceil4\rho^{-k}F\rceil .
```

If $`5F(\nu/\rho^2)^k\le 1/2`$, there are at most $`(1+s)J_*`$ eligible integers.

*Proof.* Partition the integers by their residues modulo $`\lfloor s\rfloor+1`$. Within one class distinct integers $`q,q'`$ have $`|q-q'|>s`$. If $`|r_p(q)-r_p(q')|\le s`$, the prime $`p`$ divides an integer in $`[q-q'-s,q-q'+s]`$. The interval excludes zero and contains at most $`2s+1`$ integers. Thus at most a fraction $`\nu`$ of the primes can give this inequality.

If a class contains $`J_*`$ eligible integers, fix that many before sampling. Keep an integer when all $`k`$ sampled bounds hold. Its survival probability is at least $`\rho^k`$. Two surviving vectors come within sup distance $`s`$ with unconditional probability at most $`\nu^k`$ per pair, counting survival in the event. Removing one endpoint of each close pair leaves an expected number at least

```math
J_*\rho^k-J_*^2\nu^k \ge \tfrac12 J_*\rho^k > F.
```

Here $`J_*\le5\rho^{-k}F`$. In the span of the surviving vectors, the sup-norm balls of radius $`s/2`$ about the remaining points are disjoint and contained in the ball of radius $`H+1+s/2`$. The ratio of volumes bounds their number by $`F`$, also valid in dimension zero. This contradiction proves the lemma. ∎

In both applications, rounding $`v=|t|/(2\pi)`$ to $`q`$ changes each distance by at most $`1/2`$. The set of real $`t`$ giving one rounded integer has length at most $`4\pi`$. The same bound holds with $`v=|j t|/(2\pi)`$ for any nonzero integer $`j`$.

## 3 One ordering for all lengths, deletions and targets

*Proof of Theorem 1.* Increase $`C_0`$ to at least one if necessary. Choose a large constant $`\Lambda\ge\max(256C_0^2,100)`$, to be fixed below. For now fix a length $`m`$ as in the theorem, and put

(3.1)

```math
u=m/\Lambda,\qquad T=\lceil128mu\rceil,\qquad y=u\log P,\qquad V=e^y.
```

We may take $`m_0`$ sufficiently large in terms of $`\Lambda`$ and $`C_0`$, so $`2m\le T\le N`$ and $`V\ge m`$. Condition a uniformly random ordering of $`E`$ on the unordered set $`E_0`$ of its first $`T`$ primes. For any fixed set of deleted positions among the first $`m`$, the remaining $`m'`$ primes form a uniform sample without replacement from $`E_0`$. Throughout the proof for one deletion pattern assume $`m'\ge0.9m`$.

**An integral common to all targets.** For a retained prime $`p`$, let $`C_p`$ be a random rounding of $`\tau p/m'`$ to its neighbouring integers with mean $`\tau p/m'`$. At an integer take the value itself. Independently take $`Z_p`$ uniform on the integers from $`-b_p`$ to $`b_p`$, where $`b_p=\lfloor p/(8m)\rfloor`$. Use independent choices for different primes. Since $`P/m\ge m/C_0^2`$, for sufficiently large $`m_0`$ the lower and upper estimates

```math
(1/2-1/8)p/m-1\le C_p+Z_p\le(5/3+1/8)p/m+1
```

put the coefficients in $`[0,\lfloor2p/m\rfloor]`$. The random sum $`X=\sum_{p\in S}(C_p+Z_p)/p`$ has mean $`\tau`$. Each centred term has absolute value at most $`1/m`$. Since $`\operatorname{Var}(Z_p)=b_p(b_p+1)/3`$ and $`\operatorname{Var}(C_p)\le1/4`$, its total variance is comparable to $`1/m`$ with absolute constants.

Take $`\xi`$ from Lemma 2.1 for these constants. For every $`p\in E_0`$, define $`f_p(t)=|\mathbb E e^{itZ_p/p}|`$ using the same uniform distribution even when $`p`$ is not selected. Conditional on $`S`$, the integrand in (2.3) is at most $`\prod_{p\in S}f_p(t)`$, independently of $`\tau`$. With $`v=|t|/(2\pi)`$, (2.1) gives an absolute $`C`$ such that

(3.2)

```math
f_p(t)\le\min(1,Cm/\Delta_p(v)),\qquad f_p(t)\le1-c_\kappa\quad\text{if }\Delta_p(v)\ge\kappa m
```

for any fixed $`\kappa>0`$, with $`c_\kappa>0`$ when $`m_0`$ is large. For the second bound it suffices to consider $`z=\Delta_p(v)/m\in[\kappa,2C]`$. There the exact modulus in (2.1) with $`b=2b_p+1`$ differs uniformly by $`o(1)`$ from $`|\sin(\pi z/4)/(\pi z/4)|`$, whose maximum is below one.

**Frequency sets defined on $`E_0`$.** In the range $`\xi m\le |t|\le V^3`$, let

```math
j_0=\lfloor 0.01\log_2 m\rfloor,\qquad J=\lfloor 0.01\log_2 P\rfloor,\qquad H_j=m2^j .
```

We have $`J>j_0`$ for $`m_0`$ sufficiently large. Write $`D_j`$ for the set of these frequencies for which $`\Delta_p(v)\le H_j`$ holds on at least

```math
\begin{cases} T\,2^{-j/4}/2 & (0\le j\le j_0),\\ k_1=\lceil5u\rceil & (j_0 < j\le J) \end{cases}
```

primes of $`E_0`$. We claim, for an absolute constant $`C_2`$, that

(3.3)

```math
|D_j|\le \exp(C_2 u(1+j)).
```

Here and below the size of a set of real frequencies denotes Lebesgue measure.

First let $`j\le j_0`$ and set $`z=2^j`$. Apply Lemmas 2.2 and 2.3 with

```math
\begin{gathered} H=mz,\quad U=V^3,\quad k=\lceil200u\rceil,\quad d=\lceil24u\rceil,\quad M=\lfloor P^{1/5}\rfloor,\\ s=m/(16z),\qquad h=4u,\qquad \rho=z^{-1/4}/2 . \end{gathered}
```

The rounded integers satisfy the required bounds. Indeed $`s\ge1`$, and $`U+s<e^{4y}`$, so a nonzero integer of this height contains at most $`4u`$ distinct prime divisors from the set. The exponent in (2.4) satisfies

```math
\frac{P^2}{8dM^2(H+1)^2} \gg_{C_0} P^{0.09}
```

by $`m\le C_0\sqrt P`$ and $`z\le m^{0.01}`$. This dominates $`\log k`$. For (2.5), the left side is at least $`P^{4.8u}/2`$ whereas the right side is at most $`2dP^{1/5+3u}+1`$. Finally

```math
F\le(66z^2)^{25u},\qquad \nu\le(128z)^{-1}.
```

In particular $`5F(\nu/\rho^2)^k`$ is at most $`5(66z^2)^{25u}(32\sqrt z)^{-k}=o(1)`$, uniformly in $`z\ge1`$. The count in Lemma 2.3, including $`\log(1+s)\le O(u)`$ for $`m_0`$ large in terms of $`\Lambda`$, proves (3.3) in this range.

For $`j>j_0`$, choose $`k_1`$ distinct primes witnessing membership in $`D_j`$ and record the centred residues of the rounded integer on them. These data determine the integer, since their product of moduli is at least $`P^{k_1}>V^3`$. Hence

```math
|D_j|\le4\pi T^{k_1}(2H_j+3)^{k_1}.
```

Here $`\log T\ll\log m\ll j`$, with absolute constants. This proves (3.3) even for arbitrarily large $`P`$.

**Classifying a frequency by its first successful scale.** If $`t\in D_0`$, choose $`0<\kappa<\min(1,\xi/(4\pi))`$. The interval of radius $`\kappa m`$ about $`v`$ excludes zero. Each of its integers has at most $`4u`$ prime factors in $`E_0`$, so fewer than $`T/2`$ primes have a multiple there, by $`(2\kappa m+1)4u<T/2`$. Equations (2.2) and (3.2) bound the expected product by $`e^{-c_3m}`$, for an absolute $`c_3>0`$.

If the least $`j`$ such that $`t\in D_j`$ lies in $`1\le j\le j_0+1`$, the preceding small scale failed. The mean of the $`f_p(t)`$ over $`E_0`$ is at most

```math
\min\bigl(1-c_4,\ 2^{-(j-1)/4}/2+C2^{-(j-1)}\bigr).
```

The first bound follows because at least half the primes have $`\Delta_p(v)>m`$. The second uses the actual fraction allowed at the preceding scale. Thus by (2.2) the expected product is at most $`e^{-c_5m(1+j)}`$. This argument also covers the transition to the first large scale.

For a later first success, fewer than $`k_1`$ primes met the preceding bound. In *every* retained sample at least $`m'-k_1\ge0.8m`$ factors are at most $`C2^{-(j-1)}`$, giving the same estimate after decreasing $`c_5`$. If no scale succeeds, the last bound instead gives at most $`e^{-c_6m\log P}`$ for the product, since $`2^J\ge P^{0.01}/2`$. The constants $`c_4,c_5,c_6`$ are positive and absolute.

**Completing the simultaneous choices.** Decrease $`c_5`$ to cover $`j=0`$ as well. Fix $`\Lambda`$ large enough that $`C_2/\Lambda<c_5/2`$ and $`3/\Lambda<c_6/2`$. Now take $`m_0`$ large enough for the preceding estimates. For $`I_S=\int_{\xi m\le|t|\le V^3}\prod_{p\in S}f_p(t)\,dt`$, integration and (3.3) give

```math
\mathbb E[I_S\mid E_0]\le \sum_{j=0}^{J}\exp((C_2u-c_5m)(1+j)) +2V^3e^{-c_6m\log P} \le e^{-2c_7m}
```

for some $`c_7>0`$. This is an expectation bound for a fixed deletion pattern. It holds also without conditioning on $`E_0`$. Markov's inequality gives $`\Pr(I_S>e^{-c_7m})\le e^{-c_7m}`$ for that pattern. Choose $`0<\epsilon\le0.1`$ so small that $`\epsilon\log(e/\epsilon)<c_7/2`$. There are at most $`(e/\epsilon)^{\epsilon m}`$ choices of at most $`\epsilon m`$ deleted positions, by the binomial theorem. A union bound allows even a choice made after inspection of the primes. The failure probability at length $`m`$ is at most $`e^{-c_7m/2}`$. Increasing $`m_0`$ once more, the sum of these bounds over $`m\ge m_0`$ is less than one. For every retained sample satisfying the integral bound, Lemma 2.1 applies to each $`\tau`$ with the same majorant. Thus one ordering suffices for all the choices in the theorem, with $`c=1/\Lambda`$. ∎

## 4 Uniform concentration at exponential resolution

For the rest of the paper assume (1.2). In this section we take $`a`$ fixed as in Theorem 2 and write

```math
\omega(a)=\frac{\delta+a}{1/2-\delta-a}.
```

The following estimate also allows a very small *fixed* proportion of nearby multiples. This matters for the product construction in Section 5.

**Lemma 4.1.** Fix $`C_H>0`$, $`0<\rho\le1`$, and a nonzero integer $`j`$. Suppose $`H\le C_H x^{1+a}L^2`$, $`H\ge1`$. The set of $`|t|\le e^x`$ for which $`\Delta_p(|jt|/(2\pi))\le H`$ for at least $`\rho N`$ primes of $`E`$ has measure at most

```math
\exp((\omega(a)+o(1))x).
```

The error is uniform in $`E`$ and $`H`$ with the displayed parameters fixed.

*Proof.* Choose fixed $`0<\vartheta<1/2-\delta-a`$ and $`D>1/\vartheta`$, then choose $`C_3>0`$ with $`2C_3>D(\delta+a)+1`$. Set

```math
\begin{gathered} M=\lfloor x^\vartheta\rfloor,\quad d=\lceil Dx/L\rceil,\quad k=\lceil C_3 x/\log L\rceil,\quad U=(1+|j|)e^x,\\ s=\frac{N}{1000xL},\qquad h=x/L . \end{gathered}
```

We apply Lemmas 2.2 and 2.3 to $`E_0=E`$, rounding $`|jt|/(2\pi)`$ to the nearest integer. The exponent in (2.4) is

```math
\gg \frac{x^{1-2\delta-2a-2\vartheta}}{L},
```

which dominates $`\log k`$. The two sides of (2.5) have logarithms $`(D\vartheta+o(1))x`$ and $`(1+o(1))x`$, respectively. The bound on the number of prime factors follows from $`\log(U+s)/\log P\le x/L`$ for large $`x`$.

The parameters in Lemma 2.3 now satisfy

```math
\nu\le(128L^2)^{-1},\qquad \log F\le (D(\delta+a)+o(1))x.
```

Indeed $`H/s\ll x^{\delta+a}L^4`$. The two useful properties of $`k`$ are $`k|\log\rho|=o(x)`$ and $`k\log L\sim C_3x`$. Consequently

```math
\log\big(5F(\nu/\rho^2)^k\big) \le (D(\delta+a)-2C_3+o(1))x .
```

The lemma bounds the number of integers by $`\exp((D(\delta+a)+o(1))x)`$, since $`1+s`$ is polynomial in $`x`$. Restoring real frequencies costs at most a factor $`4\pi`$. For each fixed choice of $`\vartheta,D`$ this bounds the limsup of the logarithm of the measure divided by $`x`$ by $`D(\delta+a)`$. Taking the infimum over these choices proves the claim. ∎

The following elementary smoothing inequality will be used twice. For a real random variable $`X`$ with characteristic function $`\psi`$ and for $`T>0`$,

(4.1)

```math
\sup_z\Pr(|X-z|\le1/T) \le \frac{2}{T}\int_{-T}^{T}|\psi(t)|\,dt .
```

Indeed

```math
\int_{-T}^T(1-|t|/T)e^{itw}\,dt =T\left(\frac{\sin(Tw/2)}{Tw/2}\right)^2
```

is nonnegative everywhere and at least $`T/2`$ for $`|w|\le1/T`$. Use $`w=X-z`$ and take expectations.

*Proof of Theorem 2.* Choose $`S`$ uniformly among $`m=\lceil100x\rceil`$ element subsets of $`E`$. Given $`S`$, select independent uniform integer coefficients from the intervals in $`\mathcal B_S`$. Write $`\psi_S(t)`$ for the conditional characteristic function of their sum $`s(u)`$. Take $`H=100m/\lambda`$ and apply Lemma 4.1 with $`j=1`$ and $`\rho=1/2`$. Outside the set counted there, at least half of $`E`$ satisfy $`\Delta_p(|t|/(2\pi))>H`$. For each such prime the single factor in (2.1) is at most $`p/(2(\lfloor\lambda p/m\rfloor+1)H)\le1/200`$. By (2.2) the expected modulus of the product is then at most $`0.51^m`$. On the counted set use the bound one. It follows that

```math
\mathbb E_S\int_{-e^x}^{e^x}|\psi_S(t)|\,dt \le \exp((\omega(a)+o(1))x)+2e^x\,0.51^m .
```

Fix a support minimising this integral. This choice depends neither on the centre of an interval nor on $`B`$. Apply (4.1) with $`T=e^x/x^B`$, bounding the integral by the one on the larger range. The factor $`2x^B`$ contributes only $`o(x)`$ to the logarithm. This proves (1.3). ∎

## 5 A separated product of arithmetic progressions

*Proof of Theorem 3.* Fix $`b`$ and $`B`$ as in the theorem. Choose an integer $`Q`$ sufficiently large that

(5.1)

```math
\frac{b\log(2Q-1)}{\log Q} < \theta(0),\qquad \frac{b(\log2+0.01\log(2Q))}{\log Q} < 0.04 .
```

From $`E`$ sample an ordered list $`p_1,\ldots,p_m`$ of distinct primes uniformly, with $`m=\lfloor bx/\log Q\rfloor`$. Conditionally on the list, take $`w_p`$ independently and uniformly from $`1,\ldots,U_p`$, where $`U_p=\lfloor p/(mQL^2)\rfloor`$. In particular $`U_p\to\infty`$ uniformly. For each fixed nonzero integer vector $`d`$ on the positions with $`|d_i|\le Q-1`$, consider the event

(5.2)

```math
\left|\sum_{i=1}^{m}\frac{d_iw_{p_i}}{p_i}\right| \le x^B\eta .
```

**At least $`m/100`$ nonzero entries.** Some nonzero integer $`j`$ occurs at least $`m/(200(Q-1))\ge\gamma_0 x`$ times, with $`\gamma_0=b/(400(Q-1)\log Q)>0`$ for large $`x`$. Fix these positions using $`d`$ alone. For each prime list, the modulus of the conditional characteristic function of the difference in (5.2) is at most the product of the moduli on these positions. When we average this upper bound over prime lists, the primes in the fixed positions form a uniform sample without replacement from all of $`E`$.

Choose a fixed $`0<\rho<1/4`$ with $`(2\rho)^{\gamma_0 x}\le e^{-3x}`$, and take $`H=mQL^2/\rho`$. By Lemma 4.1 at $`a=0`$, the frequencies $`|t|\le e^x`$ for which at least $`\rho N`$ primes satisfy $`\Delta_p(|jt|/(2\pi))\le H`$ have measure at most $`\exp((\omega(0)+o(1))x)`$. Elsewhere every prime with greater distance gives a factor at most $`p/(2U_pH)\le\rho`$. Thus the expected product of moduli is at most $`(2\rho)^{\gamma_0 x}`$ by (2.2). Apply (4.1) conditionally with $`T=e^x/x^B`$ and then average over the list. The probability of (5.2) is at most $`\exp(-(\theta(0)-o(1))x)`$. The estimate is uniform in $`d`$ since $`Q`$ and $`\rho`$ are fixed and there are only $`2(Q-1)`$ possible nonzero values of $`j`$. The first inequality of (5.1) pays for all $`(2Q-1)^m`$ possible vectors in this bound.

**Fewer than $`m/100`$ nonzero entries.** Fix the list of primes. Since $`0<|d_i|w_{p_i}<p_i`$ on the support, the reduced denominator of the sum is exactly the product of the primes on that support. This follows by clearing denominators and reducing modulo each of these primes. In particular the sum is nonzero, so the event is impossible if the product is less than $`e^x/x^B`$.

Otherwise, if some prime $`p_i`$ on the support is at least $`e^{x/3}`$, expose all other steps. The conditional probability of (5.2) is at most

```math
\frac{1+2p_i x^B e^{-x}}{U_{p_i}} \le e^{-x/3+o(x)} .
```

If all support primes are smaller, take support positions in order until their product $`D`$ first reaches $`e^{x/3}`$. Then $`D<e^{2x/3}`$. Expose the steps outside these positions. Different choices of the unexposed steps give distinct sums by reduction modulo the primes dividing $`D`$. Their spacing is at least $`1/D>2x^B\eta`$, so at most one choice works. Furthermore,

```math
\sum_{p\mid D}\log U_p \ge \left(1-\frac{1}{2-\delta}-o(1)\right)\log D > 0.16x ,
```

since $`U_p\ge p/(2mQL^2)`$, $`\log(2mQL^2)=(1+o(1))L`$ and $`\log p\ge(2-\delta)L`$. Thus the probability is at most $`e^{-0.16x}`$ for large $`x`$ in both cases. There are at most $`2^m(2Q)^{m/100}`$ such vectors, and the second inequality of (5.1) suffices.

The probability of any collision tends to zero. Every difference of two distinct coefficient choices has one of the forms just excluded. The mass bound follows by summing $`(Q-1)w_p/p\le 1/(mL^2)`$. ∎

## 6 Consecutive coefficients on every small coordinate set

Here we prove Theorem 4. The large number of possible integer differences makes a direct count of all short differences expensive. We first bound the probability of two differences pointing in different directions. We then expose two extensions of the same random set of primes. A single short difference on each extension, using its entire support, would usually produce two different directions on the union.

### 6.1 A common range of primes

Partition the given primes into dyadic intervals. The bound on $`\log p`$ gives $`O_{C_1}(L^2)`$ intervals. Let $`F`$ be a most populous class and write

```math
p_*=\min F,\quad \gamma=\frac{\log p_*}{L},\quad h=\gamma-1,\quad A=1-\delta,\quad g=\max(2,\gamma).
```

Thus $`|F|=x^{1+A+o(1)}`$, $`2-\delta\le\gamma\ll_{C_1}L`$, and $`p_*\le p<2p_*`$ on $`F`$. Set

(6.1)

```math
n=\left\lceil\frac{x}{\log(H_{p_*}+1)}\right\rceil+4 =(1+o(1))\frac{x}{hL}.
```

The error is uniform in these ranges, since $`\log(H_p+1)=hL+O(\log L)`$ for all $`p\in F`$. In particular $`n\le b_0`$ for large $`x`$. Call an integer vector $`d`$ on $`F`$ a short difference if it is nonzero and

(6.2)

```math
|d_p|\le D_* H_p,\qquad |s(d)|\le D_*\eta .
```

This definition is unchanged by adjoining zero coordinates. All nonzero entries have absolute value less than their primes.

**Lemma 6.1.** There are absolute constants $`\sigma,c_8>0`$ such that a uniform sample of at most $`(\beta+\sigma)n`$ distinct primes of $`F`$, of any fixed size in this range, supports two linearly independent short differences with probability at most $`e^{-c_8 x}`$.

*Proof.* When $`\gamma\ge2.34`$, the logarithm of the product of all sampled primes is at most

```math
\left((\beta+\sigma)\frac{\gamma}{\gamma-1}+o(1)\right)x .
```

Since $`\beta\cdot 2.34/1.34<0.998`$, we may take $`\sigma>0`$ small enough that this is bounded above by $`0.999x`$. A nonzero difference has a nonzero sum by reduction modulo any prime on its support. Its absolute value is therefore at least $`e^{-0.999x}>D_*\eta`$. We may assume $`2-\delta\le\gamma<2.34`$ from now on.

**Two numerators on the union of the supports.** Keep the sample ordered. Fix a nonempty set of $`l`$ positions which is to be the union of the two supports. We may sum the resulting probability bounds over all choices at a cost at most $`2^n=e^{o(x)}`$. The list at these positions is itself a uniform ordered sample from $`F`$. Write $`J`$ for its set of primes, $`Q_J=\prod_{p\in J}p`$, and

```math
y=l\gamma L/x,\qquad C=y/2,\qquad \kappa=\max(0,y-1).
```

For the proposed two differences $`d,d'`$, let

```math
k=\sum_{p\in J}(Q_J/p)d_p,\qquad k'=\sum_{p\in J}(Q_J/p)d'_p .
```

Both integers are nonzero. At every $`p\in J`$ the pair $`(d_p,d'_p)`$ is nonzero modulo $`p`$, so $`p`$ cannot divide both $`k`$ and $`k'`$. Since $`\log Q_J=yx+O(l)`$,

(6.3)

```math
\begin{gathered} 1-o(1)\le y\le(\beta+\sigma)\gamma/h+o(1),\\ \max(|k|,|k'|)\le \exp((\kappa+o(1))x). \end{gathered}
```

All upper bounds in (6.3) may be taken deterministic before the sample is revealed, using $`2p_*`$ in place of $`p`$.

Write $`(k,k')=\ell(a,a')`$, where the integer pair $`(a,a')`$ is primitive and its first entry is positive, and put $`q=\max(|a|,|a'|)`$. Then for every $`p\in J`$,

(6.4)

```math
a'd_p\equiv a d'_p\pmod p .
```

If $`q\le x^{0.9}`$, then $`2qD_*H_p<p`$ for all large $`x`$, so (6.4) is an equality over the integers. This gives dependent differences. We bound the probability that a pair with $`q>x^{0.9}`$ occurs.

**Two parts of the sample.** Split the $`l`$ positions into a front part of $`f=\lceil l/2\rceil+\lceil l/\sqrt L\rceil`$ positions and the rest. Their respective prime products $`M,U`$ satisfy $`U<M`$, since $`p_*\le p<2p_*`$ and $`l\gg x/L`$. After revealing the front part, $`U`$ is uniform on $`\binom{|F|-f}{l-f}`$ distinct products, by unique factorisation. Their number is

(6.5)

```math
\exp\big((AC/\gamma+o(1))x\big).
```

Indeed, $`l-f=(C/\gamma+o(1))x/L`$ and $`\log((|F|-f)/(l-f))=(A+o(1))L`$.

Classify $`q`$ into dyadic ranges $`q_0\le q<2q_0`$ and set $`z=(\log q_0)/x`$, so $`0\le z\le\kappa+o(1)`$. For a fixed primitive pair in this range the number of possible multipliers $`\ell`$ is at most $`\exp((\kappa-z+o(1))x)`$. For each front prime $`p`$, define the lattice

```math
\mathcal L_p=\{(u,u')\in\mathbb Z^2: a'u-a u'\equiv0\pmod p\}
```

of determinant $`p`$. Write $`D_p`$ for the least sup norm of a nonzero lattice point. Round $`\min(1,\log D_p/L)`$ upwards to the grid of mesh $`1/\lceil\sqrt L\rceil`$ in $`[0,1]`$, giving $`t_p`$. We will enumerate assignments of these numbers to *positions* before exposing the primes. The cost is $`\exp(O(f\log L))=\exp(o(x))`$.

**Three bounds for a front prime.** Write $`\varepsilon_*=10^{-6}`$. The first bound counts possible values of $`U`$ modulo $`p`$. The number of nonzero pairs in $`\mathcal L_p`$ of sup norm at most $`D_*H_p`$ is

(6.6)

```math
\ll (D_*H_p)^2/p+D_*H_p/D_p \ll x^{h-t_p+2\varepsilon_*+o(1)} .
```

For the first estimate, if the box contains a nonzero point, then $`D_p\le D_*H_p`$. Lines parallel to a shortest vector and containing lattice points are separated by at least $`p/(\sqrt2D_p)`$, by the determinant. Each line contributes $`O(D_*H_p/D_p)`$ points. For the second estimate use $`2h-\gamma=h-1`$ and $`D_p\ge x^{t_p-o(1)}`$. For fixed $`k,k'`$, each candidate pair gives at most one $`U\bmod p`$, since

```math
(k,k')\equiv (M/p)U(d_p,d'_p)\pmod p
```

and at least one coordinate of the pair is nonzero modulo $`p`$. The Chinese remainder theorem and $`0<U<M`$ thus give an upper bound on the number of possible $`U`$ by multiplying (6.6) over front primes.

Second, given $`p`$ and its assigned value $`t_p`$, the number of possible projective classes $`[a:a']`$ modulo $`p`$ is at most $`x^{g t_p+o(1)}`$. For $`t_p=1`$ use all $`p+1`$ classes. Otherwise a shortest vector of norm at most $`x^{t_p}`$ is nonzero modulo $`p`$ and determines the class by (6.4), applied to that vector. There are $`O(x^{2t_p})`$ such vectors.

Third, for a given primitive pair with $`q>x^{0.9}`$ and a specified grid value $`t`$, a fresh prime drawn uniformly from the remaining pool has the specified value with probability at most

(6.7)

```math
x^{-(A-2t)_++o(1)},\qquad r_+=\max(r,0).
```

Only $`2t<A`$ requires proof. A nonzero vector of norm at most $`x^t`$ gives a nonzero integer $`a'u-au'`$, since an exact integer multiple of the primitive pair has norm at least $`q`$ unless it vanishes. The integer has absolute value at most $`e^{O(x)}`$, so at most $`O(x/L)`$ of the available primes can divide it. Enumerate $`O(x^{2t})`$ vectors and divide by the remaining pool size $`x^{1+A+o(1)}`$. This estimate is uniform in the previously exposed prime values.

**Reconstructing the primitive pair.** Fix the dyadic range and the assignment of grid values. Order the front positions by their assigned values, breaking ties by position. First reveal the primes in the first $`j`$ of these positions, where $`j`$ is least with $`p_*^j>8q_0^2`$. We have

```math
j\gamma L/x=2z+o(1),\qquad 1\le j < f .
```

Indeed, $`f\gamma L/x=C+o(1)`$, and for small enough $`\sigma`$ the bounds in (6.3) give $`C-2\kappa>0.28`$. With one projective class specified at each revealed prime, there is at most one primitive pair in the range with our sign convention. The cross product of two candidates would be divisible by the product of these primes while having absolute value less than $`8q_0^2`$.

Let $`v,w`$ be the average assigned values on the first $`j`$ and the remaining $`f-j`$ front positions, respectively, so $`0\le v\le w\le1`$. By the second bound above there are at most

```math
\exp\big((2zgv/\gamma+o(1))x\big)
```

possible primitive pairs conditional on the first $`j`$ primes. For each, reveal the remaining front primes in the chosen order. By (6.7) and convexity, the conditional probability of meeting all their assigned values is at most

```math
\exp\left(\left(-\frac{(C-2z)(A-2w)_+}{\gamma}+o(1)\right)x\right).
```

This exposure is of fixed positions in an ordinary random sample. We have imposed no conditioning that sorts primes by their actual lattice minima.

For each surviving pair and multiplier, apply (6.6) and divide by (6.5) to bound the probability for the remaining product $`U`$. Combining the bounds, the logarithm of the probability divided by $`x`$ is at most

```math
\begin{aligned} &\kappa-z+\frac{2zgv}{\gamma} +\frac{(h-A+2\varepsilon_*)C-2zv-(C-2z)w}{\gamma}\\ &\hspace{36mm} -\frac{(C-2z)(A-2w)_+}{\gamma}+o(1). \end{aligned}
```

The coefficient of $`v`$ is nonnegative. Replacing $`v`$ by $`w`$ gives $`B(w,z)+2\varepsilon_* C/\gamma+o(1)`$, where

(6.8)

```math
B(w,z)=\kappa+\frac{(h-A-w)C}{\gamma} +\left(\frac{2gw}{\gamma}-1\right)z -\frac{(C-2z)(A-2w)_+}{\gamma}.
```

**Checking the numerical margin.** First take the closed limiting ranges

```math
2-\delta\le\gamma\le2.34,\quad 1\le y\le\max(1,\beta\gamma/(\gamma-1)),\quad 0\le z\le\kappa.
```

For fixed $`z`$, the expression in (6.8) is affine in $`w`$ on each of $`[0,A/2]`$ and $`[A/2,1]`$. It therefore suffices to check $`w=0,A/2,1`$. At $`A/2`$ we have $`gA/\gamma\le1`$, giving the bound

```math
B_{\rm mid}=\kappa+(\gamma-1-1.5A)C/\gamma .
```

At zero the bound is smaller, since $`2A/\gamma\le1`$. At one the bound is $`2g\kappa/\gamma+(\gamma-2-A)C/\gamma`$, which exceeds $`2B_{\rm mid}`$ by at most

```math
2(g/\gamma-1)\kappa+(2A-\gamma)C/\gamma\le 0.000002 ,
```

using $`\kappa<0.15`$. The bound $`B_{\rm mid}`$ increases with $`y`$ on this range. At $`y=1`$ it is less than $`-0.03`$, and at $`y=\beta\gamma/(\gamma-1)\ge1`$ it equals

```math
\beta\,\frac{1.5\gamma-1.25+0.75\delta}{\gamma-1}-1 < -0.00004 ,
```

since the maximum of this expression, at $`\gamma=2-\delta`$, equals $`-88571/1999980000`$. The additional term $`2\varepsilon_*C/\gamma`$ is less than $`10^{-6}`$. By continuity on the compact limiting ranges, a uniform negative bound persists for all sufficiently small fixed $`\sigma>0`$ and the uniform $`o(1)`$ errors above. Summing over the $`O(x)`$ dyadic ranges, the grid assignments and the choices of the union of the supports costs $`\exp(o(x))`$. This proves the lemma. ∎

### 6.2 Two extensions of a common set

*Proof of Theorem 4.* It suffices to find $`n`$ distinct primes of $`F`$ on which no short difference has support of size at most $`\beta n`$. For $`\gamma\ge2.34`$ this follows directly from the product estimate at the beginning of the preceding proof. Suppose now that $`2-\delta\le\gamma<2.34`$. For $`1\le l\le\beta n`$ let $`\pi_l`$ be the probability that a uniform $`l`$-element subset is the *exact* support of some short difference. If $`\pi_l>0`$, the product of the $`l`$ primes must be at least $`(D_*\eta)^{-1}`$, so $`l\ge(1-o(1))hn/\gamma>0.48n`$.

Shrink $`\sigma`$ from Lemma 6.1 if necessary, and put $`j=\lfloor\sigma n/2\rfloor`$. For an $`l`$ with $`\pi_l>0`$, draw a uniform set of $`l-j`$ primes. Independently conditional on this set, extend it twice, each time by a uniform $`j`$-element subset of its complement in $`F`$. The conditional success probability for one extension has mean $`\pi_l`$. Thus both extensions succeed with probability at least $`\pi_l^2`$, by the second moment inequality. Identical extensions have probability $`\binom{|F|-l+j}{j}^{-1}`$. If distinct extensions succeed, the two witnesses have different supports and are linearly independent. Conditional on its size alone, the union of the two extensions including the common set is uniform by permutation symmetry. Its size is at most $`l+j\le(\beta+\sigma)n`$. Consequently

(6.9)

```math
\pi_l^2\le e^{-c_8x}+\binom{|F|-l+j}{j}^{-1}.
```

Here $`j\gg_\sigma x/L`$ and $`\log((|F|-l+j)/j)=(A+o(1))L`$. It follows that $`\pi_l\le e^{-c_9 x}`$ for a fixed $`c_9>0`$. A union bound over at most $`2^n=e^{o(x)}`$ position sets of a uniform sample of size $`n`$ gives the required choice.

Put these $`n`$ primes first and continue the ordering arbitrarily. By (6.1) the stopping prefix $`S`$ ends among the first $`n`$ terms. Its last prime increases $`\log V`$ by at most $`O_{C_1}(L^2)`$. All the quantities $`\log(H_p+1)`$ for the first $`n`$ terms differ by $`O(1)`$, so $`|S|=(1+o(1))n`$, and any $`\lfloor\beta|S|\rfloor`$ of its coordinates contribute $`(\beta+o(1))x`$ to $`\log V`$. The support bound (1.5) follows since $`\beta|S|\le\beta n`$. Applying it to the difference of two coefficient vectors gives the stated separation. ∎

**A consequence for the whole box.** For the stopping prefix define $`\mathcal B=\prod_{p\in S} \{0,\ldots,H_p\}`$. Take $`J\subset S`$ of size $`\lceil(1-\beta)|S|\rceil`$. Projection onto $`J`$ is injective on the integer differences with $`|d_p|\le H_p`$ and $`|s(d)|\le\eta`$. Indeed, subtracting two with the same projection would contradict (1.5) once $`D_*\ge2`$. Counting pairs with a given difference now yields

```math
\begin{aligned} \frac{1}{V}\#\{(u,v)\in\mathcal B^2: |s(u-v)|\le\eta\} &=\sum_{\substack{|d_p|\le H_p\\ |s(d)|\le\eta}} \prod_{p\in S}\left(1-\frac{|d_p|}{H_p+1}\right)\\ &\le\prod_{p\in J}(H_p+1) =\exp\big((1-\beta+o(1))x\big). \end{aligned}
```

In the inequality we dropped the factors outside $`J`$ and summed each remaining triangular weight over all its integer arguments.

## 7 Comparison with a sufficient counting condition

We explain how an estimate for separated sums could be used in the general approximation problem. The argument in this section uses two results from the geometry of numbers. The proofs in Sections 3–6 are independent of these results.

Assume (1.2), put $`\alpha=x^{-2\delta}`$ and let

```math
\mathcal V_\lambda(E)= \left\{s(a): a\in\mathbb Z^E,\quad \sum_{p\in E}\frac{|a_p|}{p}\le\lambda,\quad \max_{p\in E}\frac{|a_p|}{p}\le\alpha\lambda\right\}.
```

Write $`\mathcal W_\lambda(E)`$ for the larger set obtained by imposing only the bound on total absolute mass. Thus $`\mathcal V_\lambda(E)\subseteq\mathcal W_\lambda(E)`$. For a bounded set $`F\subset\mathbb R`$, let $`\mathcal N_\eta(F)`$ be the number of half-open intervals $`[j\eta,(j+1)\eta)`$, $`j\in\mathbb Z`$, meeting $`F`$.

Two kinds of coefficients enter the next proposition. The available multiplicities $`b_p`$ must supply at least $`\alpha`$ units of mass per prime. The signed integers defining $`\mathcal V_\lambda(E)`$ contribute at most $`\alpha\lambda`$ per prime in absolute value. The latter set is defined from the primes alone, independently of the available multiplicities.

**Proposition 7.1.** Suppose that $`b_p`$ are nonnegative integers with $`b_p/p\ge\alpha`$ for every $`p\in E`$ and that

(7.1)

```math
s(a)\notin(1-\eta,1]\quad \text{for all integers }0\le a_p\le b_p .
```

There are $`r\in\mathbb N`$ and $`\rho>0`$ satisfying

(7.2)

```math
\frac{x^{1-\delta}}{L^{3/2}}\ll r\ll\frac{x}{L}, \qquad \rho\ll L^{3/2},
```

such that for every $`x^{-0.8}\le\lambda\le1/10`$ and $`v\in\mathbb R`$,

(7.3)

```math
\mathcal N_\eta(\mathcal V_\lambda(E)+v) \ll \frac{e^x}{\lambda}(28\lambda\rho)^r.
```

In particular, for some absolute $`c_{10}>0`$,

(7.4)

```math
\mathcal N_\eta(\mathcal V_{L^{-2}}(E)+v) \le\exp\left(x-c_{10}\frac{x^{1-\delta}\log L}{L^{3/2}}\right).
```

These bounds on $`\mathcal V_\lambda(E)`$ require no upper cutoff on the primes. If in addition $`\log p\le C_1 L^2`$ throughout $`E`$, with $`C_1`$ fixed, then (7.4) also holds for $`\mathcal W_{L^{-2}}(E)`$ in place of $`\mathcal V_{L^{-2}}(E)`$, with a possible decrease in $`c_{10}`$.

*Proof.* *A projection of small volume.* Let $`t_0=1-\eta/2`$ and consider the full-dimensional convex body

```math
K=\{y\in\mathbb R^E: 0\le y_p/p\le\alpha,\quad |s(y)-t_0|\le\eta/4\}.
```

The point with $`y_p/p=t_0/N`$ is interior, since $`N\alpha\to\infty`$. Every integer point of $`K`$ would have $`0\le y_p\le\alpha p\le b_p`$ and $`1-\eta<s(y)<1`$, contrary to (7.1). Thus its covering radius relative to $`\mathbb Z^E`$ is at least one. Indeed, after translating an interior point to the origin we still have a translate missing the lattice. The same is true for every smaller homothetic copy. A covering by lattice translates would force every translate of the body to meet the lattice.

We use the general convex body bound of Letwin, Reis and Rothvoss [10, Corollary 1.3]. For a convex body $`K`$ and full-rank lattice $`\Lambda`$ in dimension $`N`$, their bound for the least dilation whose lattice translates cover the space is

```math
\mu(\Lambda,K)\ll \log^{3/2}(2N)\sup_{W} \left(\frac{\det(\Pi_W\Lambda)} {\operatorname{vol}_{\dim W}(\Pi_W K)}\right)^{1/\dim W},
```

where the supremum runs over nonzero subspaces $`W`$ for which the orthogonal projection $`\Pi_W\Lambda`$ is a lattice in $`W`$. Choose a projection for which the quantity inside the supremum is at least a sufficiently small constant times $`L^{-3/2}`$, using $`\log(2N)\asymp L`$. In a basis of the projected lattice the projection is a linear map $`A`$ with $`A\mathbb Z^E=\mathbb Z^r`$, $`r=\dim W`$, and

```math
\rho=\operatorname{vol}_r(AK)^{1/r} \ll L^{3/2}.
```

Choose $`r`$ independent columns of the integer matrix $`A`$. Their determinant has absolute value at least one. Put $`b=\min(\alpha,1/r)/32`$. For $`r\ge2/\alpha`$ put mass $`t_0/r`$ on each of these coordinates and zero elsewhere. For $`r<2/\alpha`$ put mass $`\alpha/4`$ on each of them and spread the remaining mass uniformly over the other coordinates. This is possible since $`N\alpha\to\infty`$. The selected masses $`y_p/p`$ can be varied by amounts in $`[-b,b]`$ provided the sum of the variations has absolute value at most $`\eta/4`$. This retains a proportion $`\gg\eta`$ of the cube. Indeed, the sum of independent uniform variables on $`[-b,b]`$ has an even density nonincreasing on the positive half-line, by successive convolution with a symmetric interval, and is supported on $`[-rb,rb]`$ with $`rb\le1/32`$. Converting back from masses to coordinates and using the determinant bound gives

```math
\rho^r\gg\eta(2Pb)^r,\qquad r\log(2Pb/\rho)\le x+O(1).
```

Since $`r\le N`$ and $`\alpha\ge1/N`$, the ratio $`2Pb/\rho`$ is $`\gg P/(NL^{3/2})\gg\sqrt L`$. This first gives $`r\ll x/\log L`$. Now both $`1/r`$ and $`\alpha`$ are $`\gg(\log L)/x`$, so $`P\ge x^{2-\delta}`$ gives $`\log(2Pb/\rho)\ge0.9L`$ for large $`x`$, hence $`r\ll x/L`$.

*A lower bound for the dimension.* Set $`D=AK-AK`$. We have $`\operatorname{vol}_r D\le4^r\operatorname{vol}_r(AK)`$. For each $`z\in D/2`$, the intersection of $`AK`$ with $`AK+z`$ contains a translate of $`AK/2`$, by convexity. Integrating the intersection volumes over all $`z`$ gives $`\operatorname{vol}_r(AK)^2`$, proving the bound. For the polar $`D^\circ=\{v:\sup_{z\in D}\langle v,z\rangle\le1\}`$ the symmetric inverse Santal\'o inequality in [14, Theorem 35] gives

```math
\operatorname{vol}_r(D^\circ)^{1/r}\gg\frac{1}{r\rho},
```

since the $`r`$-th root of the volume of the Euclidean unit ball is $`\gg r^{-1/2}`$. For $`W_0=C r\rho`$ with a sufficiently large absolute $`C`$, some translate of $`(W_0/2)D^\circ`$ contains two distinct integer points, by averaging over a unit cube. Their difference $`v_0\ne0`$ belongs to $`W_0D^\circ`$.

The integers $`d_p=p(A^\top v_0)_p`$ are therefore such that $`\sum d_p y_p/p`$ varies by at most $`W_0`$ on $`K`$. Let $`q`$ be an integer median of the $`d_p`$ and put $`k=\lceil2/\alpha\rceil`$. Distributing total mass $`t_0`$ uniformly over the largest $`k`$ entries or over the smallest $`k`$ entries gives two points of $`K`$. The means of the two groups differ by at most $`W_0/t_0\le2W_0`$. The median and all entries outside the two groups lie between these means. In each extreme group, the absolute deviations from $`q`$ sum to at most $`2kW_0`$, since all deviations there have the same sign. Thus $`|d_p-q|\le2W_0`$ off the groups and $`|d_p-q|\le2kW_0`$ everywhere. Also $`|d_p|\le 2e^x W_0`$, by placing mass $`\alpha/2`$ on that coordinate, distributing the rest uniformly to reach $`t_0`$, and varying the given mass by $`\pm\eta/4`$.

If $`|q|\le2W_0`$, the bounds on $`r,\rho`$ would give

```math
|d_p|\le(2+2k)W_0 \ll x^{1+2\delta}\sqrt L < P \quad(p\in E).
```

Since $`p\mid d_p`$, this would force $`A^\top v_0=0`$, which is impossible. Thus the interval $`[q-2W_0,q+2W_0]`$ misses zero. Each integer in it has absolute value at most $`e^{2x}`$ and hence at most $`O(x/L)`$ prime divisors from $`E`$. Together these integers must account for at least $`N-2k`$ primes. Hence $`N-2k\ll(1+W_0)x/L`$. As $`k=o(N)`$ and $`NL/x\to\infty`$, this gives $`W_0\gg NL/x`$ and $`r\gg NL/(xL^{3/2})\gg x^{1-\delta}/L^{3/2}`$, proving (7.2).

*Counting occupied intervals.* Define $`u_p=p/N`$ and $`t=Au`$. Since $`(t_0\pm\eta/4)u\in K`$, we have $`(\eta/2)t\in D`$. For any real vector $`a`$ with $`\sum |a_p|/p\le\lambda`$ and $`\max |a_p|/p\le\alpha\lambda`$, we claim that

(7.5)

```math
A(a-s(a)u)\in4\lambda D .
```

In fact, $`b'=(a-s(a)u)/(4\lambda)`$ has $`s(b')=0`$. The total absolute mass of $`b'`$ is at most $`(\lambda+|s(a)|)/(4\lambda)\le1/2`$. Its positive and negative parts therefore each have mass at most $`1/4`$. Also $`|b'_p|/p\le(\alpha+1/N)/4\le\alpha/2`$. Add the same multiple of $`u`$ to both parts to raise their masses to $`t_0`$. This increases each individual mass by at most $`1/N\le\alpha/2`$, so both resulting points are in $`K`$.

Let $`F`$ be the closed $`\lambda\eta`$-neighbourhood of $`\mathcal V_\lambda(E)`$. For each $`z\in F`$ we have

```math
zt\in\mathbb Z^r+6\lambda D .
```

Indeed, apply (7.5) to an integer witness for the nearby sum, use $`Aa\in\mathbb Z^r`$, and allow $`2\lambda D`$ for the displacement along $`t`$.

On the $`r`$ independent columns chosen above let $`U_p`$ be independent uniforms on $`[0,1]`$, with all other entries of $`U`$ zero. Put $`Z=AU`$ and $`\tau=s(U)`$. The image of $`Z`$ in $`\mathbb R^r/\mathbb Z^r`$ is uniform, since a nonsingular integer matrix induces a surjective endomorphism of the torus. Moreover

```math
\lambda_0=\max\{r/P,1/(\alpha P)\}=o(x^{-0.8}),\qquad Z-\tau t\in4\lambda_0D\subset\lambda D
```

by (7.5), whose proof works for every positive amplitude. For fixed $`w\in\mathbb R`$, the event $`w+\tau\in F`$ implies $`wt+Z\in\mathbb Z^r+7\lambda D`$, giving

```math
\Pr(w+\tau\in F)\le\operatorname{vol}_r(7\lambda D) \le(28\lambda\rho)^r .
```

Only the marginal law of $`Z`$ is needed, even though $`\tau`$ and $`Z`$ use the same uniforms. For each realization, $`F-\tau\subset[-2,2]`$, since $`\lambda\le1/10`$ and $`0\le\tau\le r/P`$. Integration gives

```math
|F|=\int_{-2}^{2}\Pr(w+\tau\in F)\,dw \le4(28\lambda\rho)^r .
```

Of the occupied cells for the translate by $`v`$, take the larger parity class of cell indices and one witness in each. After translating back, their $`\lambda\eta`$-neighbourhoods are disjoint and lie in $`F`$. This proves (7.3).

For $`\lambda=L^{-2}`$, we have $`\log(28\lambda\rho)\le-\tfrac12\log L+O(1)`$. By (7.2) the loss $`\log(1/\lambda)=2\log L`$ is negligible compared with $`r\log L`$. This proves (7.4) for $`\mathcal V_{L^{-2}}(E)`$.

To obtain the optional estimate for $`\mathcal W_{L^{-2}}(E)`$, assume now that $`\log p\le C_1L^2`$ for every $`p`$. At most $`1/\alpha`$ coordinates of a witness have $`|a_p|/p>\alpha\lambda`$. Recording their positions and integer values costs at most $`\exp(O_{C_1}(x^{2\delta}L^2))=\exp(o(r))`$ choices, since $`|a_p|\le p\lambda`$. For each record replace the exceptional entries by zero, keeping the same $`N`$ primes. The remaining sum lies in $`\mathcal V_\lambda(E)`$ and the record specifies a translation. Apply (7.3) on the original $`E`$ and sum over records. The extra factor is absorbed by decreasing $`c_{10}`$ if necessary. ∎

### 7.1 The remaining quantitative gap

**Available and required lower bounds.** Set $`\lambda=L^{-2}`$ and $`Z_x=x^{1-\delta}/L^{3/2}`$. The coefficient boxes of Theorems 2 (at $`a=0`$), 3 and 4 give sums in $`\mathcal V_\lambda(E)`$ under their respective hypotheses. Indeed the total mass is at most $`\lambda`$, and the individual mass is at most $`\lambda/m`$ or $`\lambda/b_0`$, with $`m,b_0\ge1/\alpha`$ for large $`x`$. For all $`E`$ satisfying (1.2), Theorem 2 and greedy selection at $`B=0`$ therefore give

```math
\log\mathcal N_\eta(\mathcal V_{L^{-2}}(E)) \ge \left(1-\frac1{49999}-o(1)\right)x ,
```

since two sums at distance greater than $`\eta`$ occupy different cells. The loss $`x/49999`$ exceeds the saving $`c_{10}Z_x\log L`$ in (7.4) by a factor tending to infinity. Theorem 1 has a different limitation. At the lower end $`P\asymp NL^2`$, even $`m\asymp\sqrt N`$ gives $`m\log P\asymp x^{1-\delta/2}\sqrt L=o(x)`$. This last estimate does not hold uniformly for arbitrary $`P\ge NL^2`$.

Consider the following *unproved hypothesis*. Suppose there exists $`x_0`$ such that for every real $`x\ge x_0`$ and every $`E`$ satisfying (1.2) we have

(7.6)

```math
\log\mathcal N_\eta(\mathcal V_{L^{-2}}(E)) \ge x-\frac{x^{1-\delta}}{L^{3/2}} .
```

This hypothesis concerns only the primes and the prescribed coefficient bounds. In particular it keeps $`\max_p |a_p|/p\le\alpha L^{-2}`$ and allows arbitrarily large primes.

**Excluding a set of $`N`$ primes under the hypothesis.** If every prime of such an $`E`$ is available with $`b_p/p\ge\alpha`$ and (7.1) holds, apply (7.4) at $`v=0`$. Combining it with (7.6) on exactly the same set gives

```math
x-Z_x \le\log\mathcal N_\eta(\mathcal V_{L^{-2}}(E)) \le x-c_{10}Z_x\log L .
```

This is impossible once $`c_{10}\log L>1`$. The argument uses the bound for $`\mathcal V_{L^{-2}}(E)`$ throughout. A lower bound only for the larger $`\mathcal W_{L^{-2}}(E)`$ would not give the first inequality here. A version limited to $`\log p\le C_1 L^2`$ would also require an estimate for the mass beyond that cutoff in the application below.

**Conditional consequence for general multisets.** Continue to assume (7.6) for all the sets in (1.2). Let a finite multiset of unit fractions have total mass greater than $`K>1`$, with $`K`$ sufficiently large. If a subsum equals one, the deficit is zero. Otherwise write the largest subsum at most one as $`1-e^{-x}`$. Remove a maximizing selection and compress the rest as in [15, Section 2, (2)]. Combining $`p`$ copies of $`1/n`$ into one copy of $`1/(n/p)`$ for a prime $`p\mid n`$ preserves their mass, and every resulting subsum lifts to a subsum of the original multiset. The compressed family has mass $`M>K-1`$ and avoids $`(1-e^{-x},1]`$. Each remaining denominator $`n`$ satisfies $`2\le n<e^x`$, and its multiplicity $`m_n`$ is less than its least prime factor. Thus $`m_n/n<1`$ and $`K-1<M<e^x`$, so $`x`$ is large. The cutoff denoted by $`N`$ in [15, Sections 2–5] is $`e^x`$. Here $`N`$ continues to denote the number of primes in (1.2).

Put $`h=x/L`$ and $`w_p=m_p/p`$. The composite contribution is $`O(x)`$ by [15, Section 4]. The primes with $`w_p\le1/h`$ cost $`O(x)`$ by the estimate following [15, (5), Section 3] with this $`h`$. For the remaining primes we need a count. The proof for the first pair $`(h,P_*)=(x/L,h^2)`$ in [15, (8), Section 5] rules out $`\lceil A h^2\rceil`$ distinct primes $`p\ge h^2`$ of mass $`w_p>1/h`$ for a sufficiently large absolute $`A`$. See the choice of primes just after (8) and the contradiction at the end of Section 5.2 there. There are at most $`h^2`$ smaller primes, so

```math
\#\{p:w_p > 1/h\}\ll h^2 .
```

The distinction matters here. A mass bound of $`O(h^2)`$ together with $`w_p>1/h`$ alone would give only $`O(h^3)`$ primes.

Among primes with $`w_p>1/h`$, those with $`w_p<\alpha`$ now contribute $`O(\alpha h^2)`$. Next remove primes below $`NL^2`$. Since $`\log(NL^2)\asymp L`$, Chebyshev's bound gives $`\pi(NL^2)\ll NL`$ such primes, each contributing less than one. Every remaining prime satisfies $`p\ge NL^2`$ and $`w_p\ge\alpha`$. If at least $`N`$ such primes remained, choose any $`N`$ of them as $`E`$, keeping $`b_p=m_p`$ on these primes. Avoidance passes to this subfamily by setting every other coefficient to zero. This gives exactly the impossible case above. Thus the last group contributes less than $`N`$, since each $`w_p<1`$. Extracting $`E`$ requires no further upper cutoff beyond the bound $`p<e^x`$ supplied by compression.

Adding the contributions gives

```math
\begin{aligned} K-1 < M &\ll x+\alpha h^2+NL+N\\ &\ll x+x^{2-2\delta}/L^2+x^{2-\delta} \ll x^{2-\delta}. \end{aligned}
```

Consequently, under (7.6), decreasing a positive absolute constant $`c`$ if necessary would give a deficit strictly less than $`\exp(-cK^{1/(2-\delta)})`$ for large $`K`$. We have not established (7.6). The general exponent in [15] is unchanged by our results, and the original Erdős–Graham problem remains open.

## Contributions and verification

ZougeKanade is the sole named author. Zouge Mathematics is the project name and implies no institutional affiliation. ZougeKanade initiated the project, chose the problem, organized the research and review process, and decided the scope and resource limits.

AI agents in OpenAI Codex developed the mathematical arguments, examined possible counterexamples, checked parts of the proofs, compared public sources, and drafted and revised this text. The earlier internal checks varied in scope and in the reviewers' prior knowledge of the arguments.

A single external AI review of the preceding draft took place in two stages. The first used an unsigned manuscript and the mathematical background from [15]. The second added the signed source, earlier checks and literature comparisons. The review report identifies DeepSeek Harness as the environment and lists `google/gemini-4-hydrogen-default` as the model configuration. The serving model has not been independently verified. The review raised a question about the individual coordinate bound in Section 7. This revision specifies the set counted on both sides and details the conditional mass estimate.

The revised text has been checked internally. It has not undergone external human peer review. There is no new formalization of the results in this paper. The formal evidence accompanying [15] concerns the statements specified there.

## References

- [1] S. Bettin, L. Grenié, G. Molteni and C. Sanna, *A lower bound for the number of Egyptian fractions*, [arXiv:2509.10030v1](https://arxiv.org/abs/2509.10030v1).

- [2] S. Bettin, G. Molteni and C. Sanna, [*Small values of signed harmonic sums*](https://www.numdam.org/item/10.1016/j.crma.2018.11.007.pdf), C. R. Acad. Sci. Paris, Ser. I **356** (2018), 1062–1074.

- [3] P. Chen, *Rényi entropies of reciprocal subset sums*, [Hexagon 2611.01227v1](https://hexagonmath.org/pdf/2611.01227v1), preprint.

- [4] P. Erdős and R. L. Graham, [*Old and New Problems and Results in Combinatorial Number Theory*](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), Monographies de L'Enseignement Mathématique **28** (1980), p. 40.

- [5] [*Erdős Problems*, problem 312](https://www.erdosproblems.com/312).

- [6] A. Gambini, R. Tonon and A. Zaccagnini, *Signed harmonic sums of integers with $`k`$ distinct prime factors*, [arXiv:1911.11969v2](https://arxiv.org/abs/1911.11969v2).

- [7] W. Hoeffding, [*Probability inequalities for sums of bounded random variables*](https://doi.org/10.1080/01621459.1963.10500830), J. Amer. Statist. Assoc. **58** (1963), 13–30.

- [8] O. Klurman, M. Munsch and Y.-C. Sun, *Small values of signed harmonic sums and logarithmic means of multiplicative functions*, [arXiv:2605.04694v1](https://arxiv.org/abs/2605.04694v1).

- [9] S. Korsky, *Approximating 1 by sums of unit fractions*, [arXiv:2607.04157v2](https://arxiv.org/abs/2607.04157v2).

- [10] B. Letwin, V. Reis and T. Rothvoss, *Strongly log-concave measures and lattices*, [arXiv:2610.29238v2](https://arxiv.org/abs/2610.29238v2).

- [11] H. Li and Z. Zhang, *Improved bounds for unit fractions*, [arXiv:2612.04037v1](https://arxiv.org/abs/2612.04037v1).

- [12] Y. P. Liu and M. Sawhney, *On further questions regarding unit fractions*, [arXiv:2404.07113v1](https://arxiv.org/abs/2404.07113v1).

- [13] Neutron-ICEY, *Linear bound for the compressed composite mass and reduction to primes*, [goldbach-proofs, GitHub Discussion 9104](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9104), 9 December 2026.

- [14] V. Reis and T. Rothvoss, *The subspace flatness conjecture and faster integer programming*, [arXiv:2303.14605v5](https://arxiv.org/abs/2303.14605v5).

- [15] ZougeKanade, [*Approximating One by Reciprocal Subsums and a Reduction to Primes*](https://github.com/ZougeKanade/math/blob/v1.0.0/preprints/001-reciprocal-subsums/Manuscript.md), Zouge Mathematics, Preprint 001, revision 6, release v1.0.0 (2026).
