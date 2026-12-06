# Approximating One by Reciprocal Subsums and a Reduction to Primes

**Author**  ZougeKanade

**Project**  Zouge Mathematics (project name only, no institutional affiliation implied)

**AI research contributors**  OpenAI Codex

**External AI reading of earlier material**  DeepSeek

Working manuscript · Revision 6 · 5 December 2026

[PDF](Manuscript.pdf) · [LaTeX source](Manuscript.tex) · [Build instructions](README.md#building-the-paper)

## Abstract

Let a finite list of unit fractions, with repetitions allowed, have sum greater than $`K>1`$. We prove two results about the smallest deficit of a subsum approaching one from below, with equality allowed.

**A. An unconditional bound.** The deficit is less than $`\exp(-c\sqrt K\log K)`$ for an absolute $`c>0`$. The exponent gains a factor of order $`\sqrt{\log K}`$ over Theorem 1 of Korsky's preprint [K2].

**B. An equivalence, including failure.** The conjectured bound $`\exp(-cK)`$ holds for some absolute $`c>0`$ if and only if the following uniform estimate holds for all sufficiently large $`x`$. Restrict the denominators to primes $`x\log x<p<e^{\sqrt x}`$, with multiplicities satisfying $`(\log x)/x<m_p/p<1`$. If every subsum avoids $`(1-e^{-x},1]`$, the family’s total reciprocal mass must be $`O(x)`$. The conjecture fails exactly when there is a sequence of such avoiding families along which both $`x`$ and the ratio of mass to $`x`$ tend to infinity.

Erdős problem 312 remains open. The accompanying Lean project proves A, B and the failure characterization. Some intermediate arguments differ between the two proofs. The work has not undergone human peer review.

## 1. Problem and results

The multiplicities matter even for the question of exact equality. Taking $`p-1`$ copies of $`1/p`$ for each prime up to a cutoff gives arbitrarily large total mass while ruling out a subsum equal to one [VK]. The question is how much mass can accumulate if even a short interval immediately below one is missed. We use one estimate for this mass to prove A and a sharper estimate for the mass outside a particular prime range to prove B.

For a finite multiset $`A`$ of positive integers put

```math
\begin{gathered}
R(A)=\sum_{a\in A}a^{-1},\\
\epsilon(A)=1-\max_{S\subseteq A,\ R(S)\le1}R(S).
\end{gathered}
```

Subsets select indices. All logarithms are natural. Implied constants are absolute unless indicated. Erdős and Graham [EG, p. 40] ask for a bound $`\epsilon(A)<e^{-cK}`$ when $`R(A)>K`$, allowing a length threshold depending on $`K`$. They record a bound of order $`K^{-2}`$. Korsky [K1, Theorem 1.1, K2, Theorem 1] obtains an exponent of order $`\sqrt{K\log K}`$ for large $`K`$.

**Theorem A.** There exists $`c>0`$ such that for every real $`K>1`$ and every $`A`$ with $`R(A)>K`$,

```math
0\le\epsilon(A)<\exp(-c\sqrt K\log K).
```

Call a family *avoiding at $`x`$* if none of its subsums belongs to $`(1-e^{-x},1]`$.

**Theorem B.** The assertion of Theorem A with exponent $`cK`$ in place of $`c\sqrt K\log K`$ is equivalent to the following assertion. There exist $`C,x_0>0`$ such that for every real $`x\ge x_0`$, every avoiding family supported on primes with integer multiplicities satisfying

```math
x\log x<p<e^{\sqrt x},\qquad
\frac{\log x}{x}<\frac{m_p}{p}<1\qquad\text{(1)}
```

on its support has $`\sum_p m_p/p\le Cx`$. Equivalently, failure of the exponential estimate is equivalent to existence of such avoiding families along $`x\to\infty`$ with mass divided by $`x`$ tending to infinity.

The length convention costs at most a change of constant. For fixed $`K`$, pad a short list with sufficiently large denominators so the added mass is less than $`e^{-cK/2}-e^{-cK}`$. Removing the padding from a successful subsum gives the bound with $`c/2`$. In the natural-number formulation [FC], zero contributes zero and can be inserted or removed freely. If $`0<K\le1`$ is also desired in the original question, shrink the linear exponent constant further so that $`0<c<\log 2`$. When the mass is at most one, take everything to obtain $`\epsilon<1-K<e^{-cK}`$. Otherwise the half-unit observation below gives $`\epsilon\le1/2<e^{-cK}`$.

### Relation to earlier work and proof strategy

Korsky's two versions [K1, K2] give the same exponent. The comparison in A concerns the dependence on $`K`$ as $`K\to\infty`$, allowing different absolute constants. Indeed $`\sqrt K\log K/\sqrt{K\log K}=\sqrt{\log K}`$. The proof of A uses no hypothesis about the restricted linear estimate in B.

We adopt the optimal complement and compression argument of [K2, §2], grouping by reciprocal contribution, random activation and Fourier smoothing [K1, Proposition 3.1 and Appendix A, K2, Lemma 2 and §5]. Korsky describes the motivation for the random sum in [KF]. The interval around a frequency used to count divisors also occurs in both versions. The notation for the deficit and the example in Section 6 follow [VK].

Two estimates do the additional work here.

- **Prime mass at two cutoffs.** Section 5 samples prime coordinates, bounds the dimension of the resulting residue vectors and separates nearby integer labels before packing. This bounds the measure of frequencies simultaneously close to many multiples. Assigning disjoint copies to several scales lets the Fourier decay pay for that measure. The first choice in (8) gives the prime contribution needed for A. The second bounds the mass at and above the upper cutoff in B by $`O(x)`$.
- **Composite mass after compression.** In (5) we retain the mass covered by one common interval. Section 4 merges groups with the same ratio before paying the additive loss. For suitable factorizations a large remaining factor then selects at most one multiple in that interval. The resulting $`O(x)`$ bound for all compressed composites is needed for B and suffices for A.

Thus the reductions for B discard only $`O(x)`$ mass beyond the initial loss of at most one. Thus from avoiding families with $`x\to\infty`$ and $`M/x\to\infty`$ we obtain families satisfying (1) that still avoid $`(1-e^{-x},1]`$ and still have both $`x\to\infty`$ and $`M/x\to\infty`$. The proofs below give the details of both estimates. The comparison is with the specified versions of [K1, K2]. Priority for the estimates, their ingredients and the equivalence remains unconfirmed.

## 2. Compression

Whenever $`R(A)>1`$ a subsum in $`[1/2,1]`$ exists. Take a single sufficiently large term or stop at the first partial sum reaching $`1/2`$. Suppose $`\epsilon(A)>0`$ and set

```math
x=\log(1/\epsilon(A)),\qquad N=e^x,\qquad L=\log x.
```

Remove a maximizing subset. Each remaining denominator is strictly below $`N`$, since otherwise one more term would fit. For a prime $`p\mid n`$ replace $`p`$ copies of $`1/n`$ by one copy of $`1/(n/p)`$ whenever possible. Each step reduces the number of terms and preserves mass. The disjoint original index blocks represented by the new entries lift every subsum. Thus the terminal family avoids at $`x`$, has mass greater than $`K-1`$, and satisfies

```math
2\le n<N,\qquad 0\le m_n<P^-(n),\qquad\text{(2)}
```

where $`P^-`$ is the least prime factor. A denominator one would itself violate avoidance. Each distinct denominator contributes less than one, so $`K-1<N`$. Hence all large-$`x`$ estimates below apply for sufficiently large $`K`$. In Sections 3–5 we work at an arbitrary sufficiently large real $`x`$, again writing $`N=e^x`$ and $`L=\log x`$, under avoidance and (2). Both properties survive deletion.

## 3. Fourier estimates

Write $`\delta_n(a)=\operatorname{dist}(a,n\mathbb Z)`$. A random block at scale $`\ell`$ uses $`r=\lfloor n/\ell\rfloor`$ available copies with $`n\ge2\ell`$. With probability $`\theta\le1/2`$ choose uniformly from $`0,\ldots,r`$ copies, otherwise choose none. Write $`Y`$ for the resulting sum. Then

```math
\begin{gathered}
(2\ell)^{-1}\le r/n\le\ell^{-1},\quad
\mathbb EY=\theta r/(2n),\\
\theta(r/n)^2/8\le\operatorname{Var}Y\le\theta(r/n)^2.
\end{gathered}
```

The lower bound follows from the variance of the conditional mean. For $`a=|t|/(2\pi)`$,

```math
|\mathbb E e^{itY}|\le
\exp(-c_1\theta\min(1,\delta_n(a)^2/\ell^2)).\qquad\text{(3)}
```

Indeed put $`b=2\pi\delta_n(a)/n\in[0,\pi]`$ and $`F=(r+1)^{-1}\sum_{j=0}^r e^{ijb}`$. For $`rb\le2\pi`$, summing $`1-\cos(jb)\gg j^2b^2`$ up to $`\lfloor r/2\rfloor`$ gives $`1-\Re F\gg r^2b^2`$ (use $`j=1`$ directly for $`r=1`$). Otherwise the geometric sum gives $`|F|\le\pi/((r+1)b)<1/2`$. Now $`|1-\theta+\theta F|^2\le1-2\theta(1-\theta)(1-\Re F)`$.

**Fourier criterion.** Let $`X`$ sum independent blocks using disjoint copies with mean total one. Suppose $`D\to\infty`$, $`D\le N`$, every centered summand has absolute value at most $`1/D`$, and $`\sigma^2=\operatorname{Var}X\asymp1/D`$ with fixed comparison constants. Put $`\psi(t)=\mathbb E e^{it(X-1)}`$. For sufficiently small fixed $`\eta>0`$, avoidance is impossible if

```math
\int_{\eta D\le |t|\le N^3}|\psi(t)|\,dt=o(1).\qquad\text{(4)}
```

For a centered summand of variance $`v`$, the third absolute moment is at most $`v/D`$. On $`|t|\le\eta D`$ its characteristic function is $`1-t^2v/2+O(|t|^3v/D)`$. Since $`v\le D^{-2}`$ the same error suffices in the logarithm. Summing and shrinking $`\eta`$ bounds the log error by $`\sigma^2t^2/4`$. Exponentiation gives

```math
|\psi(t)-e^{-\sigma^2t^2/2}|
\ll |t|^3D^{-2}e^{-c t^2/D},
```

with integral $`O(1)`$. For $`g(u)=(1-|2u+1|)_+`$ write $`\widehat g(v)=\int g(u)e^{-ivu}\,du`$. Piecewise linearity gives $`|\widehat g(v)|\ll(1+v^2)^{-1}`$. Inversion yields

```math
2\pi N\,\mathbb E g(N(X-1))=
\int_{\mathbb R}\widehat g(t/N)\psi(t)\,dt.
```

Beyond $`N^3`$ the absolute tail is $`O(N^{-1})`$. By (4) and the low-frequency estimate the integral differs by $`O(1)`$ from the full Gaussian integral with $`\psi`$ replaced by $`e^{-\sigma^2t^2/2}`$, whose tail beyond $`\eta D`$ is exponentially small in $`D`$. The latter full integral is of order $`\sqrt D`$ and positive by inversion, since the centered Gaussian density is comparable to $`\sqrt D`$ throughout $`[-1/N,0]`$. Thus some subsum lies strictly between $`1-1/N`$ and one.

The interval around a frequency already appears in [K1, Appendix A, p. 13] and [K2, §5.2, p. 8]. Keeping the covered mass together will let us count several divisors of the same integer in Section 4.

**Common interval lemma.** Let $`E`$ be a group of distinct denominators with $`\alpha/4<m_n/n\le\alpha\le1`$. Write $`W(E)=\sum_{n\in E}m_n/n`$ and $`W_I(E)`$ for the same sum restricted to denominators having a multiple in $`I`$. For an absolute $`D_0`$,

```math
\begin{gathered}
W(E)\ll 1+\alpha x+\sup_I W_I(E),\\
I\subset[1,N^3],\quad |I|\le D_0\sqrt{x\max(x,1/\alpha)}.
\end{gathered}\qquad\text{(5)}
```

Take $`\ell=B\max(x,1/\alpha)`$ with a sufficiently large absolute $`B`$. Discarding $`n<2\ell`$ costs at most $`2\alpha\ell`$. If fewer than $`8\ell`$ denominators remain, the conclusion follows. Otherwise let $`T`$ be their count and use one block per denominator with

```math
\theta=2\Big/\sum_n(r_n/n),\qquad 2\ell\le T\theta\le4\ell.
```

For $`B\ge4`$ we have $`r_n/n\le1/\ell\le\alpha/4<m_n/n`$, so these blocks fit and $`\theta\le1/2`$. The total mean is one. Since $`8\ell\le T<N`$, we have $`\ell<N`$. The block bounds give $`1/(16\ell)\le\operatorname{Var}X\le4/\ell`$ and each centered summand is bounded by $`1/\ell`$. For the criterion with $`D=\ell`$, fix these variance comparison constants and then $`\eta`$ before choosing the interval and scale constants. Choose $`H=C\sqrt{x\ell}`$, first fixing $`C`$ large and then $`B`$ so $`H/\ell<\min(1,\eta/(4\pi))`$. For the frequencies in (4), $`[a-H,a+H]\subset[1,N^3]`$. If every such interval misses multiples of at least half the denominators, (3) gives $`|\psi(t)|\le\exp(-c_1 C^2 x)`$, implying (4) for large $`C`$. Thus some interval covers at least half, and its mass controls the remaining mass within a factor eight. This proves (5) with $`D_0=2C\sqrt B`$.

For primes in any range where each integer in $`[1,N^3]`$ has at most $`O(h)`$ distinct prime factors from that range, with $`\sqrt x\le h\le x`$, the total contribution from $`m_p/p\le1/h`$ is $`O(x)`$. Indeed take dyadic upper endpoints $`\alpha=2^{-j}/h`$ for $`j\ge0`$ and lower endpoints $`\alpha/2`$ excluded. There are $`O(x)`$ nonempty groups since $`m_p/p>1/N`$ on the support. By counting integers of the interval, (5) bounds each group by

```math
O(1+\alpha x+h(\sqrt{\alpha x}+\alpha x)).
```

Summing gives $`O(x+h\sqrt{x/h})=O(x)`$. For all primes together one may take $`h=x/L`$, since the product of $`r`$ distinct primes is at least $`r!`$.

## 4. Linear mass bound for composites

We prove that the composite contribution in (2) is $`O(x)`$. In particular the multiplicity restriction here applies **after compression**.

We use the elementary bound $`\ll Z/(1+\log u)`$ for the number of integers up to $`Z\ge u\ge2`$ with no prime factor below $`u`$, including one. Here is a proof. Let $`b=\lfloor u^{1/10}\rfloor`$ and sum over squarefree $`d\le b`$. Write $`c_d(n)=\sum_{a\bmod d,\ (a,d)=1}e^{2\pi ian/d}`$. On the integers in question $`c_d(n)=\mu(d)`$ by inclusion-exclusion. Thus

```math
F(n)=\sum_d\mu(d)c_d(n)/\varphi(d)
=G:=\sum_d1/\varphi(d)
```

there. Grouping the harmonic sum to $`b`$ by the product of the distinct prime factors gives $`\sum_{j\le b}1/j\le G`$, since the full reciprocal sum of integers with radical $`d`$ is $`1/\varphi(d)`$. In $`\sum_{n\le Z}|F(n)|^2`$ the mean of each pair over a common period vanishes off the diagonal by orthogonality of reduced fractions. On the diagonal it is $`1/\varphi(d)`$. Each normalized summand has modulus at most one and each period is at most $`b^2`$, giving total $`\le ZG+O(b^4)`$. Division by $`G^2`$ proves the bound.

Group the composite support using powers of two $`P,u`$ with $`P\le n<2P`$ and $`u\le m_n<2u`$. Write

```math
Y=\log(2P),\quad v=\log u,\quad \alpha=2u/P.
```

Every prime factor exceeds $`u`$, so $`u^2<2P`$ and $`\alpha/4<m_n/n\le\alpha`$. A whole group costs $`O(u)`$ trivially or $`O(u/(1+v))`$ by the preceding bound. We will estimate some groups directly. For **all remaining groups**, $`\alpha x\le1`$. Merge these by the same $`\alpha`$ before applying (5). There are only $`O(x)`$ possible ratios since $`P<N`$ and both parameters are dyadic. This pays the additive constant only $`O(x)`$ times. It remains to bound the sum over remaining groups of the largest covered mass on any interval in $`[1,N^3]`$ of length at most

```math
D_0\sqrt{x/\alpha}.\qquad\text{(6)}
```

Indeed the supremum of a sum is at most the sum of the suprema. In estimates below each group may use its own interval, but within the group the interval is fixed.

### 4.1. The range $`Y\le10^6 L`$

For each $`P`$ sum directly over $`u<\sqrt x`$ at cost $`O(\sqrt x)`$ and then over $`\sqrt x\le u\le C_1 x`$ at cost $`O(x/L)`$ by the rough integer bound. There are $`O(L)`$ choices of $`P`$. Choose $`C_1>\max(4,D_0^2)`$. For $`u>C_1x`$, the inequality $`u^2<2P`$ implies $`\alpha x<1`$, and (6) is strictly below $`\sqrt P`$.

Write $`n=pd`$ with $`p`$ the least prime factor. Then $`d\ge\sqrt P`$ and $`d<2P/u`$. The rough integer bound counts $`O(P/(uv))`$ possible $`d`$. Each has at most one multiple $`q`$ in the interval. For coverage $`p`$ must divide this same positive integer $`q`$, giving at most $`3x/v`$ choices even when $`p\mid d`$. Multiplying by $`\alpha`$ gives covered mass $`O(x/L^2)`$ per group. There are $`O(L^2)`$ groups in this range.

### 4.2. The range $`Y>10^6 L`$

Now $`\alpha\ll e^{-Y/2}`$, so $`\alpha x<1`$. Put

```math
\begin{gathered}
\beta=e^8x/Y,\quad \lambda=\log\beta,\\
s=10^{-3}Y/\lambda,\quad J=\lceil12x/\lambda\rceil.
\end{gathered}
```

Here $`7\le\lambda\le L+8`$ since $`Y\le x+\log2`$. For fixed $`Y`$ sum $`u\le\beta/\lambda^2`$ directly at cost $`O(\beta/\lambda^2)`$. On each band $`j\le\lambda<j+1`$ the $`Y`$ values have ratio at most $`e`$ and spacing $`\log2`$, so $`\sum_Y x/Y=O(x)`$ on the band. Summing $`j^{-2}`$ gives total $`O(x)`$.

For the other groups $`v>\lambda-2\log\lambda\ge0.4\lambda`$. Any positive integer $`q\le N^3`$ has fewer than $`J`$ prime factors exceeding $`u`$, **counting multiplicity**, since their number is at most $`3x/v`$. Label their occurrences separately. Let $`\Omega(n)`$ count prime factors with multiplicity.

**Few factors.** We have $`s<J`$ and $`\log(eJ/s)\le\lambda+14`$ by substitution. Hence the number of possible divisors $`n`$ of $`q`$ in the group with $`\Omega(n)\le s`$ is at most

```math
\sum_{i\le s}\binom Ji\le(eJ/s)^s\le e^{Y/16}.
```

The middle bound follows by weighting the binomial expansion by $`(s/J)^i`$. Counting integers in (6) and multiplying by $`\alpha`$ gives covered mass $`O(\sqrt x\,e^{-3Y/16})`$. Summing over $`O(Y)`$ groups at each $`Y`$ and then over $`Y>10^6L`$ gives $`o(1)`$.

**Many factors.** Suppose $`\Omega(n)>s`$. Put $`k=\lfloor s/3\rfloor\ge s/4\ge2`$ for large $`x`$. Take $`r`$ to be the product of the smallest $`k`$ prime factors with repetitions. By averaging logarithms $`r\le n^{1/3}`$. Write $`d=n/r`$. Then

```math
P^{2/3}\le d<2P/u^k.
```

The lower bound exceeds (6) uniformly, since (6) is $`O(\sqrt{xP})`$ and $`Y>10^6 L`$. Thus for each $`d`$ at most one multiple $`q`$ can certify coverage. The factor $`r`$ divides that same $`q`$, giving at most $`\binom Jk\le(eJ/k)^k\le(C_2\beta)^k`$ possibilities for an absolute $`C_2\ge1`$. This uses no coprimality between $`r`$ and $`d`$. Counting $`d`$ trivially, the covered mass is at most

```math
4u(C_2\beta/u)^k.
```

For $`u>2C_2\beta`$ the dyadic sum is $`O(\beta 2^{-k})`$ because $`k\ge2`$. Its total is $`O(x)`$ since $`k\gg Y/L`$ and, by integral comparison,

```math
\sum_{Y>10^6L}(x/Y)e^{-cY/L}=O_c(x)\qquad(c>0).\qquad\text{(7)}
```

For the remaining $`u\le2C_2\beta`$ we can count all entries with many factors directly. If $`Y\le L^2`$, then $`\lambda\ge L-2\log L+8`$, and the rough integer bound summed over these $`u`$ costs $`O(\beta/L)`$ per $`Y`$, hence $`O(x\log L/L)`$ in total. If $`Y>L^2`$, every multiplicity in these groups is at most $`4C_2\beta`$. With $`z=3/2`$, their combined mass at this $`Y`$ is at most

```math
4C_2\beta z^{-s}\sum_{n\le e^Y}\frac{z^{\Omega(n)}}n
\le4C_2\beta z^{-s}\prod_{p\le e^Y}(1-z/p)^{-1}.
```

The product is $`Y^{O(1)}`$ by the standard prime reciprocal sum bound (also by partial summation from Chebyshev's estimate). Since $`L\log Y/Y\le2\log L/L=o(1)`$ here, the product is absorbed into the decay $`z^{-s}\le e^{-cY/L}`$ with a smaller positive constant. Equation (7) finishes the sum. This proves the composite bound.

## 5. Counting primes with large multiplicity

We prove simultaneously for the following two choices that the mass on $`p\ge P_*`$ is $`O(h^2)`$,

```math
\begin{gathered}
(h,P_*)=(x/L,(x/L)^2)\\
\text{or}\quad
(h,P_*)=(\sqrt x,e^{\sqrt x}).
\end{gathered}\qquad\text{(8)}
```

In either case a nonzero integer of absolute value at most $`e^{4x}`$ has at most $`4h`$ prime divisors in the range, by taking logarithms. Section 3 handles $`m_p/p\le1/h`$ at cost $`O(x)`$. Suppose there are $`T=\lceil A h^2\rceil`$ other distinct primes and fix a set $`E`$ of exactly that size. Here $`A`$ is a large numerical parameter, unrelated to the original multiset. Put $`R=Ah/128`$. We first choose a sufficiently large constant $`B`$, then take $`A`$ sufficiently large depending on $`B`$, then let $`x`$ be large. All decay constants used to make these choices are independent of $`A,B`$.

### 5.1. Measure of frequencies close to many multiples

For $`R\le H\le2Bx`$, put $`z=H/R`$. We claim that the set

```math
\{0\le a\le N^3/(2\pi):
|\{p\in E:\delta_p(a)\le H\}|\ge T/2\}\qquad\text{(9)}
```

has Lebesgue measure at most $`\exp(400h(1+\log z))`$. Round $`a`$ to a nearest integer $`t\in[0,N^3]`$, costing at most one unit of length per integer. Call an integer eligible if at least half its centered residues $`r_p(t)\in(-p/2,p/2]`$ have absolute value at most $`H+1`$.

**Dimension.** Fix any $`k=\lceil200h\rceil`$ coordinates from $`E`$ with repetitions allowed. Retain eligible integers satisfying the bound on all sampled coordinates. The real span of their sampled residue vectors has dimension less than $`d=\lceil24h\rceil`$. Otherwise take $`d`$ independent vectors from $`t_1,\ldots,t_d`$. Form combinations with independent uniform integer coefficients $`b_j\in[-M,M]`$, where $`M=\lfloor\exp(x/(5h))\rfloor`$. By Hoeffding's inequality, on a sampled coordinate $`p`$ the probability that the absolute residue sum reaches $`p/2`$ is at most

```math
2\exp\left(-\frac{P_*^2}{8dM^2(H+1)^2}\right).
```

For the first pair in (8) the magnitude of the exponent is $`\gg x^{3/5}/(B^2L^3)`$, and for the second it is $`\gg e^{8\sqrt x/5}/(B^2x^{5/2})`$. Both dominate $`\log k`$. Thus over half the combinations stay strictly in the centered range on every coordinate. Their integer sums $`\sum b_jt_j`$ must be distinct. Equal integers give congruent residue sums, hence equal vectors inside these ranges, contradicting independence for distinct coefficients. Yet there are at least $`(2M+1)^d/2=\exp((4.8+o(1))x)`$ good combinations and at most $`2dMN^3+1`$ integer values. This proves the dimension bound.

**Separation.** Set $`s=R/(16z)`$. Since $`h^2\ge x`$, taking $`A`$ large relative to $`B`$ ensures $`s\ge1`$. Partition eligible integers by residue modulo $`\lfloor s\rfloor+1`$. For distinct members of a class the difference $`q`$ satisfies $`|q|>s`$. If $`|r_p(t)-r_p(t')|\le s`$, then $`p`$ divides an integer in $`[q-s,q+s]`$. This interval excludes zero, and all its integers have absolute value below $`e^{4x}`$. For a uniform $`p\in E`$ the probability is at most

```math
(2s+1)4h/T\le1/(128z).
```

Sample $`k`$ coordinates independently with replacement. Each eligible integer survives with probability at least $`2^{-k}`$. Each same-class pair survives at sup distance at most $`s`$ with probability at most $`(128z)^{-k}`$. For any sample, a family of surviving vectors mutually more than $`s`$ apart has size at most

```math
(1+2(H+1)/s)^d\le(66z^2)^{25h}=:P_0.
```

Indeed disjoint radius-$`s/2`$ balls in the induced sup norm on the span fit inside a ball of radius $`H+1+s/2`$. Compare volumes in that span, with the zero-dimensional case immediate.

If a class contains $`m=\lceil2^{k+2}P_0\rceil`$ eligible integers, sample on a fixed subset of that size. Delete one endpoint of each surviving close pair as needed. The expected number left is at least

```math
m2^{-k}-m^2(128z)^{-k}>P_0,
```

since $`m/(64z)^k\le8P_0/(32z)^k=o(1)`$ uniformly for $`z\ge1`$. This contradicts packing, including when two labels gave identical vectors. Multiplying by at most $`1+s`$ classes bounds the log count by

```math
(200\log2+25\log66+50\log z)h+O_A(\log x)
\le400h(1+\log z).
```

This proves (9)'s measure bound.

### 5.2. Combining scales

Set $`\ell_j=2^jR`$ up to the first $`J`$ with $`\ell_J\ge Bx`$. For large $`x`$, $`J\ge1`$ and $`\ell_J<2Bx`$. Assign weight $`w_J=1/2`$ and split the other half proportionally to $`(j+1)2^{-j}`$ for $`0\le j<J`$. Thus $`w_j\ge(j+1)2^{-j}/8`$ there. Reserve $`r_{pj}=\lfloor p/\ell_j\rfloor`$ copies per prime and layer. Since $`P_*/x\to\infty`$ and $`A\ge256`$,

```math
\begin{gathered}
(2\ell_j)^{-1}\le r_{pj}/p\le1/\ell_j,\\
\sum_j r_{pj}\le2p/R\le p/h<m_p.
\end{gathered}
```

Use independent blocks from Section 3 with activation probabilities

```math
\begin{gathered}
\theta_j=2w_j\Big/\sum_{p\in E}(r_{pj}/p),\\
2w_j\ell_j\le T\theta_j\le4w_j\ell_j.
\end{gathered}
```

Since $`T\ge Ax`$, taking $`A\ge16B`$ ensures $`\theta_j\le1/2`$ even for the second pair in (8). The sum $`X`$ has mean $`\sum_j w_j=1`$. Its variance is comparable to $`\sum_j w_j/\ell_j\asymp1/R`$ by $`w_0\ge1/8`$. Each centered block is bounded by $`1/R`$. We verify (4) with $`D=R`$.

For $`\eta R\le|t|\le N^3`$, put $`a=|t|/(2\pi)`$. Say layer $`j`$ meets the condition if at least half the primes have $`\delta_p(a)\le\ell_j`$.

- If no layer meets it, (3) on layer $`J`$ gives $`|\psi(t)|\le e^{-c Bx}`$. Choose $`B`$ so $`cB>5`$, making the integral over these frequencies negligible.
- If the first such layer is $`j\ge1`$, use layer $`j-1`$ in (3). At least half the primes give full decay there, so $`|\psi(t)|\le\exp(-c_1 T\theta_{j-1}/2)\le\exp(-c'jR)`$ by the weight lower bound.
- If layer zero meets it, fix $`0<\kappa<\min(1,\eta/(2\pi))`$. The interval $`[a-\kappa R,a+\kappa R]`$ excludes zero and lies below $`e^{4x}`$. At most $`(2\kappa R+1)4h<T/2`$ primes have a multiple there. Equation (3) on layer zero gives $`|\psi(t)|\le e^{-c''R}`$.

For each first meeting layer $`j`$, the measure in $`t`$ is at most $`4\pi\exp(400h(1+j))`$ by (9). Thus the last two cases together contribute at most

```math
4\pi\sum_{j=0}^J\exp((400h-c_*R)(1+j))=o(1)
```

for $`0<c_*\le\min(c'/2,c'')`$ and $`A`$ large enough that $`c_*A/128>401`$. The Fourier criterion contradicts avoidance. There are consequently fewer than $`T`$ heavy primes, each of mass less than one by (2). This proves (8).

## 6. Conclusions

For the first pair in (8), the primes below $`P_*`$ have total mass at most $`P_*`$. Adding Section 4 and applying compression gives $`K-1\ll(x/\log x)^2`$. Thus $`x\gg\sqrt K\log x`$ for large $`K`$, first giving $`\log x\gg\log K`$ and then $`x\gg\sqrt K\log K`$. Reduce the constant for the strict endpoint and use the half-unit observation for bounded $`K`$. This proves Theorem A, including the immediate case $`\epsilon=0`$.

For the second pair in (8), all primes at least $`e^{\sqrt x}`$ cost $`O(x)`$. Primes up to and including $`xL`$ cost $`O(x)`$ by Chebyshev's bound. Section 3 with $`h=x/L`$ removes all remaining primes with $`m_p/p\le L/x`$ at cost $`O(x)`$. Together with Section 4 this leaves an avoiding subfamily satisfying (1), losing only $`O(x)`$ mass from the compressed family. Hence the asserted restricted estimate gives $`K-1\ll x`$. Adjusting constants as above gives the exponential estimate.

Conversely, apply the exponential estimate to any restricted avoiding family of mass $`M>2`$, with $`K=M/2`$. Avoidance yields $`e^{-x}\le\epsilon<e^{-cM/2}`$, hence $`M<2x/c`$. Smaller masses cause no difficulty. Negating the uniform restricted estimate allows successively choosing $`x\ge j`$ with $`M>jx`$ for each integer $`j`$, and such a sequence rules out every uniform constant. For a formulation with length thresholds, arbitrarily many zero entries may be added in [FC], or one can use the positive padding equivalence in Section 1. This proves Theorem B.

The example posted by Vjeko_Kovac [VK] and recorded in [K1, (1.4)] takes $`p-1`$ copies for every prime up to a cutoff. Clearing denominators and reducing modulo each prime rules out equality to one. The reciprocal of their product bounds the deficit below, giving $`\exp(-(1+o(1))R(A)\log R(A))`$ by the prime number theorem. This lower bound is compatible with the proposed exponential upper bound. Establishing or refuting the linear estimate in (1) remains the issue.

## Formal evidence

The accompanying Lean sources prove the two statements and the failure equivalence. The [statement and evidence guide](Evidence.md) identifies the declarations, proof differences and reproduction procedure. The frozen project refers to the manuscript as revision 4. Revisions 5 and 6 preserve the theorem statements, the length argument and Sections 2–6 of that text.

The development team built the project locally. A separate internal verifier rebuilt the same sources on the same Windows machine using the same pinned upstream dependency caches. All 56 project modules also passed replay with Lean's own kernel relative to their imports. Verification on a different machine remains outstanding. The formal evidence concerns the listed statements. The historical comparison and priority assessment rest on the cited literature.

## Human and AI Contributions

ZougeKanade initiated the project, selected the problem, organized the research and review process, and made decisions about direction, scope and resource limits.

AI agents working in OpenAI Codex explored approaches, developed the mathematical arguments and proofs, checked references, drafted and revised the manuscript, and constructed the Lean formalization. Internal AI cross-checks included mathematical review, comparison of statements and a separate build on the same machine. Some reviewers had prior knowledge of the results.

The project records identify GPT-6.2 Astra as the configured model for an internal mathematical review assignment. The project role guide lists GPT-6.2 Sol for scholarly communication. These labels describe configurations. The exact model served on each run has not been independently verified. No claim of independence between underlying models follows from these labels.

One external AI review using DeepSeek took place in two stages. The first examined a neutral presentation, selected proof details and source code, with access to public references. The second revisited those judgments with the earlier manuscript and project records available. The reviewer reported neither running Lean nor obtaining the full text of [K2]. This review preceded the editorial changes in revisions 5 and 6. Human peer review remains outstanding.

## References

- [EG] P. Erdős and R. L. Graham, [Old and New Problems and Results in Combinatorial Number Theory](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), Monographies de L'Enseignement Mathématique 28 (1980), p. 40. See also [problem 312](https://www.erdosproblems.com/312).
- [VK] Vjeko_Kovac, [prime example and deficit notation](https://www.erdosproblems.com/forum/thread/312#post-118), 18 August 2025. Original comment consulted on 4 December 2026.
- [KF] SamKorsky, [announcement and proof sketch](https://www.erdosproblems.com/forum/thread/312#post-7183), 24 June 2026, and [preprint link](https://www.erdosproblems.com/forum/thread/312#post-7392), 7 July 2026. The sketch credits [Y. P. Liu and M. Sawhney, On further questions regarding unit fractions](https://arxiv.org/abs/2404.07113) as inspiration for the random sum and discloses AI assistance with the Fourier analysis.
- [K1] S. Korsky, [A Stretched-Exponential Bound for an Erdős–Graham Unit-Fraction Problem](https://arxiv.org/pdf/2607.04157v1), arXiv:2607.04157v1, 5 July 2026 UTC.
- [K2] S. Korsky, [Approximating 1 by Sums of Unit Fractions](https://arxiv.org/pdf/2607.04157v2), revision of [K1], 8 October 2026 UTC. In particular see §2, Lemma 2 and §5. Our interval estimate retains a common interval in the Fourier argument, and our prime estimate counts simultaneous near multiples before combining several independent scales.
- [FC] Google DeepMind, [formal-conjectures, Erdős problem 312](https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/312.lean#L33), statement at commit b95b16c.
