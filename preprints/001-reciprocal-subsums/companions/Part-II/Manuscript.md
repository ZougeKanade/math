# A Sharper Reduction of Erdős Problem 312 to Prime Denominators

ZougeKanade · Zouge Mathematics

12 December 2026 (revised draft) · [PDF](Manuscript.pdf) · [LaTeX](Manuscript.tex) · [中文摘要](摘要.md) · [Verification record](Evidence.md)

## Abstract

Suppose that no reciprocal subsum of a finite multiset of positive integers lies in $`(1-e^{-x},1]`$. Write $`m_p`$ for the multiplicity of a prime $`p`$. For all sufficiently large $`x`$ we prove

```math
\sum_{\log p\ge Y(x)}\frac{m_p}{p}\ll x, \qquad Y(x)=\exp\!\sqrt{2\log x\,(\log\log x+20)}.
```

Consequently the exponential approximation conjecture in Erdős problem 312 is equivalent to a linear mass bound for avoiding prime multisets with $`x\log x<p<\exp(Y(x))`$ and $`(\log x)/x<m_p/p<1`$. This lowers the previous cutoff on $`\log p`$ from $`\sqrt{x}`$ to $`x^{o(1)}`$. The proof produces many integers with small residues at every prime in a chosen set. We use polynomial evaluation ranks on these residue vectors to reduce the diameter of each coordinate while retaining enough primes to distinguish the integers. We also give bounds at smaller cutoffs for each fixed number of iterations. The original problem remains open.

## 1 The problem and the reduction

For a finite multiset $`A`$ of positive integers let $`m_n`$ be the multiplicity of $`n`$, and put

```math
w_n=\frac{m_n}{n},\qquad R(A)=\sum_n w_n,\qquad \epsilon(A)=1-\max_{\substack{S\subseteq A\\ R(S)\le1}}R(S).
```

A submultiset selects indices, so each of the $`m_n`$ copies can be used separately. We call $`A`$ *avoiding* at $`x`$ if $`\epsilon(A)\ge e^{-x}`$. Equivalently, no subsum lies in $`(1-e^{-x},1]`$. Avoidance passes to every submultiset.

We consider the following form of the question of Erdős and Graham [EG, p. 40].

(1.1)

```math
\exists\, c > 0\quad\forall\,A\quad\forall\, K\in\mathbb R,\quad R(A) > K > 1\ \Longrightarrow\ \epsilon(A) < e^{-cK}.
```

Allowing a length threshold depending on $`K`$ gives an equivalent assertion. For a short list, add enough large denominators to reach the threshold, with total added mass less than $`e^{-cK/2}-e^{-cK}`$. Removing the added terms from a successful subsum gives the desired strict inequality with $`c/2`$. In the natural-number formulation [FC], zero contributes zero, so zeros can also be inserted or removed freely.

All logarithms are natural. The letter $`p`$ denotes a prime. We use the following notation for large $`x`$.

(1.2)

```math
L=\log x,\quad \ell=\log L,\quad B=\sqrt{2L(\ell+20)},\quad Y=Y(x)=e^B,\quad M_A(y)=\sum_{\log p\ge y}w_p .
```

Implied constants are absolute unless a dependence is indicated.

**Theorem 1.1 (Linear bound for the prime tail).** There are absolute constants $`C,x_0>0`$ such that for every real $`x\ge x_0`$ and every finite multiset $`A`$ avoiding at $`x`$,

```math
M_A(Y)\le Cx .
```

Here the denominator cutoff is $`\exp(Y)=\exp(\exp B)`$. For each fixed $`a>0`$ we have $`L^a=o(Y)`$ and $`Y=o(x^a)`$. Indeed $`B/\ell\to\infty`$ and $`B/L\to0`$. We give no numerical starting value of $`x`$ and make no optimality claim for the constant in $`B`$.

**Corollary 1.2 (Reduction in both directions).** Assertion (1.1) is equivalent to the existence of $`C,x_0>0`$ such that for all real $`x\ge x_0`$ every avoiding multiset $`A`$ supported on primes satisfying

(1.3)

```math
xL < p < \exp(Y),\qquad L/x < w_p < 1
```

on its support has $`R(A)\le Cx`$.

Equivalently, (1.1) fails if and only if there are real $`x_j\to\infty`$ and finite prime multisets $`A_j`$ avoiding at $`x_j`$, each satisfying (1.3) at $`x_j`$, for which $`R(A_j)/x_j\to\infty`$.

*Proof.* If (1.1) holds, take $`K=x/c>1`$. An avoiding family must have mass at most $`x/c`$. For the converse we use [I, Theorem B]. It gives the equivalence with the same uniform mass assertion when the upper endpoint for $`p`$ in (1.3) is $`e^{\sqrt x}`$. From any family in that larger range delete the primes with $`\log p\ge Y`$, at cost $`O(x)`$ by Theorem 1.1. The remaining family is still avoiding and satisfies both strict inequalities on the weights. The assumed bound supplies another $`O(x)`$, as required.

If the uniform bound in the corollary fails, choose a witness with $`x_j\ge j`$ and $`R(A_j)>jx_j`$ for each sufficiently large positive integer $`j`$. Such a sequence violates every proposed bound, and the first implication excludes every $`c>0`$ in (1.1). More explicitly, deleting the tail from any failure sequence of [I, Theorem B] decreases the ratio $`R(A_j)/x_j`$ by at most an absolute constant. Conversely, for all sufficiently large $`j`$ the new range is contained in the old one. ∎

A separate choice of parameters gives the following estimate.

**Theorem 1.3 (A fixed number of iterations).** For every fixed integer $`k\ge1`$ there are $`C_k,x_k>0`$ such that for $`x\ge x_k`$, uniformly for $`C_kL^{k+1}\le y\le\sqrt x`$ and all $`A`$ avoiding at $`x`$,

```math
M_A(y)\ll_k x+(x/y)^{1+1/(k+1)}L^{1+k/2}.
```

For example, the second term is $`(x/y)^{3/2}L^{3/2}`$ for $`k=1`$ and $`(x/y)^{4/3}L^2`$ for $`k=2`$ in the respective ranges. The second term is at most $`x`$ when $`y\ge x^{1/(k+2)}L^{(k+1)/2}`$. At $`y=Y`$, however, its ratio to $`x`$ tends to infinity for each fixed $`k`$, since $`Y=x^{o(1)}`$. Theorem 1.1 requires a separate argument uniform in the number of iterations.

### 1.1 Relation to earlier work

Korsky [K, Theorem 1] obtains $`\epsilon(A)\le\exp(-c\sqrt{K\log K})`$ for $`R(A)>K`$ and sufficiently large $`K`$. His compression of equal denominators and Fourier analysis of a random subsum [K, Sections 2 and 5] underlie the approach of [I]. The latter paper bounds the compressed composite mass in Section 4, and in Sections 5.1–5.2 uses residue vectors, packing and several sampling scales to bound the prime contribution. Its Theorem A gives $`\epsilon(A)<\exp(-c\sqrt K\log K)`$ for $`R(A)>K>1`$. Here we sharpen the range in its Theorem B. The range (1.3) includes primes of size comparable with $`x^2`$, and our estimates leave the general exponent of Theorem A unchanged.

**A separate public claim.** Neutron-ICEY [N] reports the following estimates for an avoiding family with $`2\le n<e^x`$ and $`m_n<P^-(n)`$ on the support, where $`P^-(n)`$ denotes the least prime factor.

```math
\begin{aligned} \sum_{\substack{n\ {\rm composite}\\ n\le e^y}}w_n &\ll y+x\ell/L &&(1\le y\le x),\\ M_A(y)&\ll x+(x/y)^2L &&(CL\le y\le x),\\ \sum_{p:\,w_p\le L/x}w_p&\ll x . \end{aligned}
```

The stated remaining prime range in that discussion has $`\log p<\sqrt{xL}`$ and $`L/x<w_p<1`$. Its author describes the two attached Lean proofs as covering compression with subsum lifting and a finite residue injection. We record the claims for comparison and use none of them as inputs. The estimate for composites as a function of $`y`$ is a separate claim outside the scope of this paper.

The prime estimate reported in [N] starts at a smaller $`y`$ than Theorem 1.3. On their common range, put $`g=x/y`$. For each fixed $`k`$ we have $`g\ge\sqrt{x}`$, so

```math
\frac{x+g^{1+1/(k+1)}L^{1+k/2}}{g^2L} \le \frac1L+ \left(\frac{\sqrt L}{g^{1/(k+1)}}\right)^k=o(1).
```

At $`y=Y`$ the second term of the prime bound reported in [N], divided by $`x`$, is $`xL/Y^2\to\infty`$. Theorem 1.1 gives $`M_A(Y)/x\ll1`$ at this same cutoff.

**Two related settings.** For sets of distinct denominators in $`\{1,\ldots,N\}`$, sufficient reciprocal mass can force an exact representation of one, as in Liu and Sawhney [LS, Theorem 1.1] and Li and Zhang [LZ, Theorem 1.1]. Removing repetitions can lose an arbitrarily large factor in mass here. In fact a prime family with $`m_p<p`$ for every $`p`$ cannot represent one exactly. Multiplying an alleged equality by the product of the distinct selected primes and reducing modulo a selected prime would force its selected multiplicity to be divisible by that prime.

The residue problem below is also related to inverse sieve results. For example, Croot, Mao and Yip [CMY, Theorem 1.3] consider integers in $`\{0,\ldots,H\}`$ whose residues belong to prescribed short intervals. For fixed $`0<\eta<1`$ their theorem requires, among other hypotheses, at least $`4(2z)^{1-\eta}\log H/\log z`$ primes from one interval $`[z,2z]`$ with $`z\le H`$. In our application $`H=\lfloor e^{4x}\rfloor`$, there are at most $`x^2`$ selected primes, and each is at least $`e^{L^2}`$. A dyadic interval meeting the selected primes has $`2z\ge e^{L^2}`$, so for fixed $`\eta`$ the required count exceeds $`x^2`$ for large $`x`$ whenever $`z\le H`$. Our argument needs no concentration of the primes in a single interval.

### 1.2 Proof strategy

After setting aside primes of small weight, we choose $`T`$ primes at which there are many copies of each reciprocal. Two kinds of random perturbations play different roles. A small perturbation at every prime forces simultaneous small residues. A larger perturbation on a random subset forces exponentially many distinct integers with these residues. This gives a rectangular table of integers, whose columns correspond to primes.

There are opposing constraints on the rank of low-degree monomials evaluated on the columns. A linear combination with large integer coefficients has a single integer value on the row labels that determines its values at every column. This bounds the rank from above and forces much of it to survive on every sufficiently large set of columns. To prove rank growth, we group the columns by their parities. Low-degree polynomials distinguish the groups modulo a power of two. If the rank grows too slowly, we can delete a few columns and retain many rows with the same parities on every other column. Taking half-differences then shortens all remaining columns. Repeating this would force every column to be constant.

The induction applies to *all* tables above specified size thresholds. Thus we can choose new monomials after each deletion. Only the original coordinate functions of the current table enter the parity test, which controls the degree cost.

## 2 From avoiding families to integer tables

Throughout the proof let

(2.1)

```math
L^2\le y\le\sqrt x,\qquad g=x/y,\qquad U=x^4.
```

In particular $`\sqrt x\le g\le x/L^2`$. All estimates below hold for sufficiently large $`x`$, uniformly in this range.

**Definition 2.1.** An *admissible table* $`\mathcal T`$ has a nonempty set $`\mathcal P`$ of at most $`x^2`$ distinct prime columns $`p\ge e^y`$ and a nonempty set $`Q`$ of distinct integer row labels in $`[0,e^{4x}]`$. Its entries are integers satisfying

(2.2)

```math
v_p(q)\equiv q\pmod p,\qquad |v_p(q)|\le U \qquad(q\in Q,\ p\in\mathcal P ).
```

We write $`a(\mathcal T )=\log|Q|`$.

**Lemma 2.2 (Simultaneous small residues).** There are absolute constants $`c_*>0`$ and $`R_0>0`$ with the following property. Suppose $`A`$ is avoiding at $`x`$ and a set $`\mathcal P`$ of $`T\le x^2`$ distinct primes satisfies

```math
R=\frac{T}{128g}\ge R_0,\qquad R\le5g,\qquad p\ge e^y,\quad w_p\ge 2/R\quad(p\in\mathcal P ).
```

Then there is an admissible table on *all* $`T`$ columns of $`\mathcal P`$ with $`a(\mathcal T )\ge c_* R`$.

*Proof.* Let $`m=\lceil R\rceil`$, $`J=\lceil100x\rceil`$, and $`D=8JT`$. Choose a uniform $`m`$-element subset $`S`$ of $`\mathcal P`$. This is possible since $`m/T=O(1/g)=o(1)`$ for $`R\ge 1`$. At each $`p`$ take an integer $`b_p`$ nearest to

```math
p\left(\frac{1}{2T}+\frac{\mathbf 1 _{p\in S}}{2m}\right).
```

The choice gives $`\Delta_S=\sum_{p\in\mathcal P }b_p/p-1`$ with $`|\Delta_S|\le Te^{-y}`$.

**Perturbing the counts.** For an integer $`h\ge0`$, use the difference of two independent uniform integers in $`\{0,\ldots,h\}`$ as a random increment of bound $`h`$. Conditional on $`S`$, take all increments independently. Add to each $`b_p`$ the sum of $`J`$ increments of bound $`\lfloor p/D\rfloor`$, and for $`p\in S`$ add one more increment of bound $`\lfloor p/(8m)\rfloor`$. Write $`\eta_p`$ for the total increment at $`p`$. Since

```math
\frac{|\eta_p|}{p}\le \frac1{8T}+\frac{\mathbf 1 _{p\in S}}{8m},
```

we have, uniformly in the choices,

```math
0 < \frac{3}{8T}-e^{-y} \le\frac{b_p+\eta_p}{p} \le\frac{5}{8T}+\frac{5}{8m}+e^{-y} < \frac{2}{R}\le w_p .
```

Here $`T\le x^2`$, $`T\ge m\ge R`$, and $`y\ge L^2`$. Thus $`X=\sum_{p\in\mathcal P }(b_p+\eta_p)/p`$ is always a legal subsum.

Put $`e(u)=\exp(2\pi i u)`$, $`Z=\sum_{p\in\mathcal P }\eta_p/p`$ and

```math
F_S(t)=\mathbb E [e(tZ)\mid S],\qquad F(t)=\mathbb E _S F_S(t).
```

Each increment contributes a factor

```math
|V_{p,h}(t)|^2,\qquad V_{p,h}(t)=\frac{1}{h+1}\sum_{j=0}^h e(jt/p),
```

to the product defining $`F_S`$. In particular $`0\le F_S(t)\le1`$. Also $`|Z|\le1/4`$, so $`F_S(t)\ge\cos(\pi/20)>0`$ on $`[0,1/10]`$.

**A one-sided test.** Use $`f(w)=2(1-|2w+1|)_+`$, where $`u_+=\max(u,0)`$. This triangle has integral one, vanishes outside $`(-1,0)`$, and has Fourier transform

```math
\widehat f(u)=\int_{\mathbb R} f(w)e(-uw)\,dw =e(u/2)\left(\frac{\sin(\pi u/2)}{\pi u/2}\right)^2
```

with the continuous value at zero. Thus $`|\widehat f|\le1`$, $`\widehat f(u)=1+O(|u|)`$ near zero, and $`\widehat f(u)=O(|u|^{-2})`$ at infinity. Avoidance gives $`f(e^x(X-1))=0`$ in every outcome. By Fourier inversion, changing variables to $`t=e^x u`$, taking expectations and using symmetry,

(2.3)

```math
0=\int_0^\infty \mathbb E _S\bigl[F_S(t)\operatorname{Re} \{\widehat f(te^{-x})e(t\Delta_S)\}\bigr]\,dt .
```

All expectations are finite sums and the integral converges absolutely.

Let $`q=q(t)`$ be a nearest integer to $`t`$, with fixed tie breaking. For $`q\le 2U`$ the real part in (2.3) is at least $`1/2`$, since $`Ue^{-x}+UTe^{-y}=o(1)`$. This part of the integral is bounded below by an absolute positive constant, by the estimate on $`[0,1/10]`$. The part $`t>e^{3x}`$ has absolute value at most $`O(e^{2x}\int_{e^{3x}}^\infty t^{-2}\,dt)=O(e^{-x})`$. Consequently

(2.4)

```math
\int_{\substack{0\le t\le e^{3x}\\ q(t) > 2U}} F(t)\,dt \gg 1.
```

**The condition at every prime.** Write $`r_p(q)`$ for the centered residue of $`q`$ modulo $`p`$ and $`\delta_p=\operatorname{dist} (t,p\mathbb Z )`$. The geometric sum and the inequality $`\sin(\pi v)\ge2v`$ for $`0\le v\le1/2`$ give

(2.5)

```math
|V_{p,h}(t)|\le \frac{p}{2(h+1)\delta_p} \qquad(\delta_p > 0).
```

If $`|r_p(q)|>U`$ for even one $`p\in\mathcal P`$, then $`\delta_p>U-1/2`$. For each of its $`J`$ increments of bound $`\lfloor p/D\rfloor`$, the right side of (2.5) is at most $`D/(2U-1)<1/2`$, since $`D=O(x^3)`$. The total integral over such $`t`$ in (2.4) is at most $`e^{3x}4^{-J}=o(1)`$. We may therefore restrict that integral to

(2.6)

```math
|r_p(q)|\le U\quad\text{for every }p\in\mathcal P
```

and retain a positive absolute lower bound.

**A pointwise bound from the random subset.** For $`t`$ in (2.4), every integer in $`[q-R,q+R]`$ is positive and at most $`e^{4x}`$, since $`R\le5g`$ and $`q>2U`$. Each has at most $`4g`$ prime divisors in $`\mathcal P`$ by the product bound. If $`|r_p(q)|\le R`$, one of these integers is divisible by $`p`$. Hence the number of such primes is at most

```math
(2R+1)4g < T/8
```

for $`R\ge 2`$, using $`T=128gR`$.

For each of the other primes, $`\delta_p>R-1/2\ge m/2`$. We claim that the extra increment when $`p\in S`$, with $`h=\lfloor p/(8m)\rfloor`$, contributes a factor at most $`1-c_0`$ for an absolute $`c_0>0`$. If $`\delta_p\ge 8m`$, (2.5) gives $`|V_{p,h}(t)|\le4m/\delta_p\le1/2`$. Otherwise $`m/2\le\delta_p<8m`$. Uniformly, $`h\to\infty`$ and $`h\ge p/(10m)`$. For two independent uniforms $`j,j'`$ on $`\{0,\ldots,h\}`$, the event $`h/8\le j-j'\le h/4`$ has probability bounded below by an absolute constant. Indeed each integer difference in this interval has at least $`3h/4`$ representations. On that event

```math
\frac1{160}\le \frac{\delta_p(j-j')}{p}\le\frac14 .
```

Averaging $`\cos(2\pi\delta_p(j-j')/p)`$ proves the claim for $`|V_{p,h}(t)|^2`$.

Expose $`S`$ as an ordered sample without replacement. Conditional on any preceding draws, the next draw has probability at least $`7/10`$ of being a prime covered by the claim, since initially more than $`7T/8`$ are covered and $`m=o(T)`$. Iterating conditional expectations of the product of the extra factors gives

```math
F(t)\le(1-7c_0/10)^m\le e^{-c_1R}
```

for an absolute $`c_1>0`$. All the other factors are at most one. For each $`q`$ the set of $`t`$ rounding to $`q`$ has length at most one. Thus (2.4) restricted by (2.6) requires at least $`c_2 e^{c_1R}`$ distinct integers $`q`$, where $`c_2>0`$ is absolute. They are at most $`e^{4x}`$. Take $`v_p(q)=r_p(q)`$, choose $`c_*=c_1/2`$, and increase $`R_0`$ to absorb $`c_2`$. ∎

### 2.1 Converting an exclusion of tables into a mass bound

**Proposition 2.3.** Assume (2.1) and let $`R_0\le W\le g`$. Suppose that for every integer $`T\le x^2`$ with $`W\le R=T/(128g)\le5g`$, no admissible table on $`T`$ columns has $`a(\mathcal T )\ge c_*R`$, where the constants are from Lemma 2.2. Then every family $`A`$ avoiding at $`x`$ satisfies

(2.7)

```math
M_A(y)\ll x+gW .
```

*Proof.* We may first restrict to the prime part of $`A`$. Avoidance implies $`w_p<1`$, since $`p`$ copies of $`1/p`$ give one. The primes $`p\ge e^x`$ contribute at most $`1-e^{-x}`$. Otherwise adding their copies one by one up to the first strict crossing of $`1-e^{-x}`$ would give a sum at most one, since each step is at most $`e^{-x}`$.

For $`e^y\le p<e^x`$ the primes of weight $`w_p\le1/g`$ contribute $`O(x)`$ by the final paragraph of [I, Section 3]. We include the deduction to specify the uniformity used here. For $`\alpha=2^{-j}/g`$, $`j\ge0`$, take the primes of the indicated range with $`\alpha/2<w_p\le\alpha`$. The common interval lemma [I, Section 3, (5)] bounds their total weight by a constant times

```math
1+\alpha x+ \sup_I\sum_{\substack{p\ \text{in the group}\\p\mathbb Z \cap I\ne\varnothing}}w_p, \qquad I\subseteq[1,e^{3x}],\quad |I|\ll\sqrt{x\max(x,1/\alpha)} .
```

Here $`|I|`$ denotes length. The lemma applies since the denominators are below $`e^x`$, $`m_p<p`$, and the weights are in $`(\alpha/4,\alpha]`$. Each positive integer in $`I`$ has at most $`3g`$ prime factors from the group. Counting integers in $`I`$ thus gives a bound

```math
O\bigl(1+\alpha x+g(\alpha x+\sqrt{\alpha x})\bigr).
```

There are $`O(x)`$ nonempty groups, because $`w_p>e^{-x}`$ on this support. The two geometric series now give $`O(x+x/g+\sqrt{xg})=O(x)`$. The same light-prime estimate also follows directly from [K, Lemma 2, (3.2)], using the bound $`3g`$ for the maximum number of primes in one group dividing any given positive integer at most $`e^{3x}`$.

For $`1/g\le\alpha\le1`$, set

(2.8)

```math
T=\left\lceil512g\max(W,1/\alpha)\right\rceil, \qquad R=T/(128g).
```

Since $`W,1/\alpha\le g`$ and $`g\le x/L^2`$, we have $`T\le x^2`$, $`4W\le R\le5g`$, and $`2/R\le\alpha`$. If $`T`$ distinct primes in the range each had $`w_p\ge\alpha`$, Lemma 2.2 would contradict the hypothesis. There are therefore $`O(gW+g/\alpha)`$ such primes. Sum the resulting weight bounds over $`\alpha=2^j/g\le1`$, $`j\ge0`$, counting a prime of weight in $`[\alpha,2\alpha)`$ at cost $`2\alpha`$. Since $`\sum_j\alpha\le2`$, the bound is $`O(gW+g(1+\log g))`$. This proves (2.7), as $`gL\le x`$. ∎

## 3 Integer labels and polynomial rank

View a column $`p`$ of an admissible table as the point $`z_p=(v_p(q))_{q\in Q}`$ in $`\mathbb Z ^Q`$. For $`d\ge1`$ let $`H_d(\mathcal T )`$ be the rank over $`\mathbb Q`$ of the matrix

```math
\bigl(P(z_p)\bigr)_{P,\ p\in\mathcal P },
```

where $`P`$ runs through all monomials in the variables indexed by $`Q`$ of total degree at most $`d`$, including the constant one. With the table understood, $`H_d(I)`$ means the same rank restricted to a set $`I\subseteq\mathcal P`$ of columns. It is also the dimension of the space of evaluation vectors of rational polynomials of total degree at most $`d`$ on $`I`$.

**Lemma 3.1 (Linear rank).** If $`|\mathcal P |\ge\lceil7g\rceil`$, then

```math
H_1(\mathcal T )\ge\frac{a(\mathcal T )}{5L}.
```

*Proof.* The entries on any $`\lceil7g\rceil`$ columns distinguish the row labels. Indeed, equality of two rows there would make the difference of their labels divisible by a product of distinct primes at least $`e^{7x}`$, whereas the labels belong to $`[0,e^{4x}]`$. Let $`r=H_1(\mathcal T )`$. Choose $`r`$ basis columns of the matrix with columns $`(1,z_p)`$. Equality of two coordinate rows on these basis columns implies equality on the entire matrix by linearity. Hence

```math
|Q|\le (2\lfloor U\rfloor+1)^r\le e^{5Lr}.
```

∎

**Lemma 3.2 (Rank bound and restriction to columns).** For an integer $`d\ge1`$ with $`dL\le y/100`$, every admissible table satisfies

(3.1)

```math
H_d(\mathcal T )\le 12dg .
```

For every subset $`I`$ of at least $`n_d=\lceil7dg\rceil`$ columns,

(3.2)

```math
H_d(I)\ \ge\ \frac{y/2}{y/2+4dL+2L+\log 3}\,H_d(\mathcal T )\ > \ \frac12 H_d(\mathcal T ).
```

In particular the fraction tends to one uniformly when $`dL=o(y)`$.

*Proof.* Choose $`r=H_d(\mathcal T )`$ monomials $`P_1,\ldots,P_r`$ whose evaluation vectors are linearly independent. Write $`z=(q)_{q\in Q}`$ for the vector of labels. For $`b=(b_1,\ldots,b_r)\in\{0,\ldots,\lfloor e^{y/2}\rfloor\}^r`$, form the integer polynomial $`P_b=\sum_j b_j P_j`$. Its integer value $`h_b=P_b(z)`$ satisfies

```math
P_b(z_p)\equiv h_b\pmod p\quad(p\in\mathcal P ).
```

Since $`r\le x^2`$, $`y\le\sqrt x`$, and the labels are nonnegative,

(3.3)

```math
\begin{aligned} 0\le h_b&\le r e^{y/2+4dx} < e^{5dx},\\ |P_b(z_p)|&\le r e^{y/2}x^{4d} \le \exp(y/2+4dL+2L)=:V . \end{aligned}
```

We have $`2V<e^y`$, and $`\log(2\lfloor V\rfloor+1)\le y/2+4dL+2L+\log 3<0.6y`$. Thus if $`h_b=h_{b'}`$, the corresponding column values are equal as integers at every prime. Independence forces $`b=b'`$. There are at least $`\exp(ry/2)`$ distinct integers $`h_b`$. Comparison with $`1+e^{5dx}\le e^{6dx}`$ proves (3.1).

On $`I`$ the product of the primes is at least $`e^{7dx}`$. Consequently the values of $`P_b`$ on $`I`$ determine $`h_b`$ uniquely by (3.3). If $`s=H_d(I)`$, the values on $`s`$ basis columns of the degree-$`d`$ evaluation matrix on $`I`$ determine all those values. Counting the possibilities gives

```math
ry/2\le s\log(2\lfloor V\rfloor+1).
```

This gives (3.2). ∎

The large coefficients in this proof are used only to distinguish integers. In the next argument we bound determinants of matrices of the original monomials. Their entries have absolute value at most $`x^{4d}`$.

## 4 Grouping columns by parity

Partition the columns into classes $`I`$ according to the full vector $`z_p\bmod 2`$. Thus within a class, for any given row $`q`$, all entries $`v_p(q)`$ have the same parity. Our aim is to control the sum of the local ranks $`H_d(I)`$ by one rank on the entire table.

**Lemma 4.1 (Indicators modulo a power of two).** Put $`u=\lceil10L\rceil`$. For any positive integer $`M`$ and each parity class $`I`$, there exists a rational polynomial $`G_I`$ of total degree less than $`2(M+u)`$, taking integer values on the columns, such that

```math
G_I(z_p)\equiv\mathbf 1 _{p\in I}\pmod{2^M} \qquad(p\in\mathcal P ).
```

*Proof.* There are at most $`x^2`$ parity classes. There exist $`u`$ linear forms over $`\mathbb F_2`$ whose joint values separate the distinct parity vectors. Indeed, for independent uniform forms any given pair collides with probability $`2^{-u}`$, and $`x^4 2^{-u}<1`$. Lift their coefficients to zero and one, and add even constants to obtain affine forms $`l_1,\ldots,l_u`$ taking nonnegative integer values at every column. For a fixed class $`I`$, let $`f_i(n)`$ be the indicator that $`n`$ has the prescribed parity of $`l_i`$ on $`I`$. The product $`\prod_{i=1}^u f_i(l_i(z_p))`$ is precisely $`\mathbf 1 _{p\in I}`$.

For either parity indicator $`f`$, let $`\Delta f(n)=f(n+1)-f(n)`$. Period two gives $`\Delta^2 f=-2\Delta f`$, and $`2^{\lfloor j/2\rfloor}`$ divides $`\Delta^j f(0)`$ for all $`j\ge0`$. At every nonnegative integer $`n`$ we have the finite identity

```math
f(n)=\sum_{j=0}^n\binom nj\Delta^j f(0),
```

by expanding $`(1+\Delta)^n`$. Expand the product of the $`u`$ identities, using $`\binom nj=0`$ for $`j>n`$. Retain only the terms with $`j_1+\cdots+j_u<2(M+u)`$. Every omitted term has $`\sum_i\lfloor j_i/2\rfloor\ge M`$, so its value is divisible by $`2^M`$. The retained sum, with $`\binom{l_i}{j_i}`$ interpreted as a rational polynomial, gives the asserted degree and is integer-valued on the columns. All congruences are taken after evaluation at these integer points. ∎

**Lemma 4.2 (Sum of local ranks).** For $`d\ge1`$ integral and $`D=\lceil10^4 Ld\rceil`$, the parity classes of an admissible table satisfy

(4.1)

```math
\sum_I H_d(I)\le 2H_D(\mathcal T ).
```

*Proof.* Set $`M=\lceil100dL\rceil`$, $`u=\lceil10L\rceil`$, and $`r_I=H_d(I)`$. In each class choose $`r_I`$ monomials of degrees at most $`d`$ and $`r_I`$ columns giving a nonsingular square integer matrix $`A_I`$. Hadamard's inequality gives

```math
1\le|\det A_I| \le(\sqrt{r_I}\,x^{4d})^{r_I} \le x^{6dr_I},
```

since $`r_I\le x^2`$. Writing $`\nu_2`$ for the exponent of two in a nonzero integer, we obtain

```math
\nu_2(\det A_I) \le 6dLr_I/\log 2 < Mr_I/2.
```

For each $`I`$ multiply its selected monomials by the polynomial $`G_I`$ of Lemma 4.1 and evaluate them on the selected columns of *all* classes. Stack the resulting rows into a square integer matrix $`A'`$ with the classes ordered in the same way on both axes. We have

```math
A'\equiv \operatorname{diag}(A_I)_I\pmod{2^M}, \qquad \operatorname{rank} _{\mathbb Q } A'\le H_D(\mathcal T ).
```

Indeed each product has degree less than $`d+2(M+u)\le D`$. Here the indicators use just the parity of the coordinates of $`z_p`$, so their degrees add to the monomial degree.

Apply integral unimodular row and column operations taking each $`A_I`$ to Smith normal form, and apply the same blockwise operations to $`A'`$. The resulting matrix is congruent modulo $`2^M`$ to a diagonal matrix. In block $`I`$ the sum of the valuations of its Smith entries is $`\nu_2(\det A_I)<Mr_I/2`$. At least half of those entries therefore have valuation less than $`M`$. Keep the rows and columns indexed by all such entries. For each retained index with diagonal valuation $`a<M`$, divide the corresponding row by $`2^a`$. This gives an integer matrix with odd diagonal entries and even off-diagonal entries, since the errors before division were multiples of $`2^M`$. The matrix is invertible modulo two and hence over $`\mathbb Q`$. This proves $`\operatorname{rank} _{\mathbb Q } A'\ge\frac12\sum_I r_I`$, as required. ∎

## 5 Shrinking the table and iterating the rank bound

For a column $`p`$ define its diameter by

```math
\operatorname{diam}_p(\mathcal T ) =\max_{q,q'\in Q}|v_p(q)-v_p(q')| .
```

We first quantify the cost of halving the diameters. This operation will be applied several times at a fixed degree before we pass to the next degree.

**Lemma 5.1 (One step).** Suppose that $`dL\le y/100`$, $`D=\lceil10^4Ld\rceil`$, $`n=\lceil7dg\rceil`$, and $`r=H_d(\mathcal T )\ge4`$. Write

```math
h=H_D(\mathcal T ),\qquad E=40(1+h/r).
```

If $`|\mathcal P |>nE`$, there is an admissible table $`\mathcal T '`$ on a subset $`\mathcal P '`$ of the columns with

(5.1), (5.2), (5.3)

```math
\begin{aligned} |\mathcal P |-|\mathcal P '|&\le nE,\qquad a(\mathcal T )-a(\mathcal T ')\le E, \\ \operatorname{diam}_p(\mathcal T ')&\le\tfrac12\operatorname{diam}_p(\mathcal T ) \quad(p\in\mathcal P '), \\ H_b(\mathcal T ')&\le H_b(\mathcal T ) \quad\text{for every integer }b\ge1. \end{aligned}
```

*Proof.* Let $`s=\lfloor r/2\rfloor\ge r/3`$. Partition the columns into the parity classes of Section 4. Keep all classes with $`H_d(I)>s/2`$. By (4.1), there are at most $`4h/s`$ of them.

Group the remaining classes in any order, adding the next class to the current group unless this would make the sum of their ranks exceed $`s`$. In that case start a new group. Each rank being added is at most $`s/2`$, so every completed group except possibly the last has rank sum greater than $`s/2`$. There are at most $`1+4h/s`$ groups. On each group the rank of the union of the columns is at most the sum of the individual ranks, hence at most $`s`$. By (3.2) it has fewer than $`n`$ columns. Delete all these groups. The column loss is at most $`n(1+4h/s)\le nE`$, so some columns remain.

For each row record the parity of its label and one entry parity per kept class. These bits determine the parity of every remaining entry of the row. Keep the largest set of rows with a common record. This costs at most $`(1+4h/s)\log 2\le E`$ in the logarithm of their number. Let $`q_*`$ be the least label kept. For each retained row make the replacements

(5.4)

```math
q'=\frac{q-q_*}{2},\qquad v'_p(q')=\frac{v_p(q)-v_p(q_*)}{2}.
```

These are integers. The labels remain distinct and in $`[0,e^{4x}]`$, the entries have absolute value at most $`U`$, and (2.2) holds since all the primes are odd. This proves (5.1) and (5.2).

Each new coordinate is a rational linear combination of old coordinates, restricted to the retained columns. Substituting these linear combinations in a polynomial of degree at most $`b`$ gives an old polynomial of degree at most $`b`$. Restriction to a subset of the columns cannot increase the dimension of the evaluation space. This proves (5.3). ∎

### 5.1 An induction uniform over the tables

Fix a positive integer $`k`$, possibly depending on $`x`$. Define

(5.5)

```math
d_0=1,\qquad d_{i+1}=\lceil10^4Ld_i\rceil,\qquad n_i=\lceil7d_i g\rceil\quad(0\le i < k),\qquad N=\lceil10L\rceil .
```

For a proposed table with $`T`$ columns and $`a(\mathcal T )\ge c_*R`$, where $`R=T/(128g)`$, put

(5.6)

```math
T_0=2^{-k}T,\qquad a_0=2^{-k}c_*R .
```

A table is at *level* $`i`$ if it is admissible for the fixed $`x,y`$, has between $`2^i T_0`$ and $`T`$ columns, and satisfies $`a(\mathcal T )\ge 2^i a_0`$. The parameters in (5.6) stay fixed even as the number of columns decreases.

**Proposition 5.2 (Rank iteration).** Let $`T\le x^2`$, $`d_kL\le y/100`$, $`a_0\ge20L`$, and $`T_0\ge\lceil7g\rceil`$. Suppose positive real numbers $`M_0,\ldots,M_k`$ satisfy

(5.7)

```math
M_0\le a_0/(5L)
```

and, for every $`0\le i<k`$,

(5.8)

```math
\begin{aligned} 40N(1+M_{i+1}/M_i)& < a_0,\\ 40Nn_i(1+M_{i+1}/M_i)& < T_0 . \end{aligned}
```

Then $`H_{d_i}(\mathcal T )\ge M_i`$ for every level $`i`$ table, $`0\le i\le k`$. In particular, existence of a table on $`T`$ columns with $`a(\mathcal T )\ge c_*R`$ forces

(5.9)

```math
M_k\le12d_k g.
```

*Proof.* For every level zero table, Lemma 3.1 and (5.7) give $`H_1(\mathcal T )\ge a_0/(5L)\ge M_0`$. At every level $`H_{d_i}(\mathcal T )\ge H_1(\mathcal T )\ge4`$, since $`a_0\ge20L`$. Suppose the assertion holds at level $`i`$, and take any level $`i+1`$ table $`\mathcal T _0`$. Assume for a contradiction that $`H_{d_{i+1}}(\mathcal T _0)<M_{i+1}`$.

Apply Lemma 5.1 repeatedly with $`d=d_i`$. As long as the current table $`\mathcal T`$ is at level $`i`$, the induction hypothesis and (5.3) give

```math
H_{d_i}(\mathcal T )\ge M_i,\qquad H_{d_{i+1}}(\mathcal T )\le H_{d_{i+1}}(\mathcal T _0) < M_{i+1}.
```

In particular the cost parameter $`E`$ is at most $`E_i=40(1+M_{i+1}/M_i)`$. Since $`n_i E_i<T_0`$, the lemma applies. After any $`j\le N`$ steps the losses in column count and log row count are at most $`j n_i E_i`$ and $`j E_i`$, respectively. By (5.8) these are smaller than $`T_0`$ and $`a_0`$. The initial margins between levels $`i+1`$ and $`i`$ are at least $`2^i T_0`$ and $`2^i a_0`$. Induction on $`j`$ therefore justifies all $`N`$ steps. These losses are charged within this one induction step. At the preceding level we use the rank conclusion for every eligible table, with no need to repeat its construction on the current columns.

Each remaining column now has diameter at most $`2x^4 2^{-N}<1`$ and hence is constant on the rows. Yet there are at least two row labels and at least $`\lceil7g\rceil`$ columns, so the product argument in Lemma 3.1 distinguishes the labels. This contradiction proves the assertion at level $`i+1`$. For $`i=k`$ apply (3.1) to obtain (5.9). ∎

Notice the order of operations. At each step the lower bound holds for the current table by the induction over all tables. We may therefore choose a fresh basis in Lemma 3.2. Equation (5.4) uses just the current labels and entries. No auxiliary polynomial values need to survive deletion, and the only assertion carried forward about the higher degree is the upper bound (5.3).

## 6 The linear tail bound

*Proof of Theorem 1.1.* Take $`y=W=Y`$, with $`Y`$ as in (1.2). We have $`L^2\le Y\le\sqrt x`$ and $`R_0\le Y\le g=x/Y`$ for all sufficiently large $`x`$. To apply Proposition 2.3, suppose there is an admissible table with $`T\le x^2`$ columns, $`Y\le R=T/(128g)\le5g`$, and $`a(\mathcal T )\ge c_*R`$. We will violate (5.9).

Use the degrees in (5.5) and choose

(6.1)

```math
k=\left\lfloor\frac{B}{\ell+20}\right\rfloor,\qquad M_0=1,\qquad \frac{M_{i+1}}{M_i}=\frac{Y}{d_i L^3\,2^{2k}} \quad(0\le i < k).
```

In particular $`k\sim\sqrt{2L/(\ell+20)}\to\infty`$ and $`\ell=o(k)`$. We verify the hypotheses of Proposition 5.2 uniformly in the level and in the proposed table.

**Degrees and initial sizes.** Since $`\lceil10^4 Ld_i\rceil\le (10^4+1)Ld_i`$ for large $`x`$, $`\log d_i\le i(\ell+10)`$. Also $`B\ge k(\ell+20)`$, so

(6.2)

```math
\frac{2^k d_k}{Y} \le\exp\bigl(-(10-\log 2)k\bigr).
```

Thus $`d_kL=o(Y)`$. In fact $`\log(Y/(d_k L^3\,2^{2k}))\ge (10-2\log 2)k-3\ell\to\infty`$. Every ratio in (6.1) tends uniformly to infinity. From $`R\ge Y`$ we get $`a_0/L\to\infty`$ and $`T_0\ge128gY/2^k`$, so $`T_0\ge\lceil7g\rceil`$ and (5.7) holds.

**Losses in the iteration.** Write $`\lambda_i=M_{i+1}/M_i`$. For large $`x`$ we have $`1+\lambda_i\le2\lambda_i`$ simultaneously for $`0\le i<k`$. Using $`N\le11L`$, $`n_i\le8d_i g`$, and $`a_0=c_*R/2^k,\ T_0=128gR/2^k`$, we get

```math
\begin{aligned} \frac{40N(1+\lambda_i)}{a_0} &\le \frac{880}{c_*d_i}\frac{Y}{R L^2\,2^k},\\ \frac{40Nn_i(1+\lambda_i)}{T_0} &\le 55\frac{Y}{R L^2\,2^k}. \end{aligned}
```

Since $`R\ge Y`$ and $`d_i\ge1`$, both bounds tend to zero uniformly in $`i`$ and $`T`$. This proves (5.8).

**The final rank.** Taking logarithms in (6.1) gives

```math
\begin{aligned} \log M_k &= kB-\sum_{i=0}^{k-1}\log d_i -3k\ell-2k^2\log 2\\ &\ge kB-\tfrac12 k^2(\ell+10)-3k\ell-2k^2\log 2\\ &\ge kB-\tfrac12 k^2(\ell+14) \end{aligned}
```

for sufficiently large $`x`$, because $`10+4\log 2<14`$ and $`\ell=o(k)`$. The rounding of $`k`$ costs at most $`(\ell+20)/2`$, since

```math
kB-\tfrac12 k^2(\ell+20) =L-\frac{\ell+20}{2}\left(k-\frac{B}{\ell+20}\right)^2 \ge L-\frac{\ell+20}{2}.
```

It follows that $`\log M_k\ge L+3k^2-(\ell+20)/2>L+\log 12`$. On the other hand (5.9) and (6.2) give $`M_k\le12d_k g<12x`$. This contradiction excludes every proposed table. Proposition 2.3 now gives $`M_A(Y)\ll x+gY=2x`$. ∎

## 7 The estimate for a fixed number of iterations

*Proof of Theorem 1.3.* Fix $`k\ge1`$ before choosing $`x`$ and $`y`$. Let $`C_k=100(10^4+1)^k`$. If $`C_kL^{k+1}\le y\le\sqrt x`$, then (2.1) holds and the degrees of (5.5) satisfy $`d_k L\le y/100`$. We shall use Proposition 2.3 with

(7.1)

```math
W=D_k g^{1/(k+1)} L^{1+k/2}
```

for a sufficiently large constant $`D_k\ge1`$, chosen at the end. For every fixed such choice, $`W=o(g)`$ and $`W`$ grows faster than every fixed power of $`L`$, uniformly since $`g\ge\sqrt x`$.

Suppose there is a table as in that proposition with $`W\le R=T/(128g)\le5g`$ and $`a(\mathcal T )\ge c_*R`$. The lower bound used here is $`R\ge W`$, which applies also when $`W<y`$. We have $`a_0/L\to\infty`$ and $`T_0\ge\lceil7g\rceil`$. For every $`D_k\ge1`$ and $`i\le k`$,

```math
\frac{d_iL}{R} \le\frac{(10^4+1)^k L^{k/2}}{x^{1/(2(k+1))}}=o(1).
```

Fix $`b_k=2^{-k}\min(c_*,1)/1000`$, independently of $`D_k`$, and take

(7.2)

```math
M_0=b_k R/L,\qquad \frac{M_{i+1}}{M_i}=\frac{b_k R}{d_i L}.
```

For (5.7) it suffices to take $`b_k\le2^{-k}c_*/5`$. By $`N\le11L`$ and $`n_i\le8d_i g`$ the two left sides of (5.8) are at most

```math
440(L+b_kR/d_i),\qquad 3520(d_i g L+b_k g R),
```

respectively. Our choice gives $`440 b_k<2^{-k}c_*/2`$ and $`3520 b_k<2^{-k}64`$. The other terms are $`o(R)`$ and $`o(gR)`$, respectively, so these bounds are strictly below $`a_0=2^{-k}c_*R`$ and $`T_0=2^{-k}128gR`$. Thus the proposition on rank iteration applies.

By (7.2) and (5.9),

```math
M_k=\frac{b_k^{k+1}R^{k+1}}{L^{k+1}\prod_{i=0}^{k-1}d_i} \le12d_k g .
```

Multiplying through and using $`d_i\le((10^4+1)L)^i`$ gives

```math
R^{k+1}\le\frac{12gL^{k+1}}{b_k^{k+1}}\prod_{i=0}^k d_i \le\frac{12gL^{k+1}}{b_k^{k+1}} \bigl((10^4+1)L\bigr)^{k(k+1)/2}.
```

Thus the choice $`D_k=2\cdot12^{1/(k+1)}(10^4+1)^{k/2}/b_k`$ gives $`R\le W/2`$ by (7.1), contradicting $`R\ge W`$. For this fixed $`D_k`$ and sufficiently large $`x`$ we have $`R_0\le W\le g`$. Proposition 2.3 yields

```math
M_A(y)\ll x+gW \ll_k x+g^{1+1/(k+1)}L^{1+k/2},
```

as claimed. ∎

## Contributions and scope of verification

ZougeKanade initiated the project, chose the problem, organized the research and review process, and made decisions about direction, scope and resources. Zouge Mathematics is the project name and implies no institutional affiliation.

AI agents working in OpenAI Codex developed the mathematical arguments and proofs, cross-checked individual arguments during the underlying research, compared public references, and drafted and edited this paper.

We received one report on a two-stage external AI reading of the preceding draft. The initial reading used a version without the byline and included the relevant background from [I]. The second reading also had access to the attributed manuscript, selected research records and a literature comparison. The present revision was prepared after that review. Human peer review remains outstanding.

The Lean development accompanying [I] concerns the results of that paper. The present tail estimates and the sharpened reduction have no accompanying formalization.

## References

- [CMY] E. Croot, J. Mao and C. H. Yip, [*An inverse theorem on sets with rich additive structure modulo primes*](https://arxiv.org/pdf/2510.08862v2), arXiv:2510.08862v2, 4 December 2025.

- [EG] P. Erdős and R. L. Graham, [*Old and New Problems and Results in Combinatorial Number Theory*](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), Monographies de L'Enseignement Mathématique 28 (1980), p. 40. See also [Erdős problem 312](https://www.erdosproblems.com/312).

- [FC] Google DeepMind, [*Formal Conjectures, Erdős problem 312*](https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/312.lean), indexed statement at commit `b95b16c`.

- [K] S. Korsky, [*Approximating 1 by Sums of Unit Fractions*](https://arxiv.org/pdf/2607.04157v2), arXiv:2607.04157v2, 8 October 2026.

- [LZ] H. Li and Z. Zhang, [*Improved Bounds for Unit Fractions*](https://arxiv.org/pdf/2612.04037v1), arXiv:2612.04037v1, 2 December 2026.

- [LS] Y. P. Liu and M. Sawhney, [*On Further Questions Regarding Unit Fractions*](https://arxiv.org/pdf/2404.07113v1), arXiv:2404.07113v1, 10 April 2024.

- [N] Neutron-ICEY, [*Linear bound for the compressed composite mass and reduction to primes*](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9104), goldbach-proofs, GitHub Discussion #9104, 9 December 2026, display (1) and the sections on primes and equivalence. Accessed 12 December 2026.

- [I] ZougeKanade, [*Approximating One by Reciprocal Subsums and a Reduction to Primes*](https://github.com/ZougeKanade/math/blob/v1.0.0/preprints/001-reciprocal-subsums/Manuscript.md), Zouge Mathematics 001, revision 6, [release v1.0.0](https://github.com/ZougeKanade/math/releases/tag/v1.0.0), 5 December 2026.
