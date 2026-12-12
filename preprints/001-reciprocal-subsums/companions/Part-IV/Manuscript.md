# A Power Improvement for Reciprocal Subsums Approaching One from Below

ZougeKanade · Zouge Mathematics

13 December 2026 · [PDF](Manuscript.pdf) · [LaTeX](Manuscript.tex) · [中文摘要](摘要.md) · [Verification record](Evidence.md)

## Abstract

Suppose that the reciprocals of a finite list of positive integers, with repetitions allowed, have sum greater than $`K>1`$. We prove that some subsum belongs to $`(1-\exp(-cK^{19/37}),1]`$ for an absolute $`c>0`$. More generally the exponent can be any fixed $`\gamma`$ with $`1/2<\gamma<1520/2959`$. Using in addition the maximum-slope theorem of Chen and Yuan, the range extends to $`1/2<\gamma<400/773`$, including $`15/29`$. The proof extracts a table of small simultaneous residues from a hypothetical obstruction. A volume comparison using congruences modulo prime squares bounds the rank of cubic products from above. We obtain an incompatible lower bound by estimating the singular values of third tensor powers. Two trace estimates on a single spectral subspace handle the case of small fourth moments of the pairwise inner products. The exponential rate asked for in Erdős problem 312 remains open.

## Introduction

Let $`A=(a_1,\ldots,a_n)`$ be a finite list of natural numbers, where $`1/0`$ is interpreted as zero. Put

```math
M(A)=\sum_i\frac1{a_i},\qquad S_A(I)=\sum_{i\in I}\frac1{a_i}\quad(I\subseteq\{1,\ldots,n\}).
```

In particular, different copies of the same denominator can be chosen separately. Erdős and Graham [EG, p. 40] ask whether one can take $`\gamma=1`$ in the following estimate, allowing a threshold on the length that depends on $`K`$.

**Theorem 1.** Fix $`1/2<\gamma<1520/2959`$. There exists $`c_\gamma>0`$ such that for every real $`K>1`$ and every $`A`$ with $`M(A)>K`$, some $`I`$ satisfies

(1)

```math
1-\exp(-c_\gamma K^\gamma)<S_A(I)\le1.
```

**Theorem 2.** With the additional input of Chen and Yuan [CY, Theorem 1.2], the conclusion of Theorem 1 holds for each fixed $`1/2<\gamma<400/773`$.

Both statements allow the length threshold to be zero. Neither upper endpoint is included. For example we can take $`19/37`$ in Theorem 1 and $`15/29`$ in Theorem 2. We give asymptotic proofs without numerical starting thresholds.

Both proofs use the lattice estimates in Reis and Rothvoss [RR, Theorems 1, 3 and 35]. Theorem 1 uses orthogonal direct sums of weakly stable lattices and does not require the maximum-slope theorem of Chen and Yuan. Theorem 2 uses that additional input for the two tensor product comparisons in Sections 5.2 and 5.3.

**Previous bounds.** Korsky [K, Theorem 1] obtained a deficit at most $`\exp(-c\sqrt{K\log K})`$ for large $`K`$. Theorem A of [I] gives a deficit less than $`\exp(-c\sqrt K\log K)`$. For the first example above, $`K^{19/37}/(\sqrt K\log K)=K^{1/74}/\log K\to\infty`$. Related work [II, III] treats large prime denominators, approximation over primes and the separation of subsums. A further reduction to primes and estimates for compressed composites have been reported by Neutron-ICEY [N]. We give the arguments needed below, including the reduction from general lists. None of the bounds in those papers is required as a hypothesis.

**Parameters.** All logarithms are natural. Let $`x`$ tend to infinity through positive real values, and write

```math
L=\log x,\qquad h=x/L,\qquad \eta=e^{-x}.
```

Call $`A`$ *avoiding at* $`x`$ if no $`S_A(I)`$ belongs to $`(1-\eta,1]`$. The task is to prove, uniformly over avoiding lists,

(2)

```math
M(A)\ll_\gamma x^a, \qquad a=1/\gamma,\qquad \sigma=2-a .
```

We use the names *direct sum* and *tensor product* for the two versions of the lattice argument. The parameters are

| Version | $`a`$ | $`\sigma_0`$ | $`c_{\rm dim}`$ |
|---|---:|---:|---:|
| Direct sum | $`2959/1520<a<2`$ | $`81/1520`$ | $`2/3`$ |
| Tensor product | $`773/400<a<2`$ | $`27/400`$ | $`1/2 .`$ |

Here $`0<\sigma<\sigma_0`$. Fix, before making any choices of lists, projections or subsets,

```math
\theta=10^{-6}(1-\sigma/\sigma_0).
```

The constant $`c_{\rm dim}`$ will give the bound $`\rho\le c_{\rm dim}\sigma`$ in (20).

**Structure of the proof.** We first exclude a set of many primes, each contributing substantial mass, without any upper bound on the primes. A lattice projection turns avoidance into a large family of short integer rows. On any sufficiently large set of columns, distinct rows still differ in most entries. Sections 2 and 3 turn this separation into a rank lower bound for coordinatewise products using only a small number of multipliers.

In Sections 4 and 5, covariance gives a Euclidean structure on the space of column functionals. Rounding real directions to lattice points makes volume comparisons possible without losing a power of $`x`$ in rank. The quadratic comparison gives a lower bound on the error of local low-rank approximations. In degree three, subtracting a common first-order Taylor polynomial gives divisibility by a square at each prime, and hence a rank *upper* bound.

Sections 6–8 contradict this upper bound. After normalizing the columns and projecting the tensor factors separately, we control the large inner products in any direction. Two cases arise according to a fourth moment. In the smaller case we use two traces on the same spectral subspace. In the larger case we recover information lost in a spectral truncation by considering quadratic forms on neighborhoods. Section 9 passes from primes to all lists.

**Conventions on limits.** If an asserted uniform conclusion fails, work along a sequence of counterexamples with $`x\to\infty`$. After passing to subsequences, finitely many exponents of quantities between fixed powers of $`x`$ can be taken to converge. Thus a notation such as $`n=x^{a+o(1)}`$ concerns that sequence. A claim about all subsets of a given size is uniform. In a contradiction one may first choose a violating subset for each $`x`$. All powers with a fixed positive margin absorb rounding of dimensions and cardinalities. Constants in estimates may depend on fixed parameters. We work in finite dimensional real Euclidean spaces with the induced tensor norms.

## 1 A table of simultaneous residues

**Proposition 1.1.** Fix either version and assume its stated inputs. For all sufficiently large $`x`$, every multiset supported on a set $`E`$ of distinct primes with integer multiplicities $`m_p`$ satisfying (3) has a reciprocal subsum in $`(1-\eta,1]`$.

(3)

```math
|E|=N=\lceil x^a/L^4\rceil,\qquad p\ge P=NL^5,\qquad m_p/p\ge\alpha=x^{-0.08}\quad(p\in E).
```

We prove Proposition 1.1 by contradiction through the end of Section 8. Assume an avoiding multiset as in (3). Necessarily $`m_p<p`$, since $`p`$ copies give one. Consider the body of real multiplicities

```math
K=\left\{z\in\mathbb{R}^E: 0\le z_p/p\le\alpha,\ 1-3\eta/4\le\sum_p z_p/p\le1-\eta/4\right\}.
```

It is full dimensional, by putting mass $`(1-\eta/2)/N`$ on each coordinate, and contains no integer point. Its covering radius relative to $`\mathbb{Z}^E`$ is at least one. Indeed the translate $`K`$ itself misses the lattice, and after recentering at an interior point all smaller dilates are contained in it.

### 1.1 A projection with small volume

We use the covering bound of Reis and Rothvoss [RR, Theorem 3]. In dimension $`N`$ it bounds the covering radius of a convex body by $`O(\log^3(2N))`$ times the supremum of

```math
\left(\frac{\det(\Pi_W\mathbb{Z}^N)}{\operatorname{vol}_d(\Pi_W K)}\right)^{1/d}
```

over orthogonal projections onto spaces $`W`$ of dimension $`d\ge1`$ for which the projected lattice is discrete. Choose a projection reaching at least half this supremum and use a basis of the projected lattice as coordinates. This gives a surjective integer matrix $`A:\mathbb{Z}^E\to\mathbb{Z}^d`$ with

```math
\operatorname{vol}_d(AK)^{1/d}\ll L^3.
```

In these coordinates the volume has been divided by the determinant of the projected lattice.

Select $`d`$ independent columns of $`A`$. Their determinant has absolute value at least one. Put $`b=\min(\alpha,1/d)/32`$ and $`t=1-\eta/2`$. If $`d\ge2/\alpha`$, distribute mass $`t`$ uniformly over these columns. Otherwise put $`\alpha/4`$ on each of them and distribute the remainder uniformly over the others. This is possible since $`N\alpha\to\infty`$. Vary the masses on the selected columns by amounts in $`[-b,b]`$ subject to their sum of variations having absolute value at most $`\eta/4`$. All coordinate bounds hold. The fraction of the cube retained is $`\gg\eta`$, because a sum of independent uniforms on $`[-b,b]`$ has a symmetric density decreasing away from zero and is supported on $`[-db,db]`$, with $`db\le1/32`$. The density assertion follows by successive convolution with a symmetric interval. Returning to multiplicities gives

```math
\operatorname{vol}_d(AK)\gg\eta(2Pb)^d.
```

First $`Pb\gg L^5`$ since $`d\le N`$, giving $`d\log L\ll x`$. Then $`b\gg1/x`$ and $`P=x^{a+o(1)}`$ give $`dL\ll x`$.

Set $`D=AK-AK`$. To see that $`\operatorname{vol}_d D\le4^d\operatorname{vol}_d(AK)`$, observe that for every $`z\in D/2`$ the intersection of $`AK`$ with $`AK+z`$ contains a translate of $`AK/2`$, and the integral of the intersection volume is $`\operatorname{vol}_d(AK)^2`$. The symmetric inverse Santaló inequality [RR, Theorem 35] gives $`\operatorname{vol}_d(D^\circ)^{1/d}\gg1/(dL^3)`$, where $`D^\circ=\{u:\sup_{z\in D}\langle u,z\rangle\le1\}`$. With $`H=CdL^3`$ for a sufficiently large absolute $`C`$, a translate of $`(H/2)D^\circ`$ contains at least $`e^{6d}`$ integer points, by averaging over a fundamental cell. Subtract one of them to obtain at least that many integer vectors in $`HD^\circ`$.

### 1.2 From small width to residues

For each such $`u`$, put $`b'=A^\top u`$. The functional $`z\mapsto b'\cdot z`$ has width at most $`H`$ on $`K`$. Choose an integer median $`q`$ of the numbers $`p b'_p`$ and set $`s_0=\lceil2/\alpha\rceil`$. Distribute mass $`t`$ uniformly on the $`s_0`$ largest numbers, then on the $`s_0`$ smallest. The two averages differ by at most $`H/t\le2H`$. Each nonextreme number and the median lie between these averages. All extreme numbers on either side of the median have total deviation at most $`2s_0H`$ on that side. Hence

```math
|q-pb'_p|\le 2H\ \text{off the two extreme sets},\qquad |q-pb'_p|\le 2s_0H\ \text{everywhere}.
```

Also $`|pb'_p|\le2e^xH`$, by putting mass $`\alpha/2`$ on that coordinate, splitting the balance uniformly to give total $`t`$, and varying the chosen mass by $`\pm\eta/4`$.

Take $`u\ne0`$. If $`|q|\le2H`$, then every $`|pb'_p|<P`$ because $`s_0H\le x^{1.08+o(1)}=o(P)`$. This forces $`b'=0`$, contradicting injectivity of $`A^\top`$. The interval $`[q-2H,q+2H]`$ therefore misses zero. Every integer in it has absolute value below $`e^{2x}`$ and at most $`O(h)`$ distinct prime divisors from $`E`$, by their product. At least $`N-2s_0`$ primes must occur, so $`H\gg N/h`$ and

```math
d\gg N/(hL^3)=x^{a-1+o(1)}.
```

Record the two extreme sets, breaking ties consistently, and the signed deviations $`q-pb'_p`$ on them. The logarithm of the number of possible records is $`O(s_0L)=o(d)`$. In a largest class subtract one fixed vector, its label and all its deviations from the others, including itself. On extreme coordinates the new deviations vanish. Elsewhere their absolute values are at most $`4H`$. Two identical new labels would give identical deviations since $`8H<P`$, hence identical vectors by injectivity. Passing to a subsequence, put

```math
d=x^{r+o(1)},\qquad a-1\le r\le1,\qquad \rho=1-r.
```

The new labels $`q`$ and deviations $`z_p(q)`$ give the table

(4)

```math
\begin{gathered} \mathcal Q\subset\mathbb{Z},\qquad \log|\mathcal Q|\ge x^{r-o(1)},\qquad |q|\le e^{2x},\\ z_p(q)\equiv q\pmod p,\qquad |z_p(q)|\le4H\le x^{r+o(1)} \quad(q\in\mathcal Q,\ p\in E). \end{gathered}
```

The label bound follows from $`|pb'_p|\le2e^xH`$ before subtraction. The augmented rows $`(q,(z_p(q))_{p\in E})`$ span a space of dimension at most $`d+1`$, since each row is a linear image of the label and the $`d`$ components of the vector difference.

## 2 Selection and approximation tools

### 2.1 Choosing centers and grouping the selected points

For each point $`i`$ let $`B_i`$ be a designated set of centers. Points and centers may have the same index set. Suppose that coefficients $`a_{ic}`$ satisfy $`|a_{ic}|\ge u>0`$ for $`c\in B_i`$ and $`\sum_c|a_{ic}|^2\le D_0`$ for every $`i`$. Select each center independently with probability $`\pi`$. If $`\pi D_0=o(t_0)`$ and $`t_0=o(u^2)`$, the expected number of points having exactly one selected center $`c_i\in B_i`$ and $`\sum_{c\ne c_i,\ c\ {\rm selected}}|a_{ic}|^2\le t_0`$ is at least

(5)

```math
(1-o(1))\pi\sum_i |B_i|.
```

Indeed, conditional on selecting any specified good center, the expected sum for the others is at most $`\pi D_0`$. Apply Markov's inequality. The events counted for different good centers of a fixed point are disjoint, since $`t_0<u^2`$. We call points so obtained successful and assign them to their unique good center. If one must also control an error, one may maximize the successful count minus a specified positive multiple of the error.

Suppose $`m_0`$ points are assigned and the largest load of a center is $`o(m_0/k)`$. Then one can split the selected centers into $`k`$ batches of loads $`(1+o(1))m_0/k`$. Assign the next center to a batch of smallest current load. The difference between largest and smallest loads never exceeds the largest individual load.

For a partition into batches $`C_j`$, give every selected center an independent uniform sign $`\xi_c`$ and put $`g_j(i)=\sum_{c\in C_j}\xi_c a_{ic}`$. For an assigned point $`i`$ let $`j(i)`$ be its batch. Then

```math
\mathbb{E}\|g(i)-\xi_{c_i}a_{i c_i}e_{j(i)}\|^2 =\sum_{c\ne c_i,\ c\ {\rm selected}}|a_{ic}|^2.
```

This identity needs no independence between different points.

### 2.2 Singular values of orthogonal blocks

For a matrix $`X=(x_i)_i`$ given by its columns, write

```math
\mathcal{E}_k(X)=\inf_{\dim F\le k}\sum_i\operatorname{dist}(x_i,F)^2 .
```

By singular value decomposition this is the sum of squared singular values after the first $`k`$, and is the least squared Frobenius error of a rank at most $`k`$ approximation. Suppose $`k_1`$ batches have sizes between half and twice the average, and the matrix $`X_j`$ on batch $`I_j`$ satisfies $`\mathcal{E}_{k_2}(X_j)\ge b|I_j|`$. Placing the batches in mutually orthogonal summands gives

(6)

```math
\mathcal{E}_{\lfloor k_1 k_2/4\rfloor}\left(\bigoplus_j X_j\right) \ge\frac{b}{4}\sum_j |I_j|.
```

Indeed the squared singular values form a multiset union. Among the first $`\lfloor k_1 k_2/4\rfloor`$ terms, at least half the batches supply at most $`k_2`$ terms each. Their remaining terms give the bound. Thus a matrix with error $`o(b\sum_j|I_j|)`$ in squared Frobenius norm has rank exceeding the displayed index. We will often rescale individual columns by nonzero scalars before applying this observation.

## 3 Rank from a small number of multipliers

For subspaces of $`\mathbb{R}^n`$, multiplication is coordinatewise and $`VW`$ denotes the span of all such products. Consider two matrices of real Euclidean columns $`X_i,Y_i`$ on the same $`n=x^{1+t+o(1)}`$ indices. Denote their row spaces by $`V_X,V_Y`$. Suppose each matrix has rank at most $`x^{r+o(1)}`$, all column norms are at most $`x^{1+o(1)}`$, and, for every fixed $`0<\xi<r`$ and every subset $`I`$ of at least $`x`$ indices,

(7)

```math
\min\left\{ \mathcal{E}_{\lfloor x^{r-\xi}\rfloor}((X_i)_{i\in I}), \mathcal{E}_{\lfloor x^{r-\xi}\rfloor}((Y_i)_{i\in I})\right\} \ge c_\xi |I|
```

for a constant $`c_\xi>0`$ independent of $`x,I`$.

**Lemma 3.1.** Let $`0<\epsilon\le\theta`$ be fixed, $`r=1-\rho`$, and $`k=\lceil x^{\rho+\epsilon}\rceil`$. Assume either

```math
\begin{array}{ll} 0\le\rho\le0.068,& t=0.6,\\ 0\le\rho\le0.036,& t=1/16+7\rho+40\theta . \end{array}
```

Under the preceding hypotheses, for sufficiently large $`x`$,

(8)

```math
m=\max_{u_1,\ldots,u_k\in V_Y}\dim\sum_j u_j V_X >x^{1+\epsilon/2}.
```

For a larger set of columns one can apply the lemma to a restriction of the required size. Every multiplier on the restriction lifts to a row on the original set, and the rank can only increase on lifting.

### 3.1 A kernel in one factor

Suppose $`m\le x^{1+\epsilon/2}`$ and fix a maximizing tuple. Consider $`T\colon V_X^{\oplus k}\to\mathbb{R}^n`$, $`T((w_j))=\sum_j u_jw_j`$. Let $`W`$ be the span of all components of elements of $`\ker T`$. Then

(9)

```math
\operatorname{codim}_{V_X} W\le m/k\le x^{r-\epsilon/2}, \qquad W V_Y\subseteq\operatorname{im} T .
```

The first bound follows from $`\ker T\subseteq W^{\oplus k}`$. For the inclusion let $`(w_j)\in\ker T`$ and $`y\in V_Y`$. If $`yw_j`$ lies outside the image, replace $`u_j`$ by $`u_j+sy`$. Apply the perturbed map to preimages of an image basis and to the kernel vector. Their exterior product has nonzero linear term in $`s`$, contradicting maximality.

In the span of the $`X_i`$, identify linear functionals with vectors. Project the $`X_i`$ onto the subspace of functionals giving rows in $`W`$. This removes at most $`m/k`$ directions. By (9) the projected columns tensored with $`Y_i`$ now have rank at most $`m`$. Further orthogonal projections on either factor preserve this upper bound.

### 3.2 Simultaneous bounds on two partial traces and two moments

Write $`x_i,y_i`$ for the current projected columns. With $`\mu=x^{-100}`$ put

```math
M=(x_i\otimes y_i)_i,\qquad K=MM^\top,\qquad D=K(K+\mu I)^{-1}.
```

Thus $`0\preceq D\preceq I`$, $`\operatorname{tr} D\le m`$, and $`\|(I-D)M\|_{\mathrm{op}}\le\sqrt{\mu}`$ by singular value decomposition. The partial trace $`\operatorname{Tr}_Y D`$ over the second factor is characterized by $`\langle v,(\operatorname{Tr}_Y D)v\rangle=\operatorname{tr}((vv^\top\otimes I)D)`$. We use the analogous definition for the other factor.

Whenever one of the following inequalities fails, remove a violating unit direction from the corresponding factor by orthogonal projection and recompute all quantities.

(10)

```math
\begin{aligned} \|\operatorname{Tr}_Y D\|_{\mathrm{op}},\ \|\operatorname{Tr}_X D\|_{\mathrm{op}} &\le x^{\rho+2\theta},\\ \left\|\sum_i\frac{x_i x_i^\top}{\mu+\|x_i\|^2}\right\|_{\mathrm{op}},\ \left\|\sum_i\frac{y_i y_i^\top}{\mu+\|y_i\|^2}\right\|_{\mathrm{op}} &\le n x^{-r+2\theta}. \end{aligned}
```

To count the steps use the two nonnegative, nonincreasing quantities

```math
\log\det(I+M^\top M/\mu),\qquad \sum_i\left(\log(1+\|x_i\|^2/\mu)+\log(1+\|y_i\|^2/\mu)\right).
```

Their initial values are $`O(mL)`$ and $`O(nL)`$, respectively, by the rank bound and the polynomial bounds on norms and dimensions. For a failure of the first partial trace bound let $`Q=vv^\top\otimes I`$ for a violating unit direction $`v`$. The first quantity drops by at least

```math
\operatorname{tr}\left((I+M^\top M/\mu)^{-1}M^\top Q M/\mu\right) =\operatorname{tr}(QD)>x^{\rho+2\theta}.
```

Indeed the positive matrix inside the determinant decreases by $`M^\top Q M/\mu`$. Conjugate by the old inverse square root and use $`-\log(1-b)\ge b`$ on the eigenvalues of the relative decrease. For a failure of the moment bound on the first factor the same scalar inequality gives a drop in the second quantity of at least $`\sum_i|\langle v,x_i\rangle|^2/(\mu+\|x_i\|^2)>n x^{-r+2\theta}`$. The other factor has the same estimates. The number of directions removed here is therefore

```math
O(mL x^{-\rho-2\theta}+Lx^{r-2\theta})=o(x^{r-\theta}).
```

Including the initial kernel step, at most $`O(x^{r-\epsilon/2})`$ directions have been removed.

In either factor fewer than $`x`$ columns have remaining length below $`x^{-\theta}`$. Otherwise the removed subspace would violate (7) for $`\xi=\epsilon/4`$. Call the other columns, with both lengths at least $`x^{-\theta}`$, good. For them write $`A_i=x_i/\|x_i\|`$, $`B_i=y_i/\|y_i\|`$, $`V_i=A_i\otimes B_i`$. Keeping the operator $`D`$ from the stopping step, we have

(11)

```math
\left\|\sum A_iA_i^\top\right\|_{\mathrm{op}},\ \left\|\sum B_iB_i^\top\right\|_{\mathrm{op}}\le n x^{-r+3\theta}, \qquad \|(I-D)V_i\|\le x^{-20}.
```

Indeed $`\mu=o(x^{-2\theta})`$ and $`\sqrt\mu\,x^{2\theta}\le x^{-20}`$.

### 3.3 A neighborhood of one column

Take any set of at least $`n/2`$ good columns. Write $`a_{ic}=|\langle A_i,A_c\rangle|^2`$ and $`b_{ic}=|\langle B_i,B_c\rangle|^2`$ on this set. The Gram matrix of the $`V_i`$ has trace at least $`n/2`$ and rank at most $`m`$, so $`\sum_{i,c}a_{ic}b_{ic}\ge n^2/(4m)`$. Discard pairs with either factor below $`x^{-\rho-5\theta}`$. By (11) the loss is at most $`2n^2x^{-1-2\theta}=o(n^2/m)`$. Sort both factors into dyadic intervals and average over $`c`$. Some center $`c`$ has a set $`G`$ with

(12)

```math
\begin{gathered} x^{-y}\le a_{ic}\le2x^{-y},\quad x^{-z}\le b_{ic}\le2x^{-z} \quad(i\in G),\\ 0\le y,z\le\rho+6\theta,\qquad |G|\ge x^{t+y+z-2\theta}. \end{gathered}
```

In fact there are $`O(L^2)`$ pairs of intervals, giving a count $`\gg n x^{y+z}/(m L^2)`$. The exponents $`y,z`$ may vary from one selection to the next.

Set $`u=1/16+\theta`$. Let $`C_B`$ contract the second factor against $`B_c`$, and let $`C_A`$ contract the first against $`A_c`$. By (10),

```math
\|C_B D\|_F^2=\operatorname{tr}(C_BD^2 C_B^\top) \le\operatorname{tr}(C_BD C_B^\top)\le x^{\rho+2\theta}.
```

Take the first $`f_0=\lceil x^{\rho+y+z+u+2\theta}\rceil`$ left singular directions of $`C_BD`$ as $`E_X^0`$, or the entire target if smaller. The squared operator norm on the remaining output is at most $`x^{-y-z-u}`$. By (11) and $`C_BV_i=\langle B_i,B_c\rangle A_i`$, division by the inner product gives $`\operatorname{dist}(A_i,E_X^0)^2\ll x^{-y-u}`$ on $`G`$. Similarly $`C_AD`$ gives $`E_Y^0`$ with error $`\ll x^{-z-u}`$ in squared norm.

### 3.4 Multiplying the two errors

We construct spaces $`E_X^j,E_Y^j`$ for $`0\le j\le5`$, each of dimension at most $`f_j`$, where $`f_{j+1}=4f_j x^{\rho+2\theta}`$, so that on $`G`$

(13)

```math
\operatorname{dist}(A_i,E_X^j)^2\ll_j x^{-y-2^j u},\qquad \operatorname{dist}(B_i,E_Y^j)^2\ll_j x^{-z-2^j u}.
```

The base case has just been proved. Given the two spaces with projections $`P_X,P_Y`$, put $`J=I-(I-P_X)\otimes(I-P_Y)`$. As $`J\preceq P_X\otimes I+I\otimes P_Y`$,

```math
\operatorname{tr}(DJD)\le\operatorname{tr}(JD)\le2f_jx^{\rho+2\theta}.
```

The spectral subspace $`F`$ of $`DJD`$ for eigenvalues at least $`1/2`$ has dimension at most $`f_{j+1}`$. For $`i\in G`$,

(14)

```math
\begin{aligned} \operatorname{dist}(V_i,F)&\le2\|(I-DJD)V_i\| \le4x^{-20}+2\|(I-J)V_i\|,\\ \|(I-J)V_i\|&=\operatorname{dist}(A_i,E_X^j)\operatorname{dist}(B_i,E_Y^j). \end{aligned}
```

The first line uses $`I-DJD=(I-D)+D(I-J)+DJ(I-D)`$. For $`j<5`$ the squared distance to $`F`$ is $`O_j(x^{-y-z-2^{j+1}u})`$. Contract onto $`C_B F`$ and $`C_A F`$ and divide the approximations by the respective inner products from (12). These two image spaces prove the next case of (13).

Now $`2^5u=2+32\theta`$. Multiplying back by lengths at most $`x^{1+o(1)}`$ gives distance $`o(1)`$ from $`x_i`$ to $`E_X^5`$ uniformly on $`G`$. The dimension used is at most

```math
O(x^{6\rho+y+z+u+12\theta}) \ll |G|x^{6\rho+u+14\theta-t}.
```

Starting with all good columns, choose disjoint groups in succession using the same $`D`$, until at least $`x`$ indices are covered. There are still at least $`n/2`$ available just before each choice since $`t>0`$. The dimension used before the last group is at most $`O(x^{1+6\rho+u+14\theta-t})`$, and the last group costs at most $`O(x^{8\rho+u+24\theta})`$. In both parameter ranges

```math
t>7\rho+u+14\theta+\epsilon/4,\qquad 9\rho+u+24\theta+\epsilon/4<1.
```

Adding back the removed directions in the first factor, we obtain a space of dimension at most $`x^{r-\epsilon/4}`$ approximating at least $`x`$ original $`X_i`$ to distance $`o(1)`$ each. This contradicts (7) and proves Lemma 3.1.

### 3.5 Why the hypotheses hold for integer tables

Use two integer tables with columns indexed by the same set of distinct primes $`p\ge x^{1.9}`$. In either table assume that the entries are at most $`x^{1+o(1)}`$ in absolute value, the rank is at most $`x^{r+o(1)}`$, and the distinct integer row labels $`q\in Q`$ satisfy $`\log|Q|\ge x^{r-o(1)}`$ and $`|q|\le e^{Cx}`$ for some fixed $`C`$. Each entry is congruent to its label modulo the column prime. View each column in $`L^2(Q)`$ with uniform probability.

Two distinct rows agree on at most $`O_C(x/L)`$ columns, because those primes divide a nonzero label difference. On any $`M\ge x`$ columns their ordinary Euclidean distance is at least $`0.9\sqrt M`$. If (7) fails with $`c_\xi=10^{-4}`$, a best rank $`\lfloor x^{r-\xi}\rfloor`$ approximation has row errors below $`0.1\sqrt M`$ for at least half the rows, since the column norms use uniform probability. The approximating rows lie in a space of dimension at most $`x^{r-\xi}`$ and have lengths at most $`x^{1+o(1)}\sqrt M`$ on this half. A volume comparison covers their ball by balls of radius $`0.1\sqrt M`$ whose number has logarithm $`O(x^{r-\xi}L)=o(\log|Q|)`$. Two rows fall in the same ball after approximation, contradicting their separation. This also applies after subtracting a fixed reference label and its row. The two tables may have different label sets.

## 4 From labeled rows to short lattice multipliers

### 4.1 A covariance norm

Take any subtable of (4) with label set $`Q`$ satisfying $`\log|Q|\ge x^{r-o(1)}`$. Retain any required columns and write $`b(q)=(q,(z_p(q))_p)`$. Let $`d_1\le d+1`$ be the affine dimension of these points. Put

```math
\lambda=\min\left(\tfrac12,\frac{\log|Q|}{2d_1}\right) \ge x^{-o(1)}.
```

Choose a nonempty $`Q_1\subseteq Q`$ maximizing $`\log|Q_1|-\lambda\dim\operatorname{aff} b(Q_1)`$. Comparison with $`Q`$ gives $`\log|Q_1|\ge\frac12\log|Q|`$. Every affine slice of relative codimension $`j`$ in $`\operatorname{aff} b(Q_1)`$ has probability at most $`e^{-\lambda j}`$ under the uniform law on $`Q_1`$, by comparison with the intersection.

Fix $`q_0\in Q_1`$, and put

```math
\Gamma=\sum_{q\in Q_1}\mathbb{Z}(b(q)-b(q_0)),\qquad \Lambda=\operatorname{Hom}(\Gamma,\mathbb{Z}).
```

Give the real span of $`\Lambda`$ the Euclidean norm

```math
\|w\|^2=\operatorname{Var}_{q\in Q_1} w(b(q)-b(q_0)).
```

This is positive definite since the differences generate $`\Gamma`$. Write $`t,Z_p`$ for the coordinate functionals on label and entries. On every generator their difference takes a multiple of $`p`$, so

(15)

```math
t-Z_p\in p\Lambda .
```

We use the lattice generated by the actual differences throughout.

Call a lattice *weakly stable* if every nonzero sublattice has determinant at least one, in its own span. Multiplying the covariance norm by a factor in $`[1,x^{o(1)}]`$ makes $`\Lambda`$ weakly stable. We prove this assertion.

Let $`\delta`$ be the minimum of $`(\det U)^{1/j}`$ over nonzero sublattices $`U\subseteq\Lambda`$ of all ranks $`j`$. A minimizer exists by discreteness of the exterior power lattices. For a minimizing $`U`$, the lattice $`U/\delta`$ is weakly stable of determinant one. Its Euclidean dual $`\delta U^*`$ is also weakly stable. Indeed in a unimodular lattice the determinant of a primitive sublattice equals that of its annihilator in the dual. Extend a primitive basis and project the remaining basis vectors onto the orthogonal complement to see this identity. Passing from a sublattice to its saturation can only decrease its determinant.

Restrict the random difference $`b(q)-b(q_0)`$ to $`U`$ by evaluation to obtain $`Y\in U^*`$. Its covariance is the identity in the dual Euclidean structure, and every atom has probability at most $`e^{-\lambda j}`$ by the slice bound. Write $`\rho_v(\mathcal L)=\sum_{w\in\mathcal L}\exp(-\pi\|w\|^2/v^2)`$. For $`Z=\delta Y`$, Jensen's inequality and the fact that the translated Gaussian lattice sum is largest at zero give

```math
e^{-\pi j\delta^2/v^2} \le \mathbb{E} e^{-\pi\|Z-\mathbb{E} Z\|^2/v^2} \le e^{-\lambda j}\rho_v(\delta U^*).
```

The maximum property follows by Poisson summation, since all Fourier coefficients are nonnegative.

We use the reverse Minkowski theorem of Regev and Stephens-Davidowitz in the form [RR, Theorem 1]. For a weakly stable rank $`j`$ lattice and $`v^{-1}=C\log(2j)`$, the Gaussian sum is at most $`3/2`$ for a sufficiently large absolute $`C`$. Nonzero vectors have length at least one. Thus for

```math
v^{-2}=C^2\log^2(2j)+\pi^{-1}\log(4/\lambda)
```

the sum is at most $`1+\lambda/8`$. It follows that $`\pi j\delta^2/v^2\ge\lambda j-\log(1+\lambda/8)\ge7\lambda j/8`$. In particular $`\delta^2\gg\lambda v^2\ge x^{-o(1)}`$. We henceforth use the norm multiplied by $`c=\max(1,\delta^{-1})`$. In this norm the functional $`Z_p`$ is represented isometrically by the function $`c(z_p(q)-\mathbb{E} z_p)`$ in uniform $`L^2(Q_1)`$, and similarly for all the functionals.

### 4.2 Unbiased rounding

The following logarithmic-loss rounding argument uses the coupling of Letwin, Reis and Rothvoss [LRR, Section 4.3]. Their Theorem 1.6 gives a constant subgaussian parameter under the same stability hypothesis. Here we derive the estimate we need from the reverse Minkowski bound already used.

Let $`B=\Lambda^*`$, let $`d_2=\dim\Lambda`$, and identify the real space with its Euclidean dual. Put $`s=C\log(2d_2)`$. Poisson summation and the bound on $`\rho_{1/s}(\Lambda)`$ give

```math
\frac{s^{d_2}}{2\det B} \le\sum_{w\in B}e^{-\pi\|z+w\|^2/s^2} \le\frac{3s^{d_2}}{2\det B}\qquad(z\in B_{\mathbb{R}}).
```

Choose a uniform coset in $`B_{\mathbb{R}}/B`$ and lift it to a representative $`X`$ with conditional probability proportional to $`e^{-\pi\|X\|^2/s^2}`$. Its density is this weight divided by the product of $`\det B`$ and the weight sum in its coset. Thus the density is even and at most twice the normalized continuous Gaussian density. Given $`y\in B_{\mathbb{R}}`$, lift the coset of $`y+X`$ by the same rule to $`Z`$. Uniformity on the torus gives $`Z`$ the same marginal law as $`X`$. Consequently

```math
b=y+X-Z\in B,\qquad \mathbb{E} b=y,\qquad \Pr(|\langle b-y,u\rangle|>v)\le C_0 e^{-c_0 v^2/s^2}
```

for every unit vector $`u`$ and $`v>0`$, by a union bound for the two tails. The error has second moment matrix at most $`O(s^2)I`$. These estimates hold conditionally for each given center $`y`$.

### 4.3 Rank after a conditionally unbiased perturbation

The full-rank minor, left and right scaling, and fourth moment argument for random signs have a close precedent in Lakhani and Mukhopadhyay [LM, Section 3.1, Lemma 3.3, Claim 3.4 and Theorem 3.5]. They use four-wise independent signs to obtain a constant fraction of the maximum rank. For the lattice application we need a probability bound after rounding, when the coordinates of the rounded vector can be dependent. We prove the required estimate below by taking the mixed inner product of the original and rounded matrices. Only a second moment bound on the rounded vector is needed.

**Lemma 4.1.** Let $`T`$ be a linear map from a Euclidean space to real matrices of fixed shape, with $`m=\max_z\operatorname{rank} T(z)>0`$. In an orthonormal basis let $`g`$ have independent uniform signs. Suppose that $`b_*`$ is random with $`\mathbb{E}(b_*\mid g)=g`$ and $`\mathbb{E} b_*b_*^\top\preceq C I`$, $`C\ge1`$. Then

(16)

```math
\Pr\left\{\operatorname{rank} T(b_*)\ge\frac{m}{12C^2}\right\} \ge\frac1{12C^2}.
```

*Proof.* Restrict to an $`m`$ by $`m`$ minor that can be nonsingular, writing the resulting map as $`\sum_\nu z_\nu A_\nu`$. After invertible left and right transformations and a common rescaling, we may arrange

(17)

```math
\sum_\nu\|A_\nu\|_F^2=m,\qquad \left\|\sum_\nu A_\nu A_\nu^\top\right\|_{\mathrm{op}}\le2,\qquad \left\|\sum_\nu A_\nu^\top A_\nu\right\|_{\mathrm{op}}\le2 .
```

Indeed take the infimum $`J`$ of the sum of squared norms under determinant-one left and right transformations. A fixed nonsingular combination has invariant determinant, so Hadamard and Cauchy–Schwarz give $`J>0`$. Along a minimizing sequence, let $`G=\sum_\nu A_\nu A_\nu^\top`$ denote the current left Gram sum. It is positive definite. Further left multiplication by $`(\det G)^{1/(2m)}G^{-1/2}`$ gives

```math
J\le m(\det G)^{1/m}\le\operatorname{tr} G\longrightarrow J.
```

By compactness of the normalized eigenvalue vectors and equality in the arithmetic-geometric mean inequality, $`G/(\operatorname{tr} G/m)\to I`$. The same argument for the right Gram sum applies to the very same minimizing sequence. For the given dimension take a sufficiently late member and rescale to obtain (17). Only ranks are transferred back through these transformations.

For the transformed minor put $`X=\sum g_\nu A_\nu`$, $`Y=\sum (b_*)_\nu A_\nu`$. Then

(18)

```math
\mathbb{E}\langle X,Y\rangle_F=m,\qquad \mathbb{E}\|Y\|_F^2\le Cm,\qquad \mathbb{E}\operatorname{tr}((XX^\top)^2)\le6m .
```

The first identity follows by conditioning on $`g`$, and the second from the moment matrix bound. For the third, pair the four signs. Two pairings give the traces of the squares of the Gram sums in (17), each at most $`2m`$. For the crossed pairing use $`|\operatorname{tr}(B^2)|\le\|B\|_F^2`$ with $`B=A_\nu A_\mu^\top`$, and sum to bound the contribution by $`2m`$. The correction for four equal indices subtracts nonnegative terms.

Project $`X`$ onto the column space of $`Y`$ and apply Cauchy–Schwarz twice to get

```math
|\langle X,Y\rangle_F| \le\|Y\|_F\,(\operatorname{rank} Y)^{1/4}\operatorname{tr}((XX^\top)^2)^{1/4}.
```

Hölder with exponents $`2,4,4`$ gives $`m\le(Cm)^{1/2}(\mathbb{E}\operatorname{rank} Y)^{1/4}(6m)^{1/4}`$. Thus $`\mathbb{E}\operatorname{rank} Y\ge m/(6C^2)`$. Since $`\operatorname{rank} Y\le m`$, the probability of rank at least $`m/(12C^2)`$ is at least $`1/(12C^2)`$. The full matrix has rank at least that of the minor. ∎

### 4.4 Simultaneous size and rank control

Let the domain be $`(B_{\mathbb{R}})^k`$, with $`B^*=\Lambda`$ weakly stable and $`k,\dim B`$ polynomially bounded in $`x`$. Fix polynomially many test vectors $`Z_i\in\Lambda_{\mathbb{R}}`$ before drawing the signs. Round each component of the sign vector independently conditional on the signs, as above, to give $`b_1,\ldots,b_k\in B`$. The joint second moment bound is $`C=O(L^2)`$, by conditional centering and independence. Sign sums and the rounding error give subgaussian tails with parameter $`O(L\|Z_i\|)`$ for the pairings. Hence there is a choice with

(19)

```math
\operatorname{rank} T((b_j)_j)\ge m/L^{O(1)},\qquad |\langle b_j,Z_i\rangle|\le L^2\|Z_i\|\quad\text{for all }i,j .
```

Indeed the size bounds fail with probability at most a polynomial times $`O(e^{-c_1L^2})`$, while (16) gives inverse polylogarithmic probability. We may include the label functional among the tests.

## 5 Volume bounds from the congruences

### 5.1 Quadratic columns and two lattice constructions

Orthogonal sums of weakly stable lattices are weakly stable. For two summands, project any sublattice onto the first summand. The kernel lies in the second. Take a basis of the kernel and lifts of a basis of the image. Project the lifts orthogonally off the kernel span. The original volume is the kernel volume times that of these projected lifts. Projecting the latter further to the first summand gives the image basis and cannot increase volume. Thus the original volume is at least the product of the kernel and image volumes, using volume one in rank zero. Iterate this argument.

Only for Theorem 2 we also use the following fact. If $`\Lambda_1,\Lambda_2`$ are weakly stable, their integral tensor product with the Euclidean tensor norm is weakly stable. Indeed use the standard proper adelic curve of $`\mathbb{Q}`$, a countable field of characteristic zero, in Chen and Yuan [CY, Theorem 1.2 and Sections 2.3, 2.4, 2.6]. Take the rational spans with the given inner products at the real place and the lattice norms at each finite place. For a rational subspace use a basis of its saturated lattice. This extends to a lattice basis, so the determinant has local norm one at all finite places, while its real norm is the covolume. The maximal slope is therefore the maximum of $`-\log\det U/\operatorname{rank} U`$ over nonzero primitive sublattices. Weak stability is equivalent to nonpositive maximal slope. The tensor norms give the integral tensor lattice at finite places and the Hilbert–Schmidt norm at the real place. Additivity of maximal slopes yields the assertion even for different lattices, without assuming determinant one. We use this input in the two quadratic volume comparisons below. Both versions use (19) in the cubic comparison.

For a table as in Section 4, the rows formed by evaluating real linear functionals on the $`Z_p`$ span precisely the space $`V`$ of the integer rows minus a common reference row, with the label coordinate omitted. Indeed the differences generating $`\Gamma`$ span the real dual of the coordinate-functional space. This description continues to hold upon restriction to fewer columns without any change of lattice.

Consider the linear matrix family with columns

```math
Y_p=(\langle b_j,Z_p\rangle Z_p)_{j=1}^k .
```

Its maximum real rank is the maximum in (8) for the pair $`V,V`$. If $`\|Z_p\|\le x^{y+o(1)}`$, $`\|t\|\le e^{3x}`$, and $`k=\lceil x^{\rho+\epsilon}\rceil`$, use (19) with the $`Z_p,t`$ as tests. The resulting integral directions give $`Y_p\in\Lambda^{\oplus k}`$ and $`Y_*=(\langle b_j,t\rangle t)_j`$ with

```math
Y_p-Y_*\in p\Lambda^{\oplus k},\qquad \|Y_*\|\le e^{7x},\qquad \|Y_p\|\le x^{2y+(\rho+\epsilon)/2+o(1)}.
```

The congruence follows by using (15) in both factors.

Start an independent list with $`Y_*`$ if nonzero, otherwise with the empty list. Extend it maximally by $`j`$ of the $`Y_p`$. Subtract $`Y_*`$ from each added column and divide it by its prime. The resulting independent lattice vectors span a parallelepiped of volume at least one. Comparing with the original norms gives

```math
P^j\le e^{7x} x^{(2y+(\rho+\epsilon)/2+o(1))j}.
```

If $`2y+\rho/2<a`$, a sufficiently small fixed $`0<\epsilon\le\theta`$ therefore gives $`j\ll x/L`$. By (19) the maximal real rank is at most $`x^{1+o(1)}`$, contradicting (8) whenever its hypotheses hold.

### 5.2 The range of dimensions

Apply the covariance construction to the full table (4). Fix the resulting $`Q_1,\Lambda,t,Z_p`$ and norm multiplier $`c`$. We have $`\|Z_p\|\le x^{r+o(1)}`$, $`\|t\|\le e^{3x}`$. The first parameter range of Lemma 3.1 applies by Section 3.5, because $`\rho\le\sigma<0.068`$ and $`N\ge x^{1.6}`$ eventually. For the direct sum version the preceding comparison with $`y=r`$ gives $`2r+\rho/2\ge a`$.

For the tensor product version take $`Z_p\otimes Z_p`$ and $`t\otimes t`$ in $`\Lambda\otimes\Lambda`$. They are congruent modulo $`p`$, and this lattice is weakly stable by [CY]. If $`2r<a`$, the same volume comparison bounds the rank by $`O(x/L)`$. Contracting simultaneously against $`\lceil x^{\rho+\theta}\rceil`$ real directions in the second factor gives a linear image of these columns, contradicting (8) with $`\epsilon=\theta`$. Thus $`2r\ge a`$.

In summary, put $`\tau=1/16+7\rho+50\theta`$ and use the applicable line of

(20)

| Version | Range | $`g`$ |
|---|---:|---:|
| Direct sum | $`0\le\rho\le2\sigma/3`$ | $`r-a/2+\rho/4=\sigma/2-3\rho/4`$ |
| Tensor product | $`0\le\rho\le\sigma/2`$ | $`r-a/2=\sigma/2-\rho .`$ |

In either case $`0\le g\le0.03375`$ and $`\rho<0.036`$. The second range of Lemma 3.1 is now available on any half of a set of size at least $`x^{1+\tau}`$, since its exponent is $`1+\tau-10\theta`$.

### 5.3 A local quadratic approximation bound

Fix $`0<\theta_1\le\theta`$, keeping $`\tau`$ as above. On any set $`I`$ of $`M\ge x^{1+\tau}`$ columns let $`P'`$ be any common orthogonal projection on $`\Lambda_{\mathbb{R}}`$ with

```math
l L=o(\log|Q_1|),\qquad l=\operatorname{rank}(I_{\rm id}-P'),
```

where $`I_{\rm id}`$ is the identity. For $`k'=\lfloor x^{1+\theta_1/4}\rfloor`$ we claim

(21)

```math
\mathcal{E}_{k'}\left(((P'Z_i)^{\otimes2})_{i\in I}\right) \ge M x^{4r-4g-10\theta_1}.
```

Here and below $`i`$ may denote a column, with prime $`p_i`$.

**Restoring integral coordinates.** Suppose $`B_i`$ span a space of dimension at most $`k'`$ and approximate these quadratic columns with smaller total squared error. We may keep them in the ambient tensor space by orthogonal projection. View $`Z_i=c(z_i-\mathbb{E} z_i)`$ in uniform $`L^2(Q_1)`$. On $`Q_1^2`$ write

```math
L_i=Z_i-P'Z_i,\qquad E_i(q,q')=(P'Z_i)(q)(P'Z_i)(q')-B_i(q,q').
```

By $`\sum_i\|L_i\|^2\le M x^{2r+o(1)}`$ and Markov's inequality, at least half the labels have $`(L_i(q))_{i\in I}`$ in the ball of radius $`x^5`$. These vectors span a space of dimension at most $`l`$. Partition the retained labels into bins of diameter at most $`x^{-20}`$ in that space. A ball covering needs at most $`\exp(O(lL))=|Q_1|^{o(1)}`$ bins.

Inside each bin, as long as its remaining label set $`T`$ has at least $`|Q_1|^{1/2}`$ elements, apply the maximization at the start of Section 4 to $`T`$ and the original integer rows on $`I`$, including the label coordinate. Remove the resulting block $`Q_\nu`$ and repeat. Each block has at least $`|Q_1|^{1/4}`$ elements. The affine dimension is at most $`d+1`$, so every maximization uses a penalty at least $`\min(1/2,\log|Q_1|/(4(d+1)))\ge x^{-o(1)}`$. The resulting norm multipliers $`c_\nu`$ are therefore uniformly $`x^{o(1)}`$. The uncovered remainder within these bins has size at most $`|Q_1|^{1/2+o(1)}`$, and the blocks cover at least a third of $`Q_1`$.

Choose two blocks $`Q_\nu,Q_\mu`$ independently with probabilities proportional to their sizes. They may coincide. Averaging the uniform product laws gives the uniform law on the square of the covered union. Thus some pair satisfies

(22)

```math
\sum_{i\in I}\|E_i\|_{L^2(Q_\nu\times Q_\mu)}^2 \le 9 M x^{4r-4g-10\theta_1}.
```

This is a bound on a product of two selected blocks. There is no need for a bound on the square of an individual bin.

For $`j=\nu,\mu`$, restrict functions to $`Q_j`$, subtract the block mean, project orthogonally onto the real span of the centered functions from the block lattice, and multiply by $`c_j/c`$. This linear map takes $`Z_i`$ to $`Z_i^{(j)}`$ in the new weakly stable lattice $`\Lambda_j`$. It takes $`L_i`$ to a vector of norm at most $`x^{-20+o(1)}`$ by the bin diameter. Also $`\|Z_i^{(j)}\|\le x^{r+o(1)}`$ by the original entry bound. Applying these two maps to the respective factors of $`B_i`$ gives columns $`\widetilde B_i`$ of rank at most $`k'`$. The restrictions have already been accounted for in (22). Centering and projection are contractions and the two scale factors cost only $`x^{o(1)}`$. Adding back the missing factors from $`L_i`$ contributes at most $`x^{-18}`$ in norm per column, by expanding the product. Hence, by Markov's inequality, at least $`M/2`$ columns satisfy

(23)

```math
\|Z_i^{(\nu)}\otimes Z_i^{(\mu)}-\widetilde B_i\|_F \le x^{2r-2g-4\theta_1}.
```

Here the two lattices are kept fixed after restriction to the successful columns. In each block subtract one fixed label and its integer row. Section 3.5 applies to this pair of tables. In particular the two real dual spaces generate the respective row spaces on the successful columns.

**A second volume comparison.** In the direct sum case contract the second factor of the true columns in (23) against $`k=\lceil x^{\rho+\theta_1}\rceil`$ directions and stack the results. The maximum real rank $`m`$ exceeds $`x^{1+\theta_1/2}`$ by (8). Before choosing the integral directions in (19), include as tests the second label functional, the second column functionals, and every row of every fixed tensor error in (23), expressed in an orthonormal basis of the first factor. There are polynomially many such tests. Thus we get columns $`Y_i\in\Lambda_\nu^{\oplus k}`$ of rank at least $`m/L^{O(1)}`$, and contraction increases each error norm by at most $`\sqrt k L^2`$, by summing the squared row estimates. Since $`2r-2g+\rho/2=a`$, the new errors have norms at most $`x^{a-3\theta_1}`$ for sufficiently large $`x`$.

In the tensor product case let $`Y_i=Z_i^{(\nu)}\otimes Z_i^{(\mu)}`$ in the weakly stable lattice $`\Lambda_\nu\otimes\Lambda_\mu`$. This is the second use of [CY], now for possibly different lattices. The true rank dominates every contraction rank, and thus exceeds $`x^{1+\theta_1/2}`$. Since $`2r-2g=a`$, the errors satisfy the same bound.

In both cases the $`Y_i`$ have norms at most $`x^4`$ and are congruent modulo $`p_i`$ in their common lattice to $`Y_*`$, obtained by applying the same operations to the two label functionals. Their norms before these operations are at most $`e^{3x}`$, so $`\|Y_*\|\le e^{8x}`$. Starting with $`Y_*`$ if nonzero, add $`j`$ independent columns maximally as before. The lower volume bound is $`P^j`$. Expand their exterior product using the approximations and the errors. Every term with more than $`k'`$ approximate factors vanishes, and each approximate factor has norm at most $`2x^4`$. This gives

```math
P^j\le e^{8x}\,2^j(2x^4)^{k'}x^{(a-3\theta_1)j}.
```

As $`P=x^{a+o(1)}`$, it follows that $`j\ll_{\theta_1}x/L+k'`$. This contradicts the lower bound on the rank, which is at most $`j+1`$. This proves (21).

### 5.4 A consequence for linear approximation

For fixed $`\epsilon_1>0`$ and every subspace $`F`$ we obtain

(24)

```math
\#\{p:\operatorname{dist}(Z_p,F)\le x^{r-g-\epsilon_1}\} <x^{1+\tau}\qquad(\dim F\le x^{r-\epsilon_1}).
```

Otherwise project the indicated columns onto $`F^\perp`$. The codimension times $`L`$ is $`o(\log |Q_1|)`$. Choose $`0<\theta_1\le\theta`$ with $`10\theta_1<4\epsilon_1`$. The zero approximation has total squared error at most $`M x^{4r-4g-4\epsilon_1}`$, contradicting (21).

### 5.5 Three groups of linear forms

On the original global lattice take three arbitrary real linear maps with $`s=\lceil x^\beta\rceil`$ output coordinates each, for a fixed $`\beta\ge0`$. Write their values on $`Z_i`$ as $`u_i',v_i',w_i'`$. If $`3r+(1+\beta)/2<2a`$, then

(25)

```math
\operatorname{rank}(u_i'\otimes v_i'\otimes w_i')_i \le x^{1+\beta+o(1)} .
```

This holds on every column subset. With two groups fixed, the matrix depends linearly on the remaining group. Apply (19) successively, testing all $`Z_i`$ and $`t`$. At each step the maximum rank is at least the rank just attained, so the total rank loss is at most a power of $`L`$.

If (25) fails, pass to a subsequence of real ranks above $`x^{1+\beta+2\epsilon}`$, with fixed $`\epsilon>0`$ small enough that $`3r+(1+\beta+\epsilon)/2<2a`$. After rounding we can select $`l=\lceil x^{1+\beta+\epsilon}\rceil`$ independent cubic monomial rows. Denote the concatenated integral evaluations of the three groups by $`y_i\in\mathbb{Z}^{3s}`$, and their values at the label functional by $`z`$. By (15), $`y_i\equiv z\pmod{p_i}`$ coordinatewise, with $`\max_j |z_j|\le e^{4x}`$. Let $`F(y)`$ list one, all linear coordinates and just the $`l`$ selected cubic monomials. Then

```math
\|F(y_i)\|\le x^{3r+(1+\beta+\epsilon)/2+o(1)} .
```

Start with $`F(z)`$ and all $`3s`$ first derivatives at $`z`$, which are independent on the constant and linear coordinates. Extend maximally with $`j`$ rows $`F(y_i)`$, so $`j\ge l-3s-1`$. In a nonsingular full-row-rank minor, subtract from each added row the first-order Taylor polynomial at $`z`$. This preserves the determinant and leaves entries divisible by $`p_i^2`$, since every remaining term contains at least two factors from $`y_i-z`$. The determinant is at least $`P^{2j}`$ in absolute value. The first $`1+3s`$ rows have norms at most $`e^{14x}`$. Hadamard's inequality on the original rows and the strict exponent gap imply $`j\ll (1+3s)x/L`$, a contradiction. This proves (25).

## 6 Normalization with a linear approximation bound

By a diagonal choice we may use (24) with $`\epsilon_1=\zeta\to0`$ so slowly that $`\zeta\ge L^{-1/2}`$. We may also arrange that the exponent errors in the upper bound on $`\|Z_i\|`$ and the lower bound on $`\log |Q_1|`$ are at most $`\zeta`$ in absolute value. To see this, take thresholds successively for each fixed $`1/j`$ in (24), also imposing the other bounds before decreasing $`\zeta`$.

Starting from the columns $`Z_i`$, denote current projections by $`w_i`$ and put $`\mu=x^{-100}`$. While

```math
\left\|\sum_i\frac{w_i w_i^\top}{\mu+\|w_i\|^2}\right\|_{\mathrm{op}} >N x^{-r+4\zeta},
```

remove a largest eigenvector by orthogonal projection. The sum of $`\log(1+\|w_i\|^2/\mu)`$ drops by at least $`N x^{-r+4\zeta}`$ at each step, as in Section 3. Thus the final projection $`P_0`$ removes at most $`O(Lx^{r-4\zeta})\le x^{r-3\zeta}`$ dimensions. By (24) fewer than $`x^{1+\tau}`$ columns have remaining length below $`x^{r-g-\zeta}`$. Discard them and write $`n`$ for the number retained. Since $`a>1+\tau`$, with $`d_i=\|P_0Z_i\|`$ and $`u_i=P_0 Z_i/d_i`$ we have

(26)

```math
\begin{gathered} n=x^{a+o(1)},\qquad x^{r-g-o(1)}\le d_i\le x^{r+o(1)},\qquad \|u_i\|=1,\\ \left\|\sum_i u_i u_i^\top\right\|_{\mathrm{op}}\le n x^{-r+o(1)} . \end{gathered}
```

The last bound uses $`\mu=o(d_i^2)`$ and the stopping rule. For every fixed $`\epsilon>0`$,

(27)

```math
\#\{i:\operatorname{dist}(u_i,F)\le x^{-g-\epsilon}\}<x^{1+\tau} \quad(\dim F\le x^{r-\epsilon}).
```

Indeed multiply back by $`d_i`$ and add the removed space to $`F`$. For large $`x`$ the enlarged dimension is at most $`x^{r-\zeta}`$ and the resulting distances are at most $`x^{r-g-\zeta}`$. Apply (24). Also (25) holds for the $`u_i`$ in place of the $`Z_i`$, by composing the three maps with $`P_0`$ and rescaling each product column by $`d_i^{-3}`$.

One further consequence of our choice of $`\zeta`$ is

```math
(\operatorname{rank}(1-P_0)+x^{0.8})L=o(\log|Q_1|).
```

Indeed the logarithm on the right is at least $`x^{r-\zeta}`$, $`r>0.96`$, and $`x^\zeta`$ dominates every fixed power of $`L`$. For the rest of the proof put

```math
\beta=\tfrac12+5\theta,\qquad s=\lceil x^\beta\rceil,\qquad B_0=1+\tau+8\theta .
```

## 7 Independent Gaussian maps on the tensor factors

### 7.1 Preserving a singular value tail

Let the number of factors be $`d_0=2`$ or $`3`$. On each factor take an independent matrix $`R_j`$ with $`s`$ rows and independent $`N(0,1/s)`$ entries, and set $`R=\bigotimes_j R_j`$. For a positive semidefinite operator $`C`$ on the tensor product let $`\operatorname{Tr}_J C`$ denote the partial trace over the factors indexed by $`J`$. It sums diagonal blocks in orthonormal bases of those factors, preserving the positive semidefinite order and the trace. For $`J=\varnothing`$ it leaves $`C`$ unchanged, and tracing over all factors gives a scalar.

Write $`T'=\operatorname{tr} C`$ and $`D=RCR^\top`$. Then

(28)

```math
\begin{gathered} \mathbb{E}\operatorname{tr} D=T',\qquad \operatorname{Var}(\operatorname{tr} D)\ll (T')^2/s,\\ \mathbb{E}\operatorname{tr}(D^2)\ll \sum_{J\subseteq\{1,\ldots,d_0\}}s^{-|J|}\|\operatorname{Tr}_J C\|_F^2 . \end{gathered}
```

For one factor, write $`C`$ in blocks $`C_{ab}`$ indexed by that factor. Using $`R_1`$ on this factor gives block $`\sum_{a,b}(R_1)_{ia}(R_1)_{jb}C_{ab}`$ at $`i,j`$. The trace is the sum over rows of Gaussian quadratic forms with positive semidefinite matrix $`(\operatorname{tr} C_{ab})_{ab}`$ of trace $`T'`$. Thus its mean is $`T'`$ and its variance is at most $`2(T')^2/s`$. In the expected squared Frobenius norm the terms with $`i\ne j`$ sum to $`(1-1/s)\|C\|_F^2`$. For $`i=j`$ the three Gaussian pairings give in total at most

```math
s^{-1}\left(2\|C\|_F^2+ \left\|\sum_a C_{aa}\right\|_F^2\right),
```

using Cauchy–Schwarz for the pairing interchanging $`a,b`$. Iterate conditional expectations. Partial traces over untouched factors commute with the preceding maps, giving the subset sum. The total trace has second moment at most $`(1+2/s)^{d_0}(T')^2`$, proving (28).

**Lemma 7.1.** For a column matrix $`X`$ in the tensor product suppose $`s\to\infty`$, $`k=o(k')`$, $`k=o(s^{d_0})`$, and $`T=\mathcal{E}_{k'}(X)>0`$. Assume for every nonempty proper subset $`J`$ of the factors that

```math
k s^{-|J|}\|\operatorname{Tr}_J(XX^\top)\|_F^2=o(T^2).
```

Then with probability $`1-o(1)`$,

(29)

```math
\mathcal{E}_k(RX)\ge T/2.
```

*Proof.* Cap each eigenvalue of $`XX^\top`$ at $`T/k'`$ to obtain $`C`$. If at least $`k'`$ eigenvalues are capped, the new trace is at least $`T`$. Otherwise the original tail survives. In both cases $`T'=\operatorname{tr} C\ge T`$ and $`\|C\|_F^2\le (T')^2/k'`$. For the nonempty proper subsets the partial traces only decrease in positive semidefinite order and therefore in Frobenius norm. Equation (28) gives $`k\mathbb{E}\operatorname{tr}(D^2)=o((T')^2)`$, including the empty and full subsets. With probability $`1-o(1)`$ we have $`\operatorname{tr} D=(1+o(1))T'`$ and the largest $`k`$ eigenvalues sum to at most $`\sqrt{k\operatorname{tr}(D^2)}=o(T')`$. Since $`D\preceq(RX)(RX)^\top`$, eigenvalue monotonicity proves the claim. ∎

With $`s=\lceil x^\beta\rceil`$, for any polynomial number of prescribed unit vectors we may also require that their images under each applicable map have norm at most two. This holds with probability $`1-o(1)`$ by the exponential moment bound for $`\chi_s^2/s`$ and a union bound.

### 7.2 One pair of maps for a family of batches

Take any fixed batch $`I`$ of size $`M\ge x^{B_0}`$ among the columns of (26). Within the image of $`P_0`$ remove the top $`\lfloor x^{0.8}\rfloor`$ eigenvectors of $`\sum_{i\in I}u_i u_i^\top`$. Denote by $`P_I`$ the projection onto the remaining subspace, acting on the whole original space. Then

```math
\left\|\sum_{i\in I}P_Iu_i(P_Iu_i)^\top\right\|_{\mathrm{op}} \le M x^{-0.8},
```

by the trace bound. Section 6 permits $`P'=P_I`$ in (21). Use $`\theta_1=\theta`$. Since $`P_Iu_i=P_I Z_i/d_i`$ and $`d_i\le x^{r+o(1)}`$, we obtain

```math
\mathcal{E}_{\lfloor x^{1+\theta/4}\rfloor} \left(((P_Iu_i)^{\otimes2})_{i\in I}\right) \ge M x^{-4g-11\theta}.
```

Indeed squared distances to any fixed subspace are divided by $`d_i^4`$. Each one-factor partial trace of the covariance of these quadratic columns is the moment matrix above with extra weights $`\|P_Iu_i\|^2\le1`$. Its squared Frobenius norm is at most $`M^2 x^{-0.8}`$, by bounding the trace and largest eigenvalue. Lemma 7.1 with $`k=\lfloor x^{1+\theta/8}\rfloor`$ applies since

```math
1+\theta/8-\beta-0.8+8g+22\theta<0,\qquad 1+\theta/8<2\beta .
```

Here $`8g\le0.27`$. We get a lower bound $`M x^{-4g-11\theta}/2`$ for the resulting squared tail at $`k`$.

The projections $`P_I`$ depend on the batch. To remove them put $`O_\pm=P_I\pm(1-P_I)`$, both orthogonal. The columns $`R_1P_Iu_i\otimes R_2P_Iu_i`$ are the average of the four matrices with columns $`R_1O_\pm u_i\otimes R_2O_\pm u_i`$, using the two signs independently. If all four could be approximated at rank $`\lfloor k/4\rfloor`$ to a given Frobenius error, their average could be approximated at rank $`k`$ to that error. Thus with probability $`1-o(1)`$ at least one sign pair retains the lower bound at rank $`\lfloor k/4\rfloor`$. They have identical marginal laws by orthogonal invariance. The pair with no reflection succeeds with probability at least $`1/4-o(1)`$.

It follows that for any nonempty finite family of batches prescribed before choosing the maps, each of size at least $`x^{B_0}`$, there is a single pair $`R_1,R_2`$ such that all $`f_i=R_1u_i\otimes R_2u_i`$ have norm at most four, and at least one fifth of the batches satisfy

(30)

```math
\mathcal{E}_{\lfloor x^{1+\theta/8}/5\rfloor}((f_i)_{i\in I}) \ge |I|x^{-4g-12\theta}.
```

Indeed take the expectation of the fraction of successful batches times the indicator of the simultaneous norm bound. The probability estimates are uniform in the batch by (21) and the bounds on the projection ranks.

## 8 The rank forced by cubic tensors

### 8.1 Large inner products in arbitrary directions

Set

```math
\begin{aligned} q_*&=\tfrac12+\tau+\rho+4g+30\theta,& d_*&=a-\tfrac32-10\theta,\\ v&=4g+15\theta,& \kappa&=\beta+\rho+5\theta,\\ b_0&=\tfrac15-g,&D_0&=d_*+b_0,\qquad Y=\tfrac12-\rho-4g-22\theta . \end{aligned}
```

All strict parameter comparisons used below are checked together in Section 8.5. In the image of $`P_0`$ consider orthogonal families of unit vectors $`h`$ each satisfying

```math
\sum_{i:\,|\langle u_i,h\rangle|^2\ge x^{-Y}} |\langle u_i,h\rangle|^2\ge x^{q_*}.
```

If there are $`\lceil x^{r-\theta}\rceil`$ such vectors, take this many as centers, with coefficients $`b_{ih}=\langle u_i,h\rangle`$. Bessel's inequality gives $`\sum_h |b_{ih}|^2\le1`$. For each center, some dyadic interval for the squared coefficients above the cutoff contributes at least $`x^{q_*-o(1)}`$. By the pigeonhole principle $`x^{r-\theta-o(1)}`$ centers use a common interval $`[w,2w)`$, $`w\ge x^{-Y}/2`$. Give each of these centers the same number $`M_c\ge x^{q_*-o(1)}/w`$ of good points in this interval by trimming the lists. Retain all coefficients even when a point is removed from a list.

Select the centers independently with probability $`\pi=w x^{-v}`$. Conditional on one good center being selected for a point, the expected sum of squared coefficients at other selected centers is at most $`w x^{-v}`$. Allow at most $`w x^{-v+\theta}`$ for that sum. By (5) there is a choice assigning

```math
m_0\ge x^{r-\theta-o(1)}M_c w x^{-v} \ge x^{r-\theta+q_*-v-o(1)}
```

points. We have $`r-\theta-Y-v-\beta=\theta`$, so $`M_c=o(m_0/s)`$. Split the selected centers into $`s`$ balanced batches. Since $`r-\theta+q_*-v-\beta=B_0+\theta`$, each batch of assigned points has size at least $`x^{B_0}`$. Now choose $`f_i`$ by (30) and restrict to the successful batches.

For signs on the selected centers put $`g_j(i)=\sum_{h\in C_j}\xi_h b_{ih}`$ and write $`h_i`$ for the center assigned to point $`i`$. By the sign calculation of Section 2, some signs make the total squared error of the columns

```math
\frac{g(i)\otimes f_i}{\xi_{h_i} b_{i h_i}} \quad\text{relative to}\quad e_{j(i)}\otimes f_i
```

at most $`16m_0x^{-v+\theta}=o(m_0x^{-4g-12\theta})`$. The successful batches contain a fixed positive fraction of the points. By (6) and (30) the rank is $`\gg s x^{1+\theta/8}`$. But the $`g_j(i)`$ are common linear forms evaluated on $`u_i`$, and $`f_i`$ uses two more groups of $`s`$ linear forms. Equation (25) gives rank at most $`x^{1+\beta+o(1)}`$, a contradiction.

Take a maximal such orthogonal family and let $`U`$ be its span. Then $`\dim U<x^{r-\theta}`$, and (26) gives $`\sum_i\|\Pi_U u_i\|^2\le n x^{-\theta+o(1)}`$. Discard the $`o(n)`$ points with $`\|\Pi_Uu_i\|\ge1/2`$. Project the others onto $`U^\perp`$ and renormalize them to unit length, again denoting them by $`u_i`$. The projection leaves length greater than $`1/2`$, so the moment bound in (26) persists. For (27), an approximating space for the new vectors could be enlarged by $`U`$ to approximate the old vectors. Use $`\min(\epsilon,\theta)/2`$ as the old exponent margin. Equation (25) persists by composition and nonzero column scaling. We have finished using (30).

By maximality, for every unit $`h`$ in the new space,

```math
\sum_{i:\,|\langle u_i,h\rangle|^2\ge4x^{-Y}} |\langle u_i,h\rangle|^2\le4x^{q_*}.
```

Indeed each term meeting this cutoff met the original one, and normalization increased it by at most four. Consequently for *every* set $`G`$ of indices,

(30a)

```math
\left\|\sum_{i\in G}u_i u_i^\top\right\|_{\mathrm{op}} \le 4x^{q_*}+4|G|x^{-Y}.
```

This holds before the neighborhoods used later are specified.

### 8.2 Controlling the row moments

Put $`a_{il}=|\langle u_i,u_l\rangle|^2`$, so $`0\le a_{il}\le1`$, $`a_{ii}=1`$ and $`\sum_l a_{il}\le x^{a-r+o(1)}`$ by (26). Discarding a further $`o(n)`$ points, and writing $`n`$ for the number left, we may arrange along a subsequence that

(31)

```math
\sum_{i,l} a_{il}^2=n x^{D_2+o(1)},\qquad \max_i\sum_l a_{il}^2\le x^{D_2+o(1)}
```

for some $`D_2\ge0`$. Indeed put $`\zeta=L^{-1/2}`$. At each step remove the rows whose sum of squares exceeds the current average by a factor $`x^\zeta`$, and also the corresponding columns. The removed fraction is at most $`x^{-\zeta}`$. Stop if the average has decreased by a factor of at most $`x^\zeta`$, including the case of an increase. It lies between one and the original $`n`$, so there are $`O(1/\zeta)`$ steps. At stopping, the maximum is at most $`x^{2\zeta}`$ times the new average. Pass to a subsequence on which the exponent of the average converges.

Let $`c_i=u_i^{\otimes2}`$, $`\mathcal{C}=(c_i)_i`$, $`H=\mathcal{C}\mathcal{C}^\top`$ and $`A=\mathcal{C}^\top\mathcal{C}=(a_{il})_{il}`$. Set $`X_i=c_i\otimes u_i`$, $`X=(X_i)_i`$. Then $`\operatorname{tr} H=n`$ and $`\operatorname{tr}(H^2)=n x^{D_2+o(1)}`$. Put

(32)

```math
\begin{gathered} k'=\lfloor x^{1+\beta+2\theta}\rfloor,\qquad B=a-1-\kappa-\tau-6\theta,\\ \Delta(h)=(a-1-h)/2-2g-20\theta . \end{gathered}
```

### 8.3 A lower bound for the cubic tail

The precision required depends on the moment in (31). Let

(33)

```math
A_*= \begin{cases} b_0/2+2g+15\theta,&D_2<D_0,\\ \Delta(D_2)+2g+15\theta,&D_2\ge D_0 . \end{cases}
```

In the second case the first paragraph of Section 8.3.4 will show $`D_2\le q_*`$ using only (26), (30a), (31) and the parameter inequalities. In particular $`\Delta(D_2)\ge\Delta(q_*)>0`$. We claim

(34)

```math
\mathcal{E}_{k'}(X)\ge n x^{-A_*}.
```

Suppose to the contrary that columns $`B_i`$ of rank at most $`k'`$ give errors $`R_i=X_i-B_i`$ with $`\sum_i\|R_i\|^2<n x^{-A_*}`$.

#### 8.3.1 The block comparison

We aim to assign $`m_0\ge x^{1+\kappa+\tau+\theta}`$ successful points to centers, with each load $`o(m_0 x^{-\kappa})`$. Split the centers into $`\lfloor x^\kappa\rfloor`$ balanced batches. Each batch of points has size at least $`x^{1+\tau+\theta/2}`$. Our ideal columns will be $`v_i\otimes u_i`$, with $`v_i`$ a unit vector supported in a summand specific to the assigned center. The $`v_i`$ at the same center need not agree.

On a batch $`I`$, (27) with $`\epsilon=\theta/2`$ gives

```math
\mathcal{E}_{\lfloor x^{r-\theta}\rfloor}((u_i)_{i\in I}) \ge |I|(1-x^{-\theta/2})x^{-2g-\theta}.
```

Tensoring with the $`v_i`$ cannot decrease this tail. Indeed the Gram matrix $`G`$ changes to $`C\circ G`$, entrywise multiplication by the correlation matrix $`C=(\langle v_i,v_j\rangle)_{ij}`$. This map is a sum of congruences by real diagonal matrices, one per coordinate of the $`v_i`$. It is self-adjoint for the trace pairing, positive, unital and trace preserving. Hence a rank $`k`$ orthogonal projection maps to a positive contraction of trace $`k`$. The variational principle for the first $`k`$ eigenvalues shows that their sum cannot increase, proving the assertion.

The batches are orthogonal. By (6), a matrix agreeing with the ideal columns to total squared error $`o(m_0 x^{-2g-\theta})`$ has rank

```math
\gg x^{\kappa+r-\theta}=x^{1+\beta+4\theta}.
```

In each case we will produce this matrix from the corresponding $`B_i`$ by one common linear map and individual nonzero column scalings. Its rank is at most $`k'`$, giving the contradiction.

#### 8.3.2 A criterion for contraction on a spectral subspace

For a spectral projection $`P_2`$ of $`H`$, put $`A'_{il}=\langle c_i,P_2c_l\rangle`$. Suppose that for some $`U,\lambda\ge0`$,

```math
\max_i\sum_l |A'_{il}|^2\le x^{U+o(1)},\qquad P_2HP_2\preceq x^{U+\lambda+\theta} I .
```

Suppose there are $`n x^{F+o(1)}`$ good ordered pairs $`(i,l)`$, all satisfying

```math
|A'_{il}|\ge w/2,\qquad 0<w=x^{-y+o(1)}\le1,
```

with at most $`x^{J+o(1)}`$ good points $`i`$ per center $`l`$. The row bound gives $`\ell:=U-F+2y\ge0`$. We will obtain the contradiction of Section 8.3.1 provided

(34a)

```math
\begin{gathered} \ell+2g<B,\qquad J+\ell<a-\kappa-2g-5\theta,\\ \ell+\lambda+2g+15\theta\le A_* . \end{gathered}
```

Select each center independently with probability $`\pi=w^2x^{-U-2g-4\theta}`$. Conditional on one good center being selected for point $`i`$, the expected sum of the $`|A'_{il}|^2`$ at the other selected centers is at most $`w^2x^{-2g-4\theta+o(1)}`$. Count a success when a good center is selected and this sum is at most $`w^2x^{-2g-3\theta}`$. The selected good center is then unique. By (5) the expected number of successes is at least

```math
x^{a+F-2y-U-2g-4\theta-o(1)} =x^{a-\ell-2g-4\theta-o(1)} .
```

Regard $`R_i`$ as a matrix mapping the first two tensor factors to the third, with Frobenius norm equal to the original tensor norm. With $`\mathcal S`$ the random set of selected centers,

```math
\mathbb{E}\sum_i\sum_{l\in\mathcal S}\|R_i P_2c_l\|^2 \le\pi x^{U+\lambda+\theta}\sum_i\|R_i\|^2 \le n w^2 x^{\lambda-2g-3\theta-A_*},
```

where $`i`$ ranges over all points. Indeed, the sum over all $`l`$ is $`\operatorname{tr}(R_i P_2 H P_2 R_i^\top)`$. Subtract $`x^{2g+2\theta}/w^2`$ times the error sum from the number of successes. The expected loss is at most $`n x^{\lambda-\theta-A_*}`$, which by (34a) is at most $`x^{-12\theta+o(1)}`$ times the expected number of successes. Some choice therefore gives

```math
m_0\ge x^{a-\ell-2g-5\theta},\qquad \sum_i\sum_{l\in\mathcal S}\|R_i P_2c_l\|^2 \le m_0w^2 x^{-2g-2\theta}.
```

By (32) and (34a), both the total count and the maximum load meet the requirements of Section 8.3.1.

For each successful $`i`$, write $`l_i`$ for its selected good center. Use the column

```math
(B_i P_2c_l)_{l\in\mathcal S}/A'_{i l_i},
```

retaining a separate orthogonal summand for each center. The true contraction at $`l`$ equals $`A'_{il}u_i`$. Dividing by the signed coefficient at $`l_i`$ and comparing with the ideal column having $`u_i`$ in that summand alone gives total squared error at most

```math
8m_0(x^{-2g-3\theta}+x^{-2g-2\theta}).
```

This completes the proof of the criterion.

#### 8.3.3 Small moment. Two traces on the same spectral subspace

Assume $`D_2<D_0`$. Partition the nonzero eigenvalues of $`H`$ dyadically, dropping those below $`x^{-1}`$. These have total trace at most $`n/x`$ since $`\operatorname{rank} H\le n`$. Of the remaining $`O(L)`$ intervals take one contributing most to the trace. Write $`P_2`$ for its spectral projection and pass to a subsequence on which the eigenvalues in this interval are $`x^{h+o(1)}`$. Here $`h`$ is a local spectral exponent, independent of the notation $`x/L`$ in Section 1. Then

```math
\operatorname{tr}(P_2H)=n x^{-o(1)},\qquad \operatorname{tr}(P_2H^2)=n x^{h+o(1)},\qquad 0\le h\le D_2 .
```

The bounds on $`h`$ follow from the rank and $`\operatorname{tr}(H^2)`$, respectively. We may take $`U=h`$ and $`\lambda=0`$ in Section 8.3.2, since $`\sum_l|A'_{il}|^2=\langle c_i,P_2HP_2 c_i\rangle \le x^{h+o(1)}`$.

On this same subspace we have

(34b)

```math
\begin{aligned} \sum_{i,l} a_{il}|A'_{il}|^2 &\ge n x^{d_*-o(1)},\\ \sum_{i,l} a_{il}|A'_{il}| &\ge n x^{h-o(1)} . \end{aligned}
```

For the first inequality apply $`P_2\otimes I`$ to the true columns $`X_i`$ and their approximants $`B_i`$. The projected true columns have total squared norm $`\operatorname{tr}(P_2H)=nx^{-o(1)}`$ and squared error below $`n x^{-A_*}`$ at rank $`k'`$. Thus the sum of their first $`k'`$ squared singular values is $`nx^{-o(1)}`$. Cauchy–Schwarz bounds the squared Frobenius norm of their Gram matrix from below by

```math
n^2 x^{-o(1)}/k'=n x^{a-1-\beta-2\theta-o(1)} =n x^{d_*+3\theta-o(1)} .
```

The Gram entries are $`A'_{il}\langle u_i,u_l\rangle`$. For the second inequality use $`\sum_{i,l}a_{il}A'_{il}=\operatorname{tr}(P_2H^2)`$ and take absolute values. The projection can give negative entries in $`A'`$.

Choose the line of (34b) as specified below, and only then sort pairs dyadically by both $`|A'_{il}|`$ and $`a_{il}`$. Terms with either quantity below $`x^{-3}`$ contribute at most $`n^2 x^{-3}`$, which is negligible. Take a pair of intervals contributing most to the chosen line. Let the count be $`n x^{F+o(1)}`$, and the intervals be $`[w,2w)`$, $`[w_1,2w_1)`$ with $`w=x^{-y+o(1)}`$, $`w_1=x^{-z+o(1)}`$, passing to a subsequence for the exponents. By (31) and the row bound on $`A'`$,

```math
F-2z\le D_2,\qquad \ell=h-F+2y\ge0 .
```

We can always use $`F\le J=a-r+z`$ by the bound on $`\sum_i a_{il}`$. If $`z<Y`$, the large inner product estimate in Section 8.1 gives $`J=q_*+z`$ as well. The exponent $`J`$ must bound the load of every center, whereas $`F`$ measures the average.

Put $`H_0=b_0/2`$. For $`h\le d_*+H_0`$ choose the first line. It gives $`F-2y-z\ge d_*`$, hence

```math
\ell+z\le h-d_*\le H_0,\qquad J+\ell\le a-r+H_0
```

using $`J=a-r+z`$.

For $`h>d_*+H_0`$ choose the second line. Then $`F-z-y\ge h`$, so

```math
0\le\ell\le y-z\le D_2-h<H_0 .
```

With any available $`J=Q+z`$, we have $`y\le Q-h`$. Thus

(34c)

```math
J+\ell\le Q+y\le 2Q-h .
```

Row 8 of the table in Section 8.5 gives at least one of

```math
H_0>3\rho+2g+32\theta,\qquad H_0>2\rho+4g+32\theta .
```

In the first case $`2(a-r)-h<a-\kappa-2g-5\theta`$, so take $`Q=a-r`$. In the second case $`z\le y\le a-r-h<Y`$, and we may now use $`Q=q_*`$.

In either range of $`h`$ we have $`\ell\le H_0`$. Rows 2, 7 and 9 of that table give, respectively, the count in (34a), the load for $`h\le d_*+H_0`$ and the load for the choice $`Q=q_*`$ above. The precision condition follows from (33). This proves (34) in the small moment case.

#### 8.3.4 Large moment. Selecting by the original inner products

Suppose $`D_2\ge D_0`$. The following bounds do not use the approximants $`B_i`$. Partition the $`a_{il}`$ dyadically above $`x^{-3}`$, and take an interval $`w\le a_{il}<2w`$ contributing most to $`\sum_{i,l}a_{il}^2`$. The discarded terms contribute at most $`n^2x^{-6}`$. Along a subsequence write

```math
w=x^{-z+o(1)},\qquad \#\{(i,l)\text{ in the interval}\}=n x^{F+o(1)},\qquad F=D_2+2z .
```

By (31) at most $`x^{F+o(1)}`$ such pairs meet any given point or center. From $`F-z\le a-r`$ we get $`z\le a-r-D_0<Y`$ by row 1 of the table in Section 8.5. Using Section 8.1 now yields $`F-z\le q_*`$. Hence

```math
D_0\le D_2\le q_*,\qquad F\le 2q_*-D_0<1+\tau .
```

The last strict inequality follows from row 6.

Remove from the list of pairs those incident to a point or center with $`\|R_i\|^2>x^{-A_*+\theta}`$. There are at most $`n x^{-\theta}`$ such indices, so by the degree bound $`n x^{F+o(1)}`$ pairs remain. Keep all indices in $`H`$. Take $`U=D_2`$, $`\lambda=\Delta(D_2)>0`$ by row 3, and let $`P_2`$ be the spectral projection of $`H`$ for eigenvalues at most $`x^{D_2+\lambda+\theta}`$. By (31),

```math
\begin{aligned} \|(I-P_2)c_l\|^2 &\le x^{-D_2-\lambda-\theta}\langle c_l,Hc_l\rangle \le x^{-\lambda-\theta+o(1)},\\ \sum_l |A'_{il}|^2&\le\langle c_i,Hc_i\rangle\le x^{D_2+o(1)} . \end{aligned}
```

If at least half the remaining pairs have $`|A'_{il}|\ge w/2`$, use them as good pairs. Then $`y=z`$, $`J=F`$ and $`\ell=0`$. Since $`2g<B`$ by row 2 and $`F<1+\tau`$, all of (34a) follows from (32) and (33), giving the desired contradiction.

#### 8.3.5 Quadratic forms from the discarded part of the spectrum

It remains to handle the case where more than half the remaining pairs satisfy $`|A'_{il}|<w/2`$. Write $`G_l`$ for the set of points paired with $`l`$ in this class. Put

```math
M_l=\sum_{i\in G_l}u_i u_i^\top,\qquad T_l=(I-P_2)c_l,\qquad \delta=q_*-D_2-\lambda .
```

Identify quadratic tensors with matrices, so $`c_i`$ corresponds to $`u_i u_i^\top`$. For $`i\in G_l`$, $`\langle c_i,T_l\rangle=a_{il}-A'_{il}\ge w/2`$. It follows that

```math
|G_l|w/2\le \langle M_l,T_l\rangle_F \le\|M_l\|_F x^{-\lambda/2+o(1)} .
```

There are $`n x^{-o(1)}`$ centers with $`|G_l|=x^{F+o(1)}`$. Indeed, take the dyadic size class contributing most pairs and use the maximum degree bound. At each of these centers

```math
\operatorname{tr}(M_l^2)\ge x^{2F-2z+\lambda-o(1)} .
```

On the other hand, (30a) gives $`\|M_l\|_{\mathrm{op}}\le5x^{q_*}`$ for every center since $`|G_l|\le x^{F+o(1)}`$, $`F\le q_*+z`$ and $`z<Y`$. Define

```math
L_l=(x^{-q_*}M_l)^{1/2},\qquad d_{il}=\|L_l u_i\|^2=x^{-q_*}\sum_{j\in G_l}a_{ij}.
```

Thus $`0\le d_{il}\le5`$. For the many centers just found,

```math
\sum_{i\in G_l}d_{il}=x^{-q_*}\operatorname{tr}(M_l^2) \ge x^{F-\delta-o(1)},
```

using $`D_2=F-2z`$. In particular $`\delta\ge0`$. For every point $`i`$ we also have

```math
\begin{aligned} \sum_l d_{il}^2 &\le x^{F-2q_*+o(1)}\sum_l\sum_{j\in G_l}a_{ij}^2\\ &\le x^{2F+D_2-2q_*+o(1)}\le x^{F+o(1)} . \end{aligned}
```

The first step is Cauchy–Schwarz. The second uses the bound $`x^{F+o(1)}`$ on the number of neighborhoods containing any one index $`j`$, followed by (31). The last uses $`F-z\le q_*`$.

Sort the $`d_{il}`$ for $`i\in G_l`$ dyadically, dropping terms below $`x^{-3}`$. Their total before dropping terms is at least $`n x^{F-\delta-o(1)}`$, the number of terms is at most $`n x^{F+o(1)}`$, and $`\delta\le q_*<3`$. Some interval $`w'\le d_{il}<2w'`$ therefore satisfies, along a subsequence,

```math
w'=x^{-\omega+o(1)},\quad 0\le\omega\le\delta,\qquad \#\{\text{pairs in this interval}\}\ge n x^{F-\delta+\omega-o(1)} .
```

Use these as good pairs and select the centers independently with probability $`\pi=x^{-F-2\omega-2g-4\theta}`$. The expected sum of the other selected $`d_{il}^2`$, conditional on a good center, is at most $`x^{-2\omega-2g-4\theta+o(1)}`$. By (5) some selection $`\mathcal S`$ gives $`m_0`$ successes, each with a unique selected good center $`l_i`$, with

```math
\sum_{l\in\mathcal S\setminus\{l_i\}} d_{il}^2 \le (w')^2x^{-2g-3\theta},\qquad m_0\ge x^{a-\delta-\omega-2g-5\theta}.
```

By rows 4 and 5 of Section 8.5, $`\delta+\omega+2g\le2\delta+2g<\min(B,\lambda)`$. Thus $`m_0\ge x^{1+\kappa+\tau+\theta}`$, and the load at one center is at most $`x^{F+o(1)}=o(m_0x^{-\kappa})`$ since $`F<1+\tau`$.

#### 8.3.6 Truncating the selected operators together

Stack the maps $`L_l\otimes L_l`$ for $`l\in\mathcal S`$ vertically to form $`S`$. Each block has operator norm at most five, while the norm of $`S`$ may be much larger. Let $`Q`$ project onto its left singular vectors with singular values greater than $`x^{g+\theta}`$. Then

```math
\|(I-Q)S\|_{\mathrm{op}}\le x^{g+\theta},\qquad \|Qv\|\le5x^{-g-\theta}\|v\| \quad\text{if }v\text{ is supported in a single block}.
```

The second bound follows from $`x^{g+\theta}\|Qv\|\le\|S^\top v\|\le5\|v\|`$.

For a successful point $`i`$, let $`v_i`$ equal $`(L_{l_i}\otimes L_{l_i})c_i/d_{i l_i}`$ in block $`l_i`$ and zero elsewhere. This is a unit vector since $`\|(L_l\otimes L_l)c_i\|=d_{il}`$. The bound on the other blocks gives

```math
\|S c_i/d_{i l_i}-v_i\|\le x^{-g-3\theta/2},\qquad \|(I-Q)S c_i/d_{i l_i}-v_i\|\le6x^{-g-\theta}.
```

Apply the same map $`((I-Q)S)\otimes I`$ to each $`B_i`$ and divide by $`d_{i l_i}`$. Replacing $`X_i`$ by $`B_i`$ costs squared error per column at most

```math
x^{2g+2\theta+2\omega-A_*+\theta+o(1)} =x^{2\omega-\lambda-12\theta+o(1)} \le x^{-2g-12\theta+o(1)} .
```

Here we used the earlier removal of points with large error, $`2\omega+2g\le2\delta+2g<\lambda`$, and $`A_*=\lambda+2g+15\theta`$. Thus the total squared error relative to $`v_i\otimes u_i`$ is $`o(m_0x^{-2g-\theta})`$. Section 8.3.1 gives the final contradiction, proving (34).

### 8.4 Compressing all three factors

Apply Lemma 7.1 with $`d_0=3`$, $`k=\lfloor x^{1+\beta+\theta}\rfloor`$ and $`T=\mathcal{E}_{k'}(X)\ge n x^{-A_*}`$ by (34). Since $`\|u_i\|=1`$, tracing out one factor of $`XX^\top`$ gives $`H`$, with squared Frobenius norm $`n x^{D_2+o(1)}`$. Tracing out two gives $`\sum_i u_i u_i^\top`$, with squared Frobenius norm at most $`n^2x^{-r+o(1)}`$ by (26). We have $`k=o(k')`$, and the remaining requirements follow from

(35)

```math
\begin{aligned} 1+\theta+D_2+2A_*&<a,\\ 1-\beta+\theta-r+2A_*&<0,\\ 1+\beta+\theta&<3\beta . \end{aligned}
```

Hence we can choose three maps with $`s`$ rows each such that the columns $`R_1u_i\otimes R_2u_i\otimes R_3u_i`$ have rank greater than $`k`$. This contradicts (25).

### 8.5 Simultaneous parameter checks

Recall $`H_0=b_0/2`$ and put $`\delta_0=q_*-D_0-\Delta(D_0)`$, $`A_0=H_0+2g+15\theta`$. All expressions in the first column of the following table are affine in $`(\sigma,\rho,\theta)`$ for each version. First set $`\theta=0`$ and evaluate at the vertices of $`0\le\sigma\le\sigma_0`$, $`0\le\rho\le c_{\rm dim}\sigma`$. The column headed $`O`$ gives the value at the common origin multiplied by $`160`$. The two columns under each version have $`\sigma=\sigma_0`$ with $`\rho=0`$ and $`\rho=c_{\rm dim}\sigma_0`$, respectively. Their multipliers are $`30400`$ for the direct sum and $`16000`$ for the tensor product. The entries are exact integers.

| Expression | $`O`$ | Direct sum, left | Direct sum, right | Tensor product, left | Tensor product, right |
|---|---:|---:|---:|---:|---:|
| $`b_0-2\rho-4g-32\theta`$ | 32 | 2030 | 3920 | 500 | 2120 |
| $`B-H_0-2g`$ | 54 | 7425 | 0 | 3510 | 0 |
| $`\Delta(q_*)`$ | 35 | 2600 | 1520 | 800 | 800 |
| $`B-2\delta_0-2g`$ | 162 | 13770 | 0 | 4860 | 0 |
| $`\Delta(D_0)-2\delta_0-2g`$ | 116 | 5435 | 1520 | 530 | 800 |
| $`1+\tau-2q_*+D_0`$ | 102 | 10470 | 8040 | 4260 | 4260 |
| $`r-\kappa-H_0-2g-10\theta`$ | 64 | 10945 | 10000 | 5590 | 5320 |
| $`H_0-(14\rho+12g)/5-32\theta`$ | 16 | 691 | 16 | 34 | 88 |
| $`a-\kappa-2g-10\theta-2q_*+d_*+H_0`$ | 156 | 17895 | 8040 | 7770 | 4260 |
| $`a-1-D_0-2A_0-\theta`$ | 16 | 1420 | 3040 | 520 | 1600 |
| $`\beta-\rho-2A_0-\theta`$ | 48 | 6690 | 8040 | 3180 | 4260 |

The coefficient of $`\theta`$ in each unscaled expression, in order, is

```math
-32,-66,-60,-276,-225,-120,-20,-32,-190,-21,-26 .
```

At $`\theta=0`$ each expression is at least $`(1-\sigma/\sigma_0)/10`$ by affine interpolation. Our choice $`\theta=10^{-6}(1-\sigma/\sigma_0)`$ therefore leaves each at least $`0.099724(1-\sigma/\sigma_0)>0`$. At the excluded endpoints rows 2 and 4 can vanish.

Here are the details of how these comparisons apply.

**1.** In Section 8.1 we have $`r-\theta-Y-v-\beta=\theta`$. Row 1 equals $`Y-(a-r-D_0)`$, giving $`z<Y`$ in Section 8.3.4. Row 6 then gives $`F<1+\tau`$, and row 3 gives $`\lambda\ge\Delta(q_*)>0`$ there.

**2.** In Section 8.3.3 row 2 supplies the point count, and row 7 bounds $`J+\ell`$ in the lower range of $`h`$. For the higher range, $`(14\rho+12g)/5`$ is the weighted average of $`3\rho+2g`$ and $`2\rho+4g`$ with weights $`4/5`$ and $`1/5`$. Row 8 thus puts at least one below $`H_0-32\theta`$. If it is the first, substituting $`h>d_*+H_0`$ into (34c) with $`Q=a-r`$ suffices, since the required inequality reduces to $`H_0\ge3\rho+2g+25\theta`$ as a sufficient condition. If it is the second, $`a-r-d_*-H_0<Y`$ and row 9 gives the required bound for $`2q_*-h`$.

**3.** In Section 8.3.5 both $`\delta=q_*-D_2-\Delta(D_2)`$ and $`2\delta-\Delta(D_2)`$ decrease with $`D_2`$. Rows 4 and 5 therefore yield $`2\delta+2g<B`$ and $`2\delta+2g<\lambda`$.

**4.** For $`D_2<D_0`$ the first two inequalities of (35) follow from rows 10 and 11. When $`D_2\ge D_0`$ we have $`2A_*=a-1-D_2-10\theta`$, leaving $`9\theta`$ in the first. Moreover $`b_0\ge1/5-27/800`$ gives $`2A_*\le1/2-b_0<0.34`$, and $`\rho<0.036`$ gives the second. In both cases $`2\beta-1-\theta=9\theta`$.

Finally $`3r+(1+\beta)/2<3.751<2a`$ for the cubic height comparison, and $`8g\le0.27`$ as used in Section 7.2. This finishes the proof of Proposition 1.1.

## 9 From primes to arbitrary lists

Delete zero contributions from an avoiding list, take a subsum of maximum value among those at most one, and remove its terms. Every remaining denominator is strictly less than $`e^x`$. Otherwise one more term could be added, since the removed sum is at most $`1-e^{-x}`$. Whenever $`p\mid n`$ is prime and there are $`p`$ copies of $`1/n`$, replace those copies by one copy of $`1/(n/p)`$. This decreases the number of terms and preserves the total mass. At every stage the terms expand to pairwise disjoint sets of original indices, so avoidance persists. Thus no denominator equals one, and at termination each remaining multiplicity $`m_n`$ is smaller than the least prime factor of $`n`$.

We give the estimates needed after this compression. We follow the common interval method of [I, Sections 2–4] and the random activation and Fourier smoothing of [K]. A bound $`O(x(\log x)^2)`$ for the compressed composite mass will suffice.

### 9.1 A common interval of multiples

Consider distinct denominators $`2\le n<e^x`$ with $`\xi/4<m_n/n\le\xi\le1`$. Let $`W`$ be their total mass and $`W_J`$ the mass of those with some positive integral multiple in the interval $`J`$. Under avoidance we claim

(36)

```math
W\ll1+\xi x+\sup_J W_J,\quad J\subset[1,e^{3x}],\qquad |J|\le C_0\sqrt{x\max(x,1/\xi)}
```

for an absolute $`C_0`$.

Put $`\ell=B_1\max(x,1/\xi)`$ with $`B_1`$ a sufficiently large absolute constant. Discarding $`n<2\ell`$ costs at most $`2\xi\ell`$. If fewer than $`8\ell`$ denominators remain, the assertion follows. Otherwise let $`T`$ be their number, so $`\ell<e^x`$. Independently for each of them, with probability $`\chi`$ choose a number of copies uniformly from $`0,\ldots,r_n`$, and otherwise choose none, where

```math
r_n=\lfloor n/\ell\rfloor,\qquad \chi=2\Big/\sum_n(r_n/n),\qquad 2\ell\le T\chi\le4\ell .
```

Indeed $`1/(2\ell)\le r_n/n\le1/\ell`$, so $`r_n\le m_n`$ and $`\chi\le1/2`$. Write $`Y_n`$ for the contribution from $`n`$ and $`X`$ for the sum. Then $`\mathbb{E} X=1`$, $`\sigma_X^2=\operatorname{Var} X\asymp1/\ell`$, and each centered term has absolute value at most $`1/\ell`$. The variance lower bound follows by summing the variances $`\chi(1-\chi)(r_n/(2n))^2`$ of the conditional means given activation. The upper bound follows by summing $`\mathbb{E} Y_n^2\le\chi/\ell^2`$.

For $`u=|t|/(2\pi)`$ we have

```math
|\mathbb{E} e^{itY_n}|\le \exp\big(-c_1\chi\min(1,\operatorname{dist}(u,n\mathbb{Z})^2/\ell^2)\big) .
```

To see this put $`b=2\pi\operatorname{dist}(u,n\mathbb{Z})/n\in[0,\pi]`$ and $`F=(r_n+1)^{-1}\sum_{j=0}^{r_n}e^{ijb}`$. If $`r_n b\le2\pi`$, use $`1-\cos(jb)\gg j^2 b^2`$ for $`j\le r_n/2`$ to get $`1-\Re F\gg r_n^2 b^2`$ (use $`j=1`$ directly for $`r_n=1`$). Otherwise the geometric sum gives $`|F|\le\pi/((r_n+1)b)<1/2`$. Now use

```math
|1-\chi+\chi F|^2\le1-2\chi(1-\chi)(1-\Re F).
```

Let $`\psi(t)=\mathbb{E} e^{it(X-1)}`$. For $`|t|\le c_2\ell`$ with $`c_2>0`$ a sufficiently small absolute constant,

```math
\begin{aligned} \log\psi(t)&=-\sigma_X^2t^2/2+O(|t|^3\sigma_X^2/\ell),\\ |\psi(t)-e^{-\sigma_X^2t^2/2}| &\ll |t|^3\ell^{-2}e^{-c_3 t^2/\ell}. \end{aligned}
```

Here the logarithm is the sum of continuous branches from zero for the centered factors. Taylor expansion applies since each centered third absolute moment is bounded by the corresponding variance divided by $`\ell`$. The squared quadratic term in the logarithm is absorbed by the same error since each variance is at most $`\ell^{-2}`$. For small enough $`c_2`$ the error in the logarithm is at most $`\sigma_X^2t^2/4`$, giving the second line. Its bound has integral $`O(1)`$.

For $`c_2\ell\le|t|\le e^{3x}`$, put $`H=C\sqrt{x\ell}`$. Fix $`C`$ sufficiently large and then $`B_1`$ sufficiently large so that $`H<\min(1,c_2/(4\pi))\ell`$. The interval $`[u-H,u+H]`$ lies in $`[1,e^{3x}]`$. If any such interval contains multiples of at least half the remaining denominators, their masses differ by at most a factor of four and (36) follows with $`C_0=2C\sqrt{B_1}`$. Otherwise the product bound, applied to at least half the factors at each $`t`$, gives

```math
|\psi(t)|\le e^{-c_4 C^2 x}\le e^{-4x}.
```

To rule out the latter possibility put $`G(v)=\max(0,1-|2v+1|)`$. Its Fourier transform $`\widehat G(w)=\int_{\mathbb{R}}G(v)e^{-iwv}\,dv`$ is $`O((1+w^2)^{-1})`$. By inversion

```math
2\pi e^x\mathbb{E} G(e^x(X-1)) =\int_{\mathbb{R}}\widehat G(t/e^x)\psi(t)\,dt .
```

The absolute tail beyond $`e^{3x}`$ is $`O(e^{-x})`$. The preceding two estimates and Gaussian tail decay allow $`\psi(t)`$ to be replaced by $`e^{-\sigma_X^2 t^2/2}`$ with total error $`O(1)`$. The resulting integral is positive and $`\asymp\sqrt\ell`$ by inversion, since the centered Gaussian of variance $`\sigma_X^2`$ has density uniformly $`\asymp\sqrt\ell`$ on $`[-e^{-x},0]`$ by $`\ell<e^x`$. Hence some realization has $`1-e^{-x}<X<1`$, contradicting avoidance. This proves (36).

### 9.2 Primes with small multiplicities and composite denominators

Group the primes with $`m_p/p\le\alpha=x^{-0.08}`$ by $`\xi/2<m_p/p\le\xi`$, where $`\xi=\alpha 2^{-j}`$, $`j\ge0`$. There are $`O(x)`$ nonempty classes since $`p<e^x`$ and $`m_p\ge1`$. Any positive integer at most $`e^{3x}`$ has $`O(x)`$ distinct prime divisors. Counting integers in $`J`$ and applying (36) gives in each class

```math
W\ll1+\xi x+x(\xi x+\sqrt{\xi x}).
```

Summing yields $`O(x+x^2\alpha+x\sqrt{x\alpha})=O(x^{1.92})`$.

For composites use powers of two $`D,u`$ and put

```math
D\le n<2D,\qquad u\le m_n<2u,\qquad \xi=2u/D,\qquad Y=\log(2D).
```

The least prime factor exceeds $`u`$, so $`u^2<2D`$. Each class has mass $`O(u)`$ by direct counting. We describe which portions to bound this way and which by (36). For the latter portions we will always have $`\xi x\le1`$. *First combine all such portions with the same* $`\xi`$ and then apply (36), since all masses per denominator lie in $`(\xi/4,\xi]`$. Only $`O(x)`$ ratios occur. Thus the sum of the additive costs $`1+\xi x`$ is $`O(x)`$. We can bound the covered mass separately in each original portion, uniformly in the interval of length at most $`C_0\sqrt{x/\xi}`$.

Suppose first that $`Y\le 10^4 L`$. For $`u\le C_1x`$ the direct bounds sum to $`O(x)`$ per $`D`$. For $`u>C_1x`$ with $`C_1`$ sufficiently large, $`\xi x\le1`$ by $`D>u^2/2`$, and $`C_0\sqrt{x/\xi}<\sqrt D`$. Write $`n=pd`$ with $`p`$ the least prime factor. Then $`\sqrt D\le d<2D/u`$. For each $`d`$, there is at most one multiple $`q`$ of $`d`$ in the interval, and $`p`$ must divide $`q`$, giving $`O(x)`$ choices. Multiplication by $`\xi`$ bounds the covered mass by $`O(x)`$ per class. There are $`O(L^2)`$ classes in this range.

For $`Y>10^4L`$ we have $`\xi\ll e^{-Y/2}`$. Put $`s_1=Y/(100L)`$ and $`k=\lfloor s_1/3\rfloor\ge s_1/4`$. An integer $`1\le q\le e^{3x}`$ has at most $`\lceil5x\rceil`$ prime factors counted with multiplicity. For denominators with at most $`s_1`$ prime factors, the number of possible divisors $`n`$ of a given $`q`$ is at most $`(1+\lceil5x\rceil)^{s_1}\le e^{Y/20}`$, by choosing factors from this list. Counting integers in the interval and multiplying by $`\xi`$ gives covered mass $`O(\sqrt x\,e^{-Y/5})`$, negligible even after summing over $`O(x^2)`$ classes.

For denominators with more than $`s_1`$ prime factors let $`b`$ be the product of the least $`k`$, including repetitions. Their average logarithm is at most that of all the factors, so $`u^k<b\le n^{1/3}`$. Now $`d=n/b`$ satisfies

```math
D^{2/3}\le d<2D/u^k,\qquad D^{2/3}>C_0\sqrt{x/\xi}.
```

The second inequality uses $`u\ge1`$ and $`Y>10^4L`$. Each $`d`$ again has at most one multiple $`q`$ in the interval. Since $`b\mid q`$, it has at most $`\binom{\lceil5x\rceil}{k}\le(C_2x/k)^k`$ possible values for that $`q`$, without any coprimality assumption on $`b,d`$. The covered mass is at most

```math
4u(C_2x/(ku))^k .
```

Use direct counting for $`u\le2C_2x/k`$, at a cost of $`O(x/k)`$ per $`Y`$. For the larger $`u`$ sum the displayed bound over dyadic values, again at a cost of $`O(x/k)`$ per $`Y`$, as $`k>2`$. The values of $`Y`$ are spaced by $`\log 2`$ and at most $`x+\log2`$. Since $`k\gg Y/L`$, the total composite mass is $`O(xL^2)`$.

### 9.3 The strict lower endpoint

The remaining primes smaller than $`P=NL^5`$ have total mass at most $`O(P/\log P)=O(x^a)`$ by the elementary prime counting upper bound, since each contributes less than one. There are fewer than $`N`$ remaining primes at least $`P`$, as any $`N`$ would contradict Proposition 1.1. Since $`a>1.92`$, adding back the initially removed mass of at most one proves (2).

Take $`\gamma=1/a`$. For large $`K`$, set $`x=c_\gamma K^\gamma`$ with a sufficiently small fixed $`c_\gamma>0`$ so that the bound in (2) is at most $`K`$. A list of mass greater than $`K`$ cannot be avoiding. For the bounded range of $`K>1`$ left over, decrease $`c_\gamma`$ once more so that $`1-\exp(-c_\gamma K^\gamma)\le1/2`$ throughout that range. If there is a denominator one, take it. Otherwise the first prefix to reach or exceed one either gives equality or has a preceding prefix of sum strictly above $`1/2`$, since each term is at most $`1/2`$. Decreasing the constant preserves the result for large $`K`$. This proves Theorems 1 and 2.

**Scope.** The linear exponential rate would require $`M(A)=O(x)`$ under avoidance. Indeed such a bound would suffice by the same argument, and the proposed rate would imply the bound by taking $`K=x/c`$ for its constant $`c`$, padding a list with zero contributions if a length threshold is imposed. For a formulation with only positive denominators, take $`K=(x+\log 2)/c`$ instead and pad with terms of total mass below $`e^{-x}/2`$. A subsum in $`(1-e^{-x}/2,1]`$ then gives a forbidden subsum after removing the padding. The bounds here leave a power gap. A superlinear mass alone does not supply the number and sizes of primes with multiplicities required by (3).

## Contributions and verification

ZougeKanade is the sole named author. Zouge Mathematics is the project name and implies no institutional affiliation. ZougeKanade initiated the project, chose the problem, organized the research and review, and made the decisions on scope, resources and publication.

AI agents in OpenAI Codex developed the mathematical arguments, examined possible counterexamples, checked portions of the proofs, compared the work with public sources, and wrote and revised the manuscript. The checks varied in scope and in the readers' prior knowledge of the arguments.

Gemini Hydrogen returned one combined report describing a two-stage AI review of the preceding drafts. The review took the cited external theorems as inputs. Their original proofs were not independently verified in this work. The present manuscript has not undergone human peer review. There is no new Lean formalization, and the Lean verification associated with [I] does not cover the results proved here.

## References

- [EG] P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*, Monographies de L'Enseignement Mathématique **28** (1980), [p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf). See also [Erdős problem 312](https://www.erdosproblems.com/312).

- [K] S. Korsky, *Approximating 1 by Sums of Unit Fractions*, [arXiv:2607.04157v2](https://arxiv.org/pdf/2607.04157v2), 8 October 2026.

- [I] ZougeKanade, [*Approximating One by Reciprocal Subsums and a Reduction to Primes*](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/Manuscript.md), Zouge Mathematics, Preprint 001, Part I, revision 6, 5 December 2026, release v1.2.1.

- [II] ZougeKanade, [*A Sharper Reduction of Erdős Problem 312 to Prime Denominators*](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/companions/Part-II/Manuscript.md), Zouge Mathematics, Preprint 001, Part II, revised 12 December 2026, release v1.2.1.

- [III] ZougeKanade, [*Robust Approximation and Separation of Reciprocal Subsums over Primes*](https://github.com/ZougeKanade/math/blob/v1.2.1/preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.md), Zouge Mathematics, Preprint 001, Part III, revised 12 December 2026, release v1.2.1.

- [N] Neutron-ICEY, *Linear bound for the compressed composite mass and reduction to primes*, [goldbach-proofs, Discussion 9104](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9104), 9 December 2026.

- [RR] V. Reis and T. Rothvoss, *The Subspace Flatness Conjecture and Faster Integer Programming*, [arXiv:2303.14605v5](https://arxiv.org/pdf/2303.14605v5).

- [LRR] B. Letwin, V. Reis and T. Rothvoss, *Strongly log-concave measures and lattices*, [arXiv:2610.29238v2](https://arxiv.org/pdf/2610.29238v2).

- [LM] F. Lakhani and P. Mukhopadhyay, *Approximating commutative rank of matrix spaces in NC*, [ECCC TR26-185, revision 1](https://eccc.weizmann.ac.il/report/2026/185/revision/1/download/), 29 October 2026.

- [CY] H. Chen and Y. Yuan, *On the tensor product of semistable Hermitian adelic vector bundles over an adelic curve*, [arXiv:2611.28474v1](https://arxiv.org/pdf/2611.28474v1).
