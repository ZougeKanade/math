# Local rank growth and reciprocal subsums near one

**Conditional results** · ZougeKanade · Zouge Mathematics 001-VI · 21 December 2026

[PDF](Manuscript.pdf) · [LaTeX](Manuscript.tex) · [中文摘要](摘要.md) · [Scope and checks](Evidence.md)

## Abstract

We give a conditional reduction for the problem of finding a reciprocal subsum just below one. A method based on a common integral label gives a separate column bound $`x^{11/2-2a+o(1)}`$ in lattice rank $`x^{1+o(1)}`$ when the primes are at least $`x^{a-o(1)}`$, $`7/4<a<2`$. In lower rank we distinguish short vectors from small quadratic errors, recover quartic rank locally and estimate mixed errors after contraction. Subject to the specified inputs the resulting exponent can be any fixed $`\gamma<364250000/687912301`$ with $`\gamma>0`$, including $`0.5295`$. We exhibit two real configurations showing why a further step based only on reconstruction at a single centre can fail. The endpoint and the linear exponent of Erdős problem 312 are left open.

## 1 Problem, results and dependencies

For a finite list $`b=(b_i)`$ of nonnegative integers put $`M(b)=\sum_i1/b_i`$, with $`1/0=0`$. Equal entries have distinct indices. Call the list $`x`$-avoiding if no indexed subsum lies in $`(1-e^{-x},1]`$. The question in [1] asks for exponent one. For comparison, Korsky [2] obtains a gap at most $`\exp(-c\sqrt{K\log K})`$ for large $`K`$. We continue the short-table approach of [5, 6].

**Theorem 1.1 (Conditional subsum bound).** Use the rounding and tensor product results specified in Theorem 2.1 and Inputs 1.2, 1.4, 4.1, 4.2 and 4.4. For each fixed

```math
0<\gamma<\gamma_*=\frac{364250000}{687912301}
```

there is a $`c_\gamma>0`$ such that for every $`K>1`$ and every finite list with $`M(b)>K`$ some set of indices $`I`$ satisfies

```math
1-\exp(-c_\gamma K^\gamma)<\sum_{i\in I}1/b_i\le1 .
```

We state five earlier inputs separately. Appendix B gives arguments for the first two, in integral and real linear algebra. The last three, taken as hypotheses, specify the reduction to tables, local rank bounds and an initial fourth-moment test. The separate high-dimensional theorem uses only the first two. Its proof supplies tools for the remaining dimensions, where the same counting argument alone falls short. Proposition 3.1 and Appendix A are statements over the reals. The temporary deletions and use of different widths draw on [7]. The reconstruction and two ways of contracting a selected class draw on [8]. We do not assume the exponent claims of either discussion.

**Conventions.** An upper exponent $`b`$ means a bound $`x^{b+o(1)}`$ as $`x\to\infty`$. We may pass to subsequences to give bounded exponents limits. Inequalities used to save a power are strict. Limiting parameters can be approached from the permitted side after fixing the exponent in the theorem. We use Euclidean norms, the Hilbert tensor product, the operator norm for matrices unless indicated, and $`u^k=u^{\otimes k}`$. In a weakly stable lattice every nonzero sublattice has covolume at least one in its span. Its height $`h`$ is the logarithm of the covolume. A rational subspace uses its saturated lattice. A table satisfies (2.1). All building columns remain available even when $`m_k(I)=\dim\operatorname{span}\{Z_i^k:i\in I\}`$ uses only a test set $`I`$. A real projection used for estimates must be converted to a lattice quotient before a new divisibility argument.

**Reading the dependencies.** Proposition 2.2, Proposition 3.1 and Appendix A are real-variable assertions with their own hypotheses. Lemma 2.3 concerns the table model directly. The high-dimensional bound uses the two algebraic inputs and the lattice facts below. The fourth-moment application on the original table requires three further hypotheses. In particular, Input 4.1 assumes both the construction from avoidance and the whole-pool test at the stated parameters. Input 4.2 assumes the earlier real rank implications for the indicated widths. Input 4.4 assumes the full initial exclusion on row 0 and the moment bound on the same columns after trimming in rows 1–6, including the extension beyond $`.05`$. The numerical tests do not prove these three implications. The two arguments in Appendix B address only the algebraic inputs.

### 1.1 Two algebraic inputs

**Input 1.2 (Tangent kernel and exceptional primes).** For (2.1) put $`W=\operatorname{span}_{\mathbb Q}\{Z_i^2:i\in I\}`$, $`D=\Lambda^{\otimes2}`$ and $`R=C_0\max(1,m_2(I)/d)`$, with a sufficiently large fixed $`C_0`$. If $`t^2\in W`$, define

```math
\Phi:\Lambda\longrightarrow D/(D\cap W),\qquad y\longmapsto t\otimes y+y\otimes t\bmod (D\cap W).
```

For $`K_0=\ker\Phi`$ and $`N_0=|\operatorname{tors}(\operatorname{coker}\Phi)|`$, assume $`\operatorname{rank}K_0\ll R`$ and $`h(K_0)+\log\operatorname{rad}N_0\ll xR`$. Here the radical counts each prime once.

**Lemma 1.3.** With Input 1.2 and weak stability of tensor powers, if $`3r<2a`$, $`j'\ge r`$ and $`m_2(I)\le x^{j'+o(1)}`$, then $`m_3(I)\le x^{1+j'-r+o(1)}`$.

*Proof.* If $`t^2\notin W`$, wedge it with a basis of actual square columns. Replacing $`t^2`$ by $`Z_i^2`$ gives an identically zero integral wedge in characteristic zero. The original wedge is therefore zero modulo $`p_i`$ since $`Z_i^2\equiv t^2`$. After division by the product of the distinct primes the nonzero decomposable integral wedge has norm at least one. Thus $`(a-o(1))|I|\log x\le 2Cx+(2r+o(1))m_2(I)\log x`$, which suffices. Otherwise discard the $`O(xR/\log x)`$ primes dividing $`N_0`$. Write $`Z_i=t+p_i y_i`$. The square congruence gives $`\Phi(y_i)\in p_i(D/(D\cap W))`$. By saturation at a good prime, $`y_i\in K_0+p_i\Lambda`$. Consequently $`Z_i^3`$ belongs modulo $`p_i^2`$ to the lattice generated by $`t^3`$ and the sums of the three placements of $`z,t,t`$, $`z\in K_0`$. Its saturated span has rank $`O(R)`$ and height $`O(xR)`$. Indeed the placement map is injective with norm at most $`3\|t\|^2`$ and its rational image contains $`t^3`$. Append independent cubes to a saturated basis of this span and subtract the indicated corrections, dividing each new column by $`p_i^2`$. If there are $`l`$ such columns, volume comparison gives $`0\le O(xR)+l(3r-2a+o(1))\log x`$. Since $`R\ll x^{j'-r+o(1)}`$, this proves the assertion. ∎

**Input 1.4 (Bounded recovery from three independent maps).** Let $`u_i`$ be unit real columns, with their number, ambient dimension and $`s`$ polynomial in $`x`$. Suppose that for every three linear maps with $`s`$ rows each, the columns $`R_1u_i\otimes R_2u_i\otimes R_3u_i`$ have rank at most $`m<s^3`$. For any fixed $`B>0`$, up to error $`x^{-B}`$ per column, assume that $`u_i^3`$ can be written as a sum of terms of the following types.

- At most $`m`$ common cubic generators with scalar coefficients.

- For each pair of slots, at most $`\lfloor m/s\rfloor`$ common quadratic generators with a free vector in the third slot.

- In each slot, at most $`\lfloor m/s^2\rfloor`$ common linear generators with free tensors in the other two slots.

All generators and coefficient arrays have polynomially bounded norms with exponents allowed to depend on $`B`$. This quantitative bound is needed when small singular values are discarded.

## 2 A column bound for high-dimensional common-label tables

Here $`a`$ measures the size of the primes and $`A`$ the number of columns. Keeping the two exponents separate lets us count exceptional columns even when they form a small part of a table. We use the following hypotheses with fixed $`0<r\le1`$ and $`a>r`$. In a weakly stable Euclidean lattice $`\Lambda`$ of rank $`d\ge x^{r-o(1)}`$ we have

(2.1)

```math
\begin{gathered} 0\ne t\in\Lambda,\quad Z_i\in\Lambda\ (i\in J),\qquad \operatorname{span}_{\mathbb Q}(t,Z_i:i\in J)=\Lambda_{\mathbb Q},\\ \|t\|\le e^{Cx},\qquad \|Z_i\|\le x^{r+o(1)},\qquad Z_i-t\in p_i\Lambda,\qquad p_i\ge x^{a-o(1)} . \end{gathered}
```

The primes $`p_i`$ are distinct. All estimates hold along arbitrary sequences with the indicated uniform bounds. We test subsets $`I\subset J`$ without imposing a spanning condition on $`I`$.

**Theorem 2.1 (Column bound).** Assume the cubic estimate of Lemma 1.3 and the bounded decomposition of Input 1.4. Use the dual rounding estimate of [5, §4.4, (19)], based on [3], and weak stability of Euclidean tensor products from [4, Theorem 1.2] as in [5, §5.1]. If (2.1) holds with $`r=1`$ and $`7/4<a<2`$, then

(2.2)

```math
|J|\le x^{11/2-2a+o(1)} .
```

We first prove a real-variable criterion. We then obtain its two geometric inputs from the same table, using the common label before any arbitrary real compression. Lemma 1.3 depends on the arithmetic hypothesis in Input 1.2.

**Precise external lattice inputs.** Here are the forms used throughout. The rounding estimate [5, §4.4, (19)] uses $`L_x=\log x`$. Take a Euclidean lattice $`B`$ with weakly stable dual $`\Lambda=B^*`$, with $`k,\dim B`$ polynomially bounded in $`x`$, and a real linear matrix family $`\mathcal T`$ on $`(B_{\mathbb R})^k`$ of maximum rank $`m`$. Given polynomially many fixed test vectors $`z_i\in\Lambda_{\mathbb R}`$, there exist $`b_1,\ldots,b_k\in B`$ with

```math
\operatorname{rank}\mathcal T((b_j)_j)\ge m/L_x^{O(1)},\qquad |\langle b_j,z_i\rangle|\le L_x^2\|z_i\|\quad\text{for all }i,j .
```

The proof in [5, §§4.3–4.4] uses the rank threshold $`m/(12C^2)`$ at probability at least $`1/(12C^2)`$, where the second moment bound is $`C=O(L_x^2)`$, and intersects this event with the simultaneous size event. We use $`B=\Lambda^*`$ and include the tag among the tests at every rounding step.

The maximal-slope identity of [4, Theorem 1.2] over a proper adelic curve with countable ground field of characteristic zero gives $`\widehat\mu_{\max}(E\otimes F)= \widehat\mu_{\max}(E)+\widehat\mu_{\max}(F)`$ for nonzero Hermitian adelic vector bundles. On the standard adelic curve of $`\mathbb Q`$, give a rational lattice span its lattice norms at finite places and its Euclidean norm at infinity. A saturated sublattice basis extends to an integral basis, so its determinant norm is one at every finite place and its real determinant norm is its covolume. Thus the maximal slope is the maximum of $`-h(D)/\operatorname{rank}D`$ over nonzero primitive sublattices $`D`$. The tensor norms here give the integral tensor product with its Hilbert norm. Hence weak stability is preserved under finite tensor products, including products of different lattices, without a determinant-one assumption. Zero factors are trivial.

### 2.1 An energy estimate on a single class of columns

Let $`u_i`$ be $`n=x^{A+o(1)}`$ unit vectors in a real Euclidean space $`V`$. Write $`\Pi_U`$ for orthogonal projection onto $`U`$. For each pair $`D`$ of the three tensor positions let $`Q_D\subset V^{\otimes2}`$ have dimension at most $`x^{h+o(1)}`$. Assume both one-factor partial traces of $`\Pi_{Q_D}`$ have operator norm at most $`x^{\delta+o(1)}`$. Let $`D_D`$ act by $`\Pi_{Q_D}`$ in those positions and by the identity in the remaining position, and set $`\mathcal I=\sum_D\operatorname{im}D_D`$.

**Proposition 2.2.** Take $`0<r,\nu\le1`$, $`0\le\alpha\le2`$, $`h,\delta\ge0`$ and $`h+\delta\le j\le B<A`$. Suppose $`\|\sum_i u_i u_i^\top\|_{\rm op}\le x^{A-\nu+o(1)}`$. For every fixed $`\epsilon_0,\epsilon>0`$, every orthogonal projection $`P`$ of corank at most $`x^{r-\epsilon_0}`$ and every subspace $`W\subset V^{\otimes2}`$ of dimension at most $`x^{j+o(1)}`$, suppose

(2.3)

```math
\#\{i:\operatorname{dist}((Pu_i)^{\otimes2},W)^2\le x^{-\alpha-\epsilon}\} \le x^{B+o(1)} .
```

The choices of $`P,W`$ may depend on all the columns. No normalization follows $`P`$. If

(2.4)

```math
c=\min(\nu,r-\delta)-\alpha>0,\qquad A-h-B+c>0,\qquad \nu+c-h-\alpha>0 ,
```

then no subspace $`L\subset V^{\otimes3}`$ of dimension at most $`x^{j+o(1)}`$ can satisfy $`\operatorname{dist}(u_i^{\otimes3},L+\mathcal I)\le x^{-20}`$ for every $`i`$ along such a sequence.

*Proof.* Put $`X_i=u_i^{\otimes3}`$ and $`S=\sum_D D_D`$. For distinct pairs the trace of $`D_D D_{D'}`$ is the trace of the product of the two partial traces on the common position, by summation in an orthonormal basis. Bounding one by its trace and the other by its operator norm gives

```math
\|\Pi_{\mathcal I}-S\|_F^2 =\dim\mathcal I-\operatorname{tr} S+ \sum_{D\ne D'}\operatorname{tr}(D_D D_{D'}) \le 6x^{h+\delta+o(1)}.
```

Let $`J_0,G`$ be the spectral projections of $`S`$ on $`(0,1/2)`$ and $`[1/2,\infty)`$. Then $`\operatorname{rank}J_0\le x^{j+o(1)}`$ and $`G\preceq2S`$. For $`L'=(1-\Pi_{\mathcal I})L+\operatorname{im}J_0`$ we have $`L+\mathcal I=L'\oplus\operatorname{im}G`$ orthogonally. Writing $`b_{i,D}=D_D(S|_{\operatorname{im}G})^{-1}GX_i`$, the assumed approximation gives

(2.5)

```math
X_i=l_i+\sum_D b_{i,D}+e_i,\quad l_i\in L',\quad \|e_i\|\le x^{-20}, \quad\sum_D\|b_{i,D}\|^2\le2\|GX_i\|^2 .
```

Indeed the sum of the $`b_{i,D}`$ is $`GX_i`$, and the sum of their squared norms is the inverse quadratic form of $`S`$ on this image. The residual $`e_i`$ is the orthogonal error for $`L+\mathcal I`$, so any smaller original error bound is preserved.

Group the values of $`\|GX_i\|^2`$ dyadically down to $`x^{-6}`$, pooling the smaller values. A largest class $`\mathcal C`$ has $`N=x^{A+o(1)}`$ members. Along a subsequence its upper cutoff is $`x^{-p+o(1)}`$, $`0\le p\le6`$. We claim $`p\le\alpha`$. The cubic Gram matrix on this class is the quadratic Gram matrix multiplied entrywise by $`(\langle u_i,u_t\rangle)_{i,t}`$. This positive, unital, trace-preserving map is self-adjoint for the trace pairing. It sends a rank $`k`$ projection to a positive contraction of trace $`k`$, so the sum of the largest $`k`$ eigenvalues cannot increase. Thus the optimal squared approximation error at rank $`\dim L'`$ for the squares is at most that for the cubes. The latter is at most $`Nx^{-p+o(1)}`$, using $`L'`$. If $`p>\alpha`$, Markov's inequality contradicts (2.3) with $`P=1`$. The pooled class is excluded, so every member has energy $`x^{-p+o(1)}`$.

For every unit vector $`v`$ and fixed $`0<Y<r-\delta+p-\alpha`$ we have

(2.6)

```math
\#\{i\in\mathcal C:|\langle u_i,v\rangle|^2\ge x^{-Y}\} \le x^{B+o(1)}.
```

Contract (2.5) against $`v`$ in position three. The images of $`L'`$ and the $`12`$ term together cost at most $`x^{j+o(1)}`$ dimensions. For $`D=13,23`$ the contraction $`T_{D,v}:Q_D\to V`$ has squared Frobenius norm at most $`x^{\delta+o(1)}`$ by the partial trace bound. Project off the first $`\lfloor x^{r-2\epsilon_0}\rfloor`$ left singular directions of each map, or all if fewer. The common remaining projection $`P`$ has corank at most $`x^{r-\epsilon_0}`$ and $`\|PT_{D,v}\|_{\rm op}^2\le x^{\delta-r+2\epsilon_0+o(1)}`$. The same bound holds with an identity in the free position. Apply $`P^{\otimes2}`$ to the output and divide by $`\langle u_i,v\rangle`$. Write $`T_v`$ for contraction in the third position on the full tensor product. All counted indices use the common space

```math
W_v=P^{\otimes2}\big(T_v L'+Q_{12}\big),\qquad \dim W_v\le\dim L'+\dim Q_{12}\le x^{j+o(1)} .
```

The other two pairs contribute to the error only. Thus

```math
\operatorname{dist}((Pu_i)^{\otimes2},W_v)^2 \ll x^{Y+\delta-r+2\epsilon_0-p+o(1)}+x^{Y-40}.
```

Since $`Y\le1`$, taking $`\epsilon_0>0`$ sufficiently small proves (2.6) by (2.3).

Write $`a_{it}=|\langle u_i,u_t\rangle|^2`$. Fix $`0<y<\min(\nu,r-\delta+p-\alpha)`$ and $`\eta>0`$. After discarding $`o(N)`$ indices we have, on the remaining set $`\mathcal C'`$,

(2.7)

```math
\sum_{t\in\mathcal C':\,a_{it}\ge x^{-y}} a_{it}\le x^{B-y+\eta} \qquad(i\in\mathcal C').
```

Otherwise a positive fraction of the original rows violate the inequality along a subsequence. Grouping first by a dyadic interval carrying the largest mass, then by the number of entries there, gives $`x^{A-o(1)}`$ centres, each with $`x^{F+o(1)}`$ neighbours at scale $`x^{-z+o(1)}`$. Passing to limits gives $`0\le z\le y`$ and $`F-z\ge B-y+\eta`$. Draw $`M=\lceil x^{y-z}\rceil`$ independent uniform centres with replacement. Any point has at most $`x^{A-\nu+z+o(1)}`$ incident centres by the covariance bound, so its expected number of hits is $`o(1)`$ uniformly. Its chance of a hit is at least half this expectation. Some draw therefore covers at least $`x^{F+y-z-o(1)}\ge x^{B+\eta-o(1)}`$ distinct points.

Give the draws independent random signs and let $`w`$ be the signed sum of the centre vectors. For each covered point, conditioning on all signs except one incident sign gives probability at least $`1/2`$ that $`|\langle u_t,w\rangle|\ge x^{-z/2-o(1)}`$. Since $`\mathbb E\|w\|^2=M`$, imposing $`\|w\|^2\le4M`$ still leaves probability at least $`1/4`$. By averaging, one nonzero $`w`$ works for a quarter of the covered points. Its unit direction contradicts (2.6) for any $`Y`$ strictly between $`y`$ and $`r-\delta+p-\alpha`$.

Finally split the quadratic Gram matrix $`(a_{it})_{i,t\in\mathcal C'}`$ at $`x^{-y}`$. The large entries give operator norm at most $`x^{B-y+\eta}`$ by (2.7), and the remaining matrix has squared Frobenius norm at most $`x^{-y}\sum_{i,t}a_{it}\le x^{2A-\nu-y+o(1)}`$. Testing against projections of rank at most $`x^{h+o(1)}`$ and using $`G\preceq2S`$ yields

```math
\begin{aligned} x^{A-p+o(1)} =\sum_{i\in\mathcal C'}\|GX_i\|^2 &\le2\sum_D\sum_{i\in\mathcal C'}\|\Pi_{Q_D}u_i^{\otimes2}\|^2\\ &\le x^{\max\{h+B-y+\eta,\,A+(h-\nu-y)/2\}+o(1)} . \end{aligned}
```

Both bounds concern the same energy class. Since $`p+c\le\min(\nu,r-\delta+p-\alpha)`$, let $`y\uparrow p+c`$ and $`\eta\downarrow0`$ in the exponent inequality. We obtain $`0\ge\min\{A-h-B+c,(\nu+c-h-p)/2\}`$, contradicting (2.4) and $`p\le\alpha`$. ∎

### 2.2 Counting columns close to a quadratic space

Write $`m_k(I)=\operatorname{rank}(Z_i^{\otimes k})_{i\in I}`$. Completing $`t`$ to a basis of the real space with $`d-1`$ columns, subtracting $`t`$ and dividing each by its prime gives $`(d-1)(a-r-o(1))\log x\le Cx`$ by weak stability. In particular the extra columns needed for spanning are polynomially many.

**Lemma 2.3 (Linear separation).** Under (2.1), for every fixed $`0<\epsilon<r`$, on any polynomial-size set $`I`$ of at least $`\lceil x\rceil`$ indices the sum of squared distances of $`Z_i`$ to any space of dimension at most $`x^{r-\epsilon}`$ is $`\gg |I|`$.

*Proof.* Sample $`z\in\Lambda^*`$ with weight $`e^{-\pi\|z\|^2/9}`$. Poisson summation gives atom masses at most $`3^{-d}/\det\Lambda`$ and, by completing the square and maximizing the translated Gaussian sum at zero, $`\mathbb E e^{s\langle z,v\rangle}\le e^{9s^2\|v\|^2/(4\pi)}`$. With probability $`1-o(1)`$ all pairings with the tested and extra spanning columns have magnitude at most $`3\log x`$ times the column length, hence below $`p_i/3`$, and $`|\langle z,t\rangle|\le e^{(C+1)x}`$. On this event equal labels force equal pairings and hence equal $`z`$. Distinct labels can agree in only $`O(x/\log x)`$ tested coordinates, since the corresponding primes divide their difference. Thus the integer rows are separated by at least $`0.9\sqrt{|I|}`$.

If the asserted sum were below a sufficiently small constant times $`|I|`$, replacing the columns by their nearest points in the space would change the row by at most $`0.1\sqrt{|I|}`$ with probability at least $`3/4`$, by the second moment bound. The approximating rows would give at least $`3^d/2`$ separated points of spacing $`0.7\sqrt{|I|}`$ in a ball of radius $`x^{r+o(1)}\sqrt{|I|}`$ in dimension at most $`x^{r-\epsilon}`$. The logarithm of the packing bound is $`O(x^{r-\epsilon}\log x)=o(d)`$. ∎

We record a normalization used twice below. For $`|I|=x^{A+o(1)}`$, $`A>1`$, project the columns successively off unit directions until the current $`Y_i=P_0 Z_i`$ satisfy

```math
\left\|\sum_{i\in I}\frac{Y_iY_i^\top}{x^{-4}+\|Y_i\|^2}\right\|_{\rm op} \le |I|x^{-r+\zeta}
```

for a small fixed $`\zeta>0`$. A maximizing direction decreases $`\sum_i\log(1+x^4\|Y_i\|^2)`$ by at least the displayed threshold while it is exceeded, so the corank is $`O(x^{r-\zeta}\log x)`$. By Lemma 2.3, fewer than $`\lceil x\rceil`$ images have length below $`x^{-1}`$. Discard these and put $`u_i=Y_i/\|Y_i\|`$. The covariance norm is now at most $`2|I|x^{-r+\zeta}`$.

**Lemma 2.4.** Under (2.1) with $`r=1`$, $`3<2a`$ and the cubic estimate of Lemma 1.3, if $`|I|=x^{A+o(1)}`$, $`1<A<2`$, then $`m_2(I)=x^{A+o(1)}`$.

*Proof.* First, for every $`\theta>0`$ some fixed $`k`$ gives $`m_k(I)\ge x^{A-\theta}`$. Here are details of the grouping argument, following the orthogonal comparison in [5, §8]. Normalize as above and set $`f_i=Y_i/\max(1,\max_{t\in I}\|Z_t\|)`$. On any batch of at least $`\lceil x\rceil`$ indices, the sum of squared singular values of the $`f_i`$ beyond rank $`\lfloor x^{1-\zeta}\rfloor`$ is at least the batch size times $`x^{-2-o(1)}`$. Indeed restore the discarded directions to a best approximating space and apply Lemma 2.3 with $`\epsilon=\zeta/2`$.

Choose $`\zeta`$ small, an integer $`q>1`$ with $`(A-1+\zeta)q/(q-1)<1`$, then $`\ell\ge q`$ large and $`\gamma>0`$ small so that $`b=2q/\ell+2\gamma`$ satisfies $`b+\zeta<\min(\theta,A-1)`$. For instance, with $`d_0=\min(\theta,A-1)-\zeta>0`$, choose $`\ell>\max(q,4q/d_0)`$ and $`0<\gamma<d_0/4`$. These parameters are fixed before $`x`$ tends to infinity. Write $`a_{it}=|\langle u_i,u_t\rangle|^2`$. In each row take the dyadic interval above $`x^{-A-2}`$ carrying most of $`\sum_t a_{it}^q\ge1`$. Grouping also by dyadic occupancy leaves $`x^{A-o(1)}`$ rows with a common interval $`[v,2v)`$ and occupancies in $`[M,2M)`$. Thus $`1\le\sum_t a_{it}^q\ll Mv^q\log x`$ and $`Mv\le x^{A-1+\zeta+o(1)}`$. Each centre $`t`$ belongs to the chosen interval of at most $`x^{A-1+\zeta+o(1)}/v\le x^{(A-1+\zeta)q/(q-1)+o(1)}=o(x)`$ rows.

Select centres independently with probability $`x^{-b}/M`$. Conditional on selecting an incident $`t`$, the expected sum of $`(a_{is}/a_{it})^q`$ over other selected $`s`$ is $`O(x^{-b}\log x)`$. With probability $`1-o(1)`$ this sum is at most $`x^{-b+\gamma}`$. Such a successful $`t=t(i)`$ is unique, so some choice gives at least $`x^{A-b-o(1)}`$ successful rows. Keep each centre's rows together, forming batches of size between $`\lceil x\rceil`$ and $`2\lceil x\rceil`$ and dropping an incomplete last batch. Give the retained centres independent signs and map the first $`\ell`$ factors by

```math
\sum_t\varepsilon_t e_{\mathrm{batch}(t)}(u_t^{\otimes\ell})^\top .
```

After division by $`\varepsilon_{t(i)}\langle u_i,u_{t(i)}\rangle^\ell`$, the image of $`u_i^{\otimes\ell}\otimes f_i`$ has expected squared error at most $`x^{(-b+\gamma)\ell/q}=o(x^{-2})`$, with a fixed power saving, from $`e_{\mathrm{batch}(t(i))}\otimes f_i`$. This uses cancellation of cross terms. More explicitly, put $`c_s=(a_{is}/a_{i,t(i)})^q`$ over the other selected centres. Since $`\ell/q\ge1`$,

```math
\|f_i\|^2\sum_s c_s^{\ell/q} \le \Big(\sum_s c_s\Big)^{\ell/q} \le x^{-2-\gamma\ell/q}.
```

This power saving also absorbs the $`o(1)`$ in the lower tail estimate. Fix signs attaining the total error bound. The ideal matrix is an orthogonal sum over batches. At half the number of batches times $`\lfloor x^{1-\zeta}\rfloor`$ ranks, at least half the batches retain their stated tail bound, contradicting that error if the actual rank is so small. Consequently $`m_{\ell+1}(I)\ge x^{A-b-\zeta-o(1)}`$.

Now suppose $`m_2(I)\le x^{j_0}`$ with $`1<j_0<A`$. Choose $`j_0<A_0<A`$ and fix $`k,\kappa>0`$ so any $`\lceil x^{A_0}\rceil`$ tested columns have $`m_k\ge x^{j_0+2\kappa}`$ by the preceding argument. Fix $`0<\lambda<\kappa/k`$. At a current square rank bound $`x^j`$, $`1\le j\le j_0`$, the cubic estimate gives $`m_3\le x^{j+\lambda/2}`$. Let $`U`$ be the row space on the current indices, with products taken coordinatewise and spanned linearly, so $`\dim U^s=m_s`$. Maximize $`x^\lambda\dim B-\dim BU`$ over $`B\subset U^2`$. Comparison with $`U^2`$ gives $`\operatorname{codim}_{U^2}B\le x^{j-\lambda/2}`$. For every multiplier space $`D`$, $`\dim DBU\le x^\lambda\dim DB`$. Indeed, when adding a basis vector $`v`$ to $`D_0`$, put $`B'=\{b\in B:vb\in D_0B\}`$. The two increments are at most $`\dim BU-\dim B'U`$ and exactly $`\dim B-\dim B'`$, respectively, and maximality gives their comparison. Hence $`\dim BU^k\le x^{k\lambda}\dim B`$. A generic element of $`B`$ is nonzero on its entire support, so the $`k`$-th rank there is at most $`x^{j+k\lambda}`$. This support has fewer than $`\lceil x^{A_0}\rceil`$ indices. On its complement the square rank is at most $`x^{j-\lambda/2}`$. Reapply the cubic bound at each step. After a fixed number of steps the exponent is below one, contradicting linear separation on the remaining $`x^{A+o(1)}`$ columns since a generic contraction gives $`m_1\le m_2`$. ∎

**Lemma 2.5 (Transfer to a lattice quotient).** Under (2.1) let $`P`$ be an orthogonal projection of corank $`o(d)`$. For any fixed $`M>0`$ there is a surjection $`T`$ with $`\dim\ker T=o(d)`$, $`\|T\|_{\rm op}\le x^{o(1)}`$ and $`\|T|_{\ker P}\|_{\rm op}\le x^{-M}`$ such that $`T\Lambda,Tt,TZ_i`$ still satisfy (2.1). With the tensor product input of Theorem 2.1, take $`\dim W\le x^{j+o(1)}`$, $`j\ge1`$, $`\epsilon>0`$ fixed and $`M>10+\epsilon`$. The indices satisfying

(2.8)

```math
\operatorname{dist}((PZ_i)^{\otimes2},W)\le x^{a-\epsilon}
```

have square rank at most $`x^{j+o(1)}`$ in that new table. For $`r=1,\ 3<2a,\ j<2`$, assuming Lemma 1.3, their number is at most $`x^{j+o(1)}`$.

*Proof.* Put $`F=\ker P`$, $`f=\dim F`$, $`\xi=\sqrt{\max(1,f)/d}`$. Scale $`F,F^\perp`$ by $`x^{-M},x^\xi`$ respectively. In the scaled lattice take a saturated sublattice of minimum covolume, allowing the zero lattice. A minimum exists by discreteness in each exterior power. Its rank $`k`$ satisfies $`1\ge x^{\xi k-(M+\xi)f}`$ by the product of the smallest singular values and original weak stability. Thus $`k=o(d)`$. Project off its span. The quotient is a lattice and is weakly stable by the covolume ratio for preimages. The composite map $`T`$ has norm $`x^{o(1)}`$ as an upper bound and $`\|T|_F\|\le x^{-M}`$. We have $`TZ_i-Tt\in p_i T\Lambda`$ on the whole table. If $`Tt=0`$, all $`TZ_i`$ vanish by shortness, contradicting spanning and positive rank.

Write $`Y_i=TZ_i`$. Applying $`T^{\otimes2}`$ to nearest points in $`W`$ gives $`Y_i^{\otimes2}=C_i+E_i`$, with $`\|C_i\|\le x^{2r+o(1)}`$, $`\|E_i\|\le x^{a-\epsilon+o(1)}`$ and $`\operatorname{rank}(C_i)_i\le x^{j+o(1)}`$. Here replacing $`TPZ_i`$ by $`TZ_i`$ in the square costs only $`O(x^{2r-M+o(1)})`$. If the square rank had a fixed exponent excess, append $`l=\lceil x^{j+\eta}\rceil`$ independent squares to $`(Tt)^{\otimes2}`$ for some smaller fixed $`\eta>0`$. Subtracting this first vector and dividing each appended column by its prime gives independent lattice vectors in $`(T\Lambda)^{\otimes2}`$. Thus the original volume is at least $`x^{(a-o(1))l}`$. In the exterior expansion at most $`o(l)`$ factors can be $`C_i`$, giving an upper bound $`e^{O(x)}2^l x^{(a-\epsilon+o(1))l}`$, a contradiction. For the last assertion a violation would furnish $`\lceil x^{A'}\rceil`$ indices with $`j<A'<2`$, contradicting Lemma 2.4 in the new table. ∎

### 2.3 Three compressed factors and the column bound

**Lemma 2.6.** Under (2.1) use dual rounding and tensor product stability as in Theorem 2.1. For $`s=\lceil x^\beta\rceil`$, $`\beta>0,\ 3r+\beta<2a`$, every three real maps to $`\mathbb R^s`$ and every polynomial-size $`I`$ satisfy

(2.9)

```math
\operatorname{rank}(R_1Z_i\otimes R_2Z_i\otimes R_3Z_i)_{i\in I} \le x^{1+\beta+o(1)} .
```

*Proof.* Start at maximum rank. Holding the other maps fixed, round the first and then the second group of rows into $`\Lambda^*`$ by [5, (19)]. At each step the matrix family is linear in that group and its maximum rank is at least the current rank. Testing $`t,Z_i`$ retains the rank up to a factor $`x^{o(1)}`$ and gives integral outputs $`U_i=U+p_i h_i,\ V_i=V+p_i k_i`$, where $`U,V`$ are the label images of length at most $`e^{O(x)}`$, and $`\|U_i\|,\|V_i\|\le x^{r+\beta/2+o(1)}`$.

In $`\mathbb Z^{s^2}`$ remove the rational span of $`U\otimes V`$, possibly zero. Fix $`0<2\sigma<2a-3r-\beta`$. While the orthogonal quotient has a rank $`l>0`$ sublattice of covolume below $`x^{-\sigma l}`$, adjoin its lifts to the removed lattice and saturate. The removed covolume starts at most $`e^{O(x)}`$, decreases by the indicated factor and stays at least one. Thus the final removed space has dimension $`O(1+x/\log x)`$ and the remaining projection $`R`$ makes $`\mathcal B=x^\sigma R\mathbb Z^{s^2}`$ weakly stable.

Now $`b_i=x^\sigma R(U_i\otimes V_i)/p_i\in\mathcal B`$. In $`\mathcal B\otimes\Lambda`$, modulo $`p_i`$, $`b_i\otimes Z_i`$ equals

```math
x^\sigma R(h_i\otimes V+U\otimes k_i)\otimes t .
```

Indeed the term involving $`h_i\otimes k_i`$ still contains $`p_i`$ after division. The corrections lie in the integer span of the $`2s`$ vectors obtained by varying $`h_i,k_i`$ through coordinate vectors one at a time. Take a maximal independent subfamily of these generators, of volume at most $`e^{O(xs)}`$, and extend with independent true columns $`b_i\otimes Z_i`$. Each appended length is at most $`x^{3r+\beta-a+\sigma+o(1)}\le p_i x^{-\sigma}`$. Subtracting the full integral corrections preserves the wedge, and division by the primes leaves lattice vectors. Weak stability bounds the number appended by $`O(xs/\log x)`$. Only now apply $`R_3`$. Restoring the removed space tensored with $`\mathbb R^s`$ adds at most $`O(s+xs/\log x)`$ dimensions. Undoing the rank loss proves (2.9). ∎

*Proof of Theorem 2.1.* A violation supplies $`\lceil x^A\rceil`$ test columns for some fixed $`11/2-2a<A<2`$. Choose

```math
\alpha=4-2a,\qquad \tfrac12<\beta<2a-3,\qquad j=1+\beta,\qquad j+\alpha<A.
```

This is possible since $`\alpha<1/2`$ and $`A>3/2+\alpha`$. Choose small fixed $`\delta>0`$, then $`0<2\zeta<\min(\delta,\beta)`$. Use the normalization after Lemma 2.3, denoting the resulting unit vectors by $`\widetilde u_i`$. The rank bound (2.9) survives common projection, restriction of indices and nonzero column scalings by composition of maps and multilinearity. Since $`3\beta>j`$, the bounded decomposition of Input 1.4 at error $`x^{-100}`$ gives a common cubic space of dimension at most $`x^{j+o(1)}`$, at most $`x^{1+o(1)}`$ quadratic generators per pair, and at most $`x^{1-\beta+o(1)}`$ linear generators per position. All generators and coefficients have polynomial norm.

Project off the linear generators in every position. For each matrix $`M_D`$ of quadratic generators write, with $`P_1`$ the current remaining projection inside $`\operatorname{im}P_0`$,

```math
N_D=P_1^{\otimes2}M_D,\qquad H_D=N_D(N_D^\top N_D+\mu I)^{-1}N_D^\top,\qquad \mu=x^{-2C_1-200},
```

where $`x^{C_1}`$ bounds the stacked coefficient norms. Whenever a partial trace of $`H_D`$ has norm above $`x^\delta`$, project off a maximizing direction in every position. The potential $`\sum_D\log\det(I+\mu^{-1}N_D^\top N_D)`$ starts at most $`x^{1+o(1)}`$ and drops by at least $`x^\delta`$ per step. Indeed, for the offending slot alone let $`E`$ project onto the removed direction in that slot, with identity in the other. The determinant ratio after removal is $`\det(I-EH_DE)`$ by the determinant lemma, and its negative logarithm is at least $`\operatorname{tr}(EH_D)>x^\delta`$. The other removals cannot increase the potential. At termination take $`Q_D`$ to be the spectral space of $`H_D`$ for eigenvalues at least $`1/2`$. Its projector is bounded by $`2H_D`$, and $`\|(1-\Pi_{Q_D})N_D\|_{\rm op}\le\sqrt\mu`$.

These additional deletions have total dimension $`x^{1-\beta+o(1)}+x^{1-\delta+o(1)}`$ as an upper bound. Multiplying by the initial covariance norm gives $`o(n)`$ lost squared length. Discard the $`o(n)`$ images of length below $`1/2`$ and normalize again. The resulting $`u_i=P_*Z_i/\|P_*Z_i\|`$, $`P_*=P_1P_0`$, have $`\nu=1-\zeta`$. The projected cubic space and the $`Q_D`$ give the approximation in Proposition 2.2 with $`h=1`$, since the discarded generator error per pair is at most $`x^{C_1}\sqrt\mu`$ and cubic renormalization costs at most eight.

For every $`P`$ in (2.3), the nested projection $`PP_*`$ has corank $`o(d)`$. Multiplying the square back by $`\|P_*Z_i\|^2`$ converts the distance bound to $`x^{2-\alpha/2-\epsilon/2+o(1)} =x^{a-\epsilon/2+o(1)}`$. Lemma 2.5 therefore supplies (2.3) with $`B=j`$. The three margins in (2.4) are

```math
1-\delta-\alpha,\qquad A-j-\alpha-\delta,\qquad 1-\zeta-\delta-2\alpha .
```

They are simultaneously positive for sufficiently small fixed choices, which proves the theorem. ∎

**Corollary 2.7.** With the inputs of Theorem 2.1, let $`11/6<a<2`$ and take $`x^{a+o(1)}`$ distinct primes $`p_i\ge x^{a-o(1)}`$. There is no sequence of integer tables $`(q,(z_i(q))_i)_{q\in Q}`$ of rank at most $`x^{1+o(1)}`$ with distinct labels, $`\log|Q|\ge x^{1-o(1)}`$, $`|q|\le e^{Cx}`$, $`|z_i(q)|\le x^{1+o(1)}`$, and $`z_i(q)\equiv q\pmod{p_i}`$.

*Proof.* Use the covariance construction of [5, §4.1]. Its slice parameter is at least $`x^{-o(1)}`$ by the affine dimension and label count. It retains $`Q_1`$ with $`\log|Q_1|\ge\frac12\log|Q|`$ and scales the covariance norm by at most $`x^{o(1)}`$ for weak stability. In the dual of the lattice generated by the actual row differences, the coordinate functionals span, the label functional is nonzero, and their congruences hold on every generator. Equal entry rows would force the product of the primes to divide a label difference smaller in magnitude than that product. Thus a basis of the entry functionals in their span already separates the rows. It has at most $`d`$ elements, each taking polynomially many integer values on differences from a fixed row. Hence $`\log|Q_1|\ll d\log x`$, as needed for $`r=1`$. Now $`a>11/2-2a`$ contradicts (2.2). ∎

For $`a=1.85`$ the column exponent is at most $`1.80`$. At $`A=a=11/6`$ the middle margin tends only to zero. The high-dimensional exclusion by itself supplies no construction of such tables from general lists.

**Remark 2.8 (Lower dimensions).** For $`r=1-\rho<1`$, the cubic estimate costs an extra $`\rho`$ in the exponent, so the arbitrarily small step in Lemma 2.4 is unavailable. A comparison illustrates the need for separate local counts. Take $`A=a=2-\sigma`$, $`0\le\rho\le\sigma/2`$. Suppose a count at dimension exponent $`j>3/2`$ is available with $`B=j+\tau+\rho/2+\sigma`$ and $`\tau=(2+158\rho)/31`$. Using the entire space in (2.6) charges $`B`$ for each direction. Truncating it first can reduce this charge, but if the final quadratic approximation still uses dimension exponent $`j`$, the comparison with this count still needs $`B<A`$. At $`\rho=\sigma/2`$ even that condition requires $`2/31+595\sigma/124<1/2`$, or $`\sigma<54/595`$. This is a restriction on the displayed choice of count. The local estimates below use additional quartic rank information.

## 3 Local counts from quadratic and quartic ranks

Here $`p=\rho`$, $`r=1-p`$, $`\theta=10^{-8}`$ and $`\lambda=.0075`$. We use two choices of $`W`$, with $`\tau=5p+W+200\theta`$ in each case.

(3.1)

```math
\begin{aligned} W_0&=2/31-p/2+.0026/99.2 &&(.043\le p\le .056),\\ W_1&=2/31-p/2-.000945 &&(.053\le p\le .056). \end{aligned}
```

The distinction between the two counts will matter. Shortening the columns themselves gives both rank bounds below. Shortening their squares initially gives only the quadratic bound.

### 3.1 A rank obstruction for real columns

Write $`m_k=\dim\operatorname{span}\{X_i^{\otimes k}\}`$ for the columns under consideration. We require separation in the sense of [5, (7)]. For each fixed $`0<\xi<r`$ there is a constant $`c_\xi>0`$ such that every set $`I`$ of at least $`x`$ indices and every real subspace $`E`$ of dimension at most $`x^{r-\xi}`$ satisfy

(3.2)

```math
\sum_{i\in I}\operatorname{dist}(X_i,E)^2\ge c_\xi |I| .
```

**Proposition 3.1.** For either choice in (3.1), let $`t\ge\tau-10\theta`$ be fixed. Suppose $`n=x^{1+t+o(1)}`$ real columns satisfy (3.2), with rank and maximum length at most $`x^{r+o(1)}`$. For all sufficiently large $`x`$ the following bounds cannot hold together.

(3.3)

```math
m_2\le x^{1+\theta/2},\qquad m_4\le x^{1+p+\theta/2}.
```

*Proof.* Assume both bounds along a sequence tending to infinity. Discard the fewer than $`x`$ zero columns. For $`W_0`$ we use the whole remaining set. For $`W_1`$ we first make the following choice.

**Support and complement.** Let $`U`$ be the row space, with products of spaces denoting the span of coordinatewise products. Then $`\dim U^k=m_k`$. Maximize $`x^\lambda\dim B-\dim BU`$ over subspaces $`B\subseteq U^3`$. Comparison with $`U^3`$ gives $`\operatorname{codim}_{U^3}B\le x^{-\lambda}m_4`$. Also $`\dim ABU\le x^\lambda\dim AB`$ for every multiplier space $`A`$. Indeed, when adjoining a basis vector $`a`$ to $`A_0`$, put $`B'=\{b\in B:ab\in A_0B\}`$. The increment for $`AB`$ is $`\dim B-\dim B'`$, and that for $`ABU`$ is at most $`\dim BU-\dim B'U\le x^\lambda(\dim B-\dim B')`$. Thus $`\dim BU^k\le x^{(k-1)\lambda}m_4`$.

Keep the larger of the support $`\{i:b_i\ne0\text{ for some }b\in B\}`$ and its complement, fixing the case along a subsequence. On the support a single $`b\in B`$ is everywhere nonzero, by avoidance of finitely many proper hyperplanes. Multiplication by $`b`$ therefore preserves the restricted rank. Also $`m_3\le m_4`$ by multiplying by a row in $`U`$ nonzero on all remaining coordinates. On the complement, restriction kills $`B`$. Consequently the bounds $`m_k\le x^{1+d_k+\theta/2}`$ on the chosen set hold with

(3.4)

```math
\begin{aligned} \text{support}\quad &d_2=0,\quad d_3=d_4=p,\\ &d_k=p+(k-1)\lambda\quad(5\le k\le13),\\ \text{complement}\quad &d_2=0,\quad d_3=p-\lambda,\quad d_4=p . \end{aligned}
```

Each case keeps $`x^{1+t+o(1)}`$ columns satisfying (3.2). For $`W_0`$ only degree two needs regularization, with $`d_2=0`$.

**Simultaneous projection and reconstruction.** The following preparation also works using only $`m_2`$ in (3.3). Remove common first-degree directions by orthogonal projection $`P`$. At each stage form the matrices $`A_k`$ with columns $`x^{200}(PX_i)^{\otimes k}`$ for the indicated degrees, and put $`D_k=I-(I+A_kA_k^*)^{-1}`$. We can obtain, for every slot $`j`$,

(3.5)

```math
\|\operatorname{Tr}_{\ne j}D_k\|\le x^{p+d_k+2\theta},\qquad \Big\|\sum_i u_i u_i^*\Big\|\le x^{t+Q},\qquad Q=p+4\theta ,
```

where the sum uses $`u_i=PX_i/\|PX_i\|`$ for $`\|PX_i\|\ge x^{-1}`$.

Indeed, the potential $`\log\det(I+A_kA_k^*)`$ starts at $`O(x^{1+d_k+\theta/2}\log x)`$. Removing a subspace with projection $`J`$ in its target decreases this by $`-\log\det((I-D_k)|_{\operatorname{im}J})\ge\operatorname{tr}(JD_k)`$, where the restriction denotes compression, by the Schur complement. Remove a violating eigenvector in the offending slot, then in every other slot and degree. All potentials decrease weakly. For the second bound use $`\sum_i\log(1+x^4\|PX_i\|^2)`$ on all columns. Removing a violating unit direction decreases this by at least $`x^{t+Q}/(1+x^{-2})`$, by $`-\log(1-s)\ge s`$. The number of removed directions is at most

```math
O(x^{r-3\theta/2}\log x)+x^{r-4\theta+o(1)}=o(x^{r-\theta}).
```

By separation fewer than $`x`$ columns fall below the length cutoff. Discard them. Since $`\|(I+A_kA_k^*)^{-1}A_k\|\le 1/2`$ and $`k\le13`$, we have $`\|(I-D_k)u_i^{\otimes k}\|\le x^{-100}`$. Projection and individual rescaling preserve the rank upper bounds.

Call a nonempty group $`G`$ successful if all its $`u_i`$ have squared distance at most $`x^{-2r-\theta}`$ to one space of dimension at most

(3.6)

```math
\min\{x^{r-2\theta},\,|G|x^{-p-100\theta}\}.
```

Remove successful groups while possible. If we cover at least $`x`$ indices, stop at the first such step. Before the last group the total dimension is at most $`x^{r-100\theta}`$. Add the last space and $`\ker P`$ within the original span. The resulting dimension is $`o(x^{r-\theta})`$, and rescaling gives squared errors $`x^{-\theta+o(1)}`$, contradicting (3.2). Hence there is a remaining set $`S_0`$ of size $`x^{1+t+o(1)}`$ containing no successful group.

Starting from any subset of at least $`|S_0|/2`$ indices, temporarily discard $`o(|S_0|)`$ of them to obtain a set $`S`$. For $`c_i=u_i^{\otimes2}`$ and $`C=(c_i)_{i\in S}`$ we require

(3.7)

```math
c_i=C b_i+e_i,\qquad \|b_i\|^2+x^{100}\|e_i\|^2\le K=x^{-t+2\theta}.
```

To see this, recompute $`H=CC^*+x^{-100}I`$ and remove a column whenever $`c_i^*H^{-1}c_i>K`$. Each removal drops $`\log\det(I+x^{100}CC^*)`$ by at least $`K`$, so there are at most $`O(m_2\log x/K)=o(|S_0|)`$ removals. Take $`b_i=C^*H^{-1}c_i`$. All estimates below on $`S`$ are uniform over these starting sets.

**Angular bins and contraction.** For any unit $`v`$ split $`a_i(v)=|\langle v,u_i\rangle|^2\ge x^{-4}`$ into dyadic bins, splitting also at $`x^{-Z}`$ when a boundary $`Z`$ is used, with equality assigned to the larger values. In a nonempty bin $`G`$ write $`x^{-z}`$ for its lower end and $`x^{t+q}`$ for its mass $`\sum_{i\in G}a_i(v)`$. Thus

```math
\tfrac12 x^{t+q+z}\le |G|\le x^{t+q+z},\qquad q\le Q,\qquad M(f)=\sup_{v',G'}\{q'-(z'-f)_+\}.
```

In particular there is a bin with $`q-z\ge-\theta`$. Indeed $`\operatorname{tr}((CC^*)^2)\ge |S|^2/m_2`$, so some $`v=u_l`$ has $`\sum_{i\in S}a_i(v)^2\ge |S|/m_2`$. The omitted part contributes at most $`|S|x^{-8}`$, and there are $`O(\log x)`$ bins.

Say that precision $`A`$ at dimension exponent $`f`$ means a common space of dimension at most $`x^{f+o(1)}`$ with pointwise squared error at most $`x^{-A+o(1)}`$. For $`0\le f\le .9,\ z\le .70`$, one has

(3.8)

```math
A=f-z-M(f)-3\theta .
```

Take the leading $`\lceil x^f\rceil`$ eigenvectors of $`\sum_{a_i(v)\ge x^{-f}}a_i(v)u_i u_i^*`$. For a perpendicular unit vector $`h`$, the contribution of these indices to $`\sum_i a_i(v)a_i(h)`$ is at most their mass times $`x^{-f}`$. Where $`a_i(v)<x^{-f}\le a_i(h)`$ use $`x^{-f}a_i(h)`$, and where both are small use half the sum of their squares. Binning each direction gives a total at most $`x^{t-f+M(f)+o(1)}+|S|x^{-8}`$. Write $`E_f`$ for the space just selected. For each target $`i`$ with nonzero residual take the particular unit vector

```math
h=\frac{(I-\Pi_{E_f})u_i}{\|(I-\Pi_{E_f})u_i\|}.
```

The preceding estimate holds uniformly over all such $`h`$, and $`\langle u_i,h\rangle=\operatorname{dist}(u_i,E_f)`$. Contract (3.7) against $`h\otimes v`$ and apply Cauchy–Schwarz. Dividing by $`a_i(v)`$ gives (3.8), since $`M(f)\ge-\theta`$. A zero residual needs no estimate. The approximating space stays fixed as the test direction changes.

For $`z\le .70`$ and $`f\ge z`$, take any regularized degree $`k`$. All degrees $`2\le l\le k`$ are then available with $`d_l\le d_k`$. The new dimension exponent and precision are as follows, with precision capped at $`10`$.

(3.9)

```math
g=f+p+d_k+2\theta,\qquad A'=kA+(k-1)(f-z+d_k)-\sum_{l=2}^k d_l .
```

Indeed, with $`E`$ the current projection, set $`J=I-(I-E)^{\otimes k}`$. By (3.5) the trace of $`D_kJD_k`$ is at most $`k x^{g+o(1)}`$, by summing $`E`$ over slots. Its quadratic form on $`u_i^{\otimes k}`$ differs from one by at most $`x^{-kA+o(1)}+O(x^{-100})`$. Keep the spectrum above $`1/2`$. For $`l=k,\ldots,2`$, apply $`T_l=(I^{\otimes(l-1)}\otimes v^*)D_l`$ to the preceding space and adjoin the leading $`\lceil x^g\rceil`$ left singular directions of the full map $`T_l`$, or all if fewer. The remaining squared operator norm is at most $`x^{p+d_l+2\theta-g}`$ by the partial trace bound and $`D_l^2\preceq D_l`$. The true image is $`\langle v,u_i\rangle u_i^{\otimes(l-1)}+O(x^{-100})`$. Each step thus gains $`f-z+d_k-d_l\ge0`$ in precision. This proves (3.9). Negative initial precision can be replaced by zero, and we stop as soon as the required precision is reached.

**The support for $`W_1`$.** Put $`v_0=W+2p-12\lambda`$, $`\alpha=25/13`$. Start with the bin satisfying $`q-z\ge-\theta`$. Use (3.8) at $`f=v_0+q+z`$, then (3.9) at $`k=13`$. Since $`\sum_{l=2}^{13}d_l=11p+72\lambda`$, this gives

```math
\begin{aligned} g&=W+4p+q+z+2\theta,\\ A'&=25(v_0+q)+12d_{13}-(11p+72\lambda)-13M(f)-39\theta . \end{aligned}
```

At both endpoints of the $`W_1`$ interval, $`(25v_0+12d_{13}-11p-72\lambda-2r)/13>.00198`$. Thus if $`M(f)\le\alpha q+.0017`$ we obtain a successful group, since $`g\le t+q+z-p-188\theta`$ and $`g<r-2\theta`$ in the range checked below. Failure gives a successor bin with

```math
q'-(z'-f)_+>\alpha q+.0017,\qquad z'\le z+v_0+q'-(12/13)q .
```

For the first six input bins, numbered $`0`$ to $`5`$, summation gives $`z\le p+6\theta+5v_0+(18/13)Q<.43`$, since $`q_0\ge-\theta`$ and $`q\le Q`$. Hence $`z<f<.54`$ and $`g<.74`$ at each use. Yet $`q_6>-\alpha^6\theta+.0017(\alpha^6-1)/(\alpha-1)>Q`$. This eliminates the support case.

**Uniform control of the larger angles.** We give the calculation also for a later application using only the quadratic bound in (3.3) for $`.055\le p\le .056`$. That case uses the entire set without the support split. In the table $`b_0`$ is the saving in $`d_3`$ when a fourth-degree step is used.

```math
\begin{array}{lccccc} \text{case} & W & b_0 & Z & f_{\max} & \text{degrees in order}\\ \hline \text{first interval} & W_0 & 0 & .160 & .112 & 2,2,2,2\\ \text{complement} & W_1 & \lambda & .165 & .112 & 4,4\\ \text{quadratic only} & W_1 & 0 & .110 & .040 & 2,2,2,2\\ \end{array}
```

Set

```math
h=\frac{2r-31W-11p-5b_0+160\theta}{15},\qquad H_c=h+.000070,\qquad H'=H_c+30\theta .
```

Begin with $`q\ge H_c,\ z\le Z`$. From $`f=W+q+z`$ the indicated steps give dimension exponent at most $`f+4p+8\theta`$ and precision at least

```math
31(W+q)+11p+5b_0-16M(f)-48\theta .
```

Indeed the degree two update is $`2A+f-z`$, and the degree four update on the complement is $`4A+3(f-z)+p+\lambda`$. If $`M(f)\le h+(31/16)(q-h)`$, the precision is at least $`2r+112\theta`$. The dimension exponent is at most $`t+q+z-p-182\theta`$. Thus in the absence of success there is a bin with $`q'-(z'-f)_+>h+(31/16)(q-h)`$. In particular

```math
q'-h>(31/16)(q-h),\qquad z'-\tfrac{16}{15}(q'-h)\le z-\tfrac{16}{15}(q-h)+W+h .
```

These choices use the supremum at finite $`x`$, so no attainment is needed. Put $`z_*=Z+9(W+h)+(16/15)(Q-h)`$. The following bounds follow by substitution at the two endpoints in each row, since the expressions are affine in $`p`$.

```math
\begin{aligned} h+(31/16)^{10}(H_c-h)-Q&>.0049,& z_*&<.65,\\ r-2\theta-W-Q-z_*-4p-8\theta&>.005,& H_c-Q+Z-f_{\max}&>.0013 . \end{aligned}
```

Thus the first ten inputs have $`z\le z_*`$ and admissible dimensions, and the tenth successor contradicts $`q'\le Q`$. We have $`q\le H_c`$ for $`z\le Z`$, and $`M(f)\le H_c`$ for $`0\le f\le f_{\max}`$, using $`Q-Z+f_{\max}`$ on the other bins. In particular on each bin with $`z\le Z`$, uniformly over this range of $`f`$, we can achieve

(3.10)

```math
\operatorname{dist}(u_i,E_f)^2\le x^{-f+z+H'+o(1)},\qquad \dim E_f\le x^{f+o(1)} .
```

**A common centre for two contractions.** For the first two rows let $`H_2=CC^*`$ and let $`\Pi_4`$ be the orthogonal projection onto the span of $`c_i\otimes c_i`$, $`i\in S`$. Let $`B`$ project onto a dyadic spectral band of $`H_2`$ with eigenvalues $`x^{t+\ell+o(1)}`$ carrying trace $`|S|x^{-o(1)}`$. The spectrum below $`x^{t-1}`$ has negligible trace by $`m_2`$, and the rest splits into $`O(\log x)`$ bands. Passing to a subsequence gives $`\ell\ge-\theta/2`$. Write

```math
b_l'=Bc_l,\qquad N_{il}=\langle c_i,b_l'\rangle,\qquad R_l=(I\otimes (b_l')^*)\Pi_4 .
```

Here the two tensor factors for $`R_l`$ are both quadratic spaces. By (3.3),

```math
\sum_l\|R_l\|_F^2=\operatorname{tr}\big(\Pi_4(I\otimes BH_2B)\big) \le |S|x^{p+\ell+\theta/2+o(1)} .
```

Commutation gives $`\sum_i a_i(u_l)N_{il}=\sum_i|N_{il}|^2\le x^{t+\ell+o(1)}`$. Summing over $`l`$ gives $`\operatorname{tr}(BH_2^2)=|S|x^{t+\ell+o(1)}`$. Excluding centres with $`\|R_l\|_F^2>x^{p+\ell+2\theta}`$ loses a vanishing fraction of this total. For some remaining centre $`v=u_l`$, $`\sum_i a_i(v)|N_{il}|\ge x^{t+\ell-o(1)}`$, still summing over $`S`$.

Bin both quantities with cutoff $`x^{-4}`$ and retain a principal joint bin of size $`x^{F+o(1)}`$ with exponents $`z,y`$ for $`a_i(v),|N_{il}|`$, respectively. The discarded products sum to at most $`2|S|x^{-4}`$. Taking limiting exponents gives

```math
F\ge t+\ell+z+y,\qquad F-2y\le t+\ell,\qquad 0\le z\le y,\qquad \ell+y\le F-t-z\le q .
```

Here $`q`$ refers to the containing angular bin. First $`q\le Q`$ forces $`z<Z`$, then $`q\le H_c`$ yields $`z\le y\le H_c+\theta/2`$. Set $`f=W+p+\ell+z+y`$. Then $`z<f\le W+p+2H'<f_{\max}`$ by endpoint substitution.

Use (3.10) at $`j f/m`$, $`1\le j\le m=\lceil\log x\rceil`$. Take successive sums of the spaces, beginning at zero and finishing with the whole space at $`m+1`$. For the orthogonal increments $`P_j`$, $`\|P_j u_i\|^2\le x^{-(j-1)f/m+z+H'+o(1)}`$. In four slots retain the blocks whose indices sum to at most $`m`$. Their total dimension is at most $`x^{f+o(1)}`$. The omitted blocks are orthogonal, and their squared norms sum to at most $`x^{-f+4z+4H'+o(1)}`$, since the sum of the four shifted indices is at least $`m-3`$.

Apply $`R_l`$, then $`T_2`$, each time keeping the image space and the leading $`\lceil x^f\rceil`$ left singular directions. The identities $`R_l(c_i\otimes c_i)=N_{il}c_i`$ and $`T_2c_i=\langle v,u_i\rangle u_i+O(x^{-100})`$ cost $`2y`$ and $`z`$ in precision. The two squared operator norm bounds on the tails are $`x^{p+\ell+2\theta-f}`$ and $`x^{p+2\theta-f}`$. We obtain first-degree precision

```math
A_1=3W+p+2\ell-2z+y-4H'-4\theta .
```

Now use (3.9) in degrees $`2,2,2`$ for $`W_0`$, and $`4,2`$ for the complement. The final precision is at least

```math
\begin{aligned} &31W+19p+23\ell-16z+15y-32H'-32\theta+2b_0\\ &\qquad\ge31W+19p-33H'-44\theta+2b_0>2r+\theta . \end{aligned}
```

The last gap is at least $`.00027613`$ in the first row and $`.00143213`$ in the second. The final dimension exponent is at most $`f+3p+6\theta\le F-p-184\theta`$, and is below $`r-2\theta`$. This contradicts the defining property of $`S_0`$. ∎

### 3.2 Recovering quartic rank on a lattice

Use (2.1) with $`d=x^{r+o(1)}`$ and fixed $`a>r`$. We denote the common label by $`T`$, reserving $`t`$ for the size exponent. The inputs are Lemmas 2.3 and 2.5, the tangent kernel estimate 1.2, and weak stability of the second and fourth tensor powers from [4, Theorem 1.2] as in [5, §5.1].

**Proposition 3.2.** Under the above lattice hypotheses and inputs, let $`P_0`$ be an orthogonal projection of corank $`o(d)`$, and let $`\epsilon>0`$ be fixed. For either choice in (3.1), fewer than $`\lceil x^{1+\tau}\rceil`$ indices can satisfy

```math
\operatorname{dist}(P_0Z_i,E)\le x^{a/2-\epsilon}, \qquad \dim E\le x^{r-\epsilon}.
```

For $`W_1`$, if $`.055\le p\le .056`$ and $`0\le w=2r-a\le .00145`$, the same count holds for

```math
\operatorname{dist}((P_0Z_i)^{\otimes2},E_2)\le x^{a-\epsilon}, \qquad \dim E_2\le x^{1+o(1)} .
```

The spaces are common to all indices in each count.

*Proof.* We use $`t=\tau-5\theta`$. Throughout, a change of lattice acts on all spanning columns and the label. The map $`A`$ constructed in the proof of Lemma 2.5 compresses any prescribed $`o(d)`$ directions to operator norm at most $`x^{-100}`$, has norm at most $`x^{o(1)}`$, and loses $`o(d)`$ dimensions. The label stays nonzero, since otherwise all columns are prime multiples shorter than their primes and vanish in the new weakly stable lattice. On every new table the polynomial-size test sets satisfy (3.2) by Lemma 2.3.

**Divisibility before the volume comparison.** Write $`Y_i,\Gamma,T'`$ for columns, lattice and label in any such table. Suppose a set $`I`$ of size $`x^{1+t+o(1)}`$ has $`m_2\le x^{1+\theta/8}`$. Let $`V`$ be the rational span of its squares. Then $`(T')^{\otimes2}\in V`$. Otherwise the nonzero wedge of this tensor and a basis of squares from $`I`$ is divisible by every $`p_i`$ for $`i\in I`$, since replacing the label square by any such square makes it zero. After division by their product the wedge has norm at least one by weak stability and primitivity of a basis wedge of the saturated span. Thus $`(a-o(1))|I|\log x\le O(x+m_2\log x)`$, impossible.

Let $`K_1`$ be the kernel of

```math
y\longmapsto T'\otimes y+y\otimes T' \quad\text{in }\Gamma^{\otimes2}/(V\cap\Gamma^{\otimes2}),
```

and $`N`$ the order of the torsion in its cokernel. By Input 1.2, for $`R=C_0\max(1,m_2/\operatorname{rank}\Gamma)`$ we have

```math
\operatorname{rank}K_1\ll R,\qquad \log\det K_1+\log\operatorname{rad}N\ll xR,\qquad R\le x^{p+\theta/8+o(1)} .
```

Except for $`O(xR/\log x)`$ indices, $`p_i\nmid N`$. Writing $`Y_i=T'+p_i v_i`$, the square relation in the torsion-free target allows cancellation of $`p_i`$, so the image of $`v_i`$ is divisible by $`p_i`$. Smith normal form then gives $`v_i\in K_1+p_i\Gamma`$. Expanding to first order yields

(3.11)

```math
Y_i^{\otimes4}\in L+p_i^2\Gamma^{\otimes4},\qquad \operatorname{rank}L\ll R,\qquad \log\det L\ll xR .
```

Here $`L`$ is the saturation of the span over $`\mathbb Z`$ of $`(T')^{\otimes4}`$ and the sums obtained by inserting a vector of $`K_1`$ into each of four positions among three copies of $`T'`$. The defining map from $`\mathbb Z\oplus K_1`$ has norm $`e^{O(x)}`$. The kernel projects injectively to $`K_1`$ since $`T'\ne0`$, so its covolume is at least one by weak stability. Saturation only decreases covolume. This proves the height bound without a hypothesis $`4r<2a`$.

Suppose now that these fourth powers have distance at most $`x^{2a-\delta}`$ from a common real $`D`$-dimensional space, with fixed $`\delta>0`$. Append $`k`$ good columns independent modulo the span of $`L`$ to a basis of $`L`$. By (3.11) their whole wedge has norm at least $`\prod p_i^2`$, using the corresponding $`k`$ primes. For the upper bound expand each appended column as projection plus error. At most $`D`$ projected factors occur in a nonzero term. Hadamard's inequality on the appended factors therefore gives

```math
(2a-o(1))k\log x \le \log\det L+O(D\log x)+(2a-\delta)k\log x+k\log 2 .
```

Taking a maximal extension and including the exceptional indices gives

(3.12)

```math
m_4\ll_\delta D+xR/\log x .
```

The same wedge calculation for squares, starting at $`(T')^{\otimes2}`$ and using $`p_i`$ once, gives $`m_2\ll_\delta D+x/\log x`$ from distance $`x^{a-\delta}`$ to a $`D`$-dimensional space, with no prior rank bound.

For the first count, take $`\lceil x^{1+t}\rceil`$ offending columns and compress $`\ker P_0+E`$, of dimension $`o(d)`$. Their images have length at most $`x^{a/2-\delta}`$ for some fixed $`\delta>0`$. The square calculation with $`D=0`$ gives $`m_2\ll_\delta x/\log x`$, then (3.12) with $`D=0`$ gives $`m_4\le x^{1+p+\theta/8+o(1)}`$. This contradicts Proposition 3.1.

**From a small quadratic rank to quartic approximation.** In the range of the second count we first prove on every such table that no $`x^{1+t+o(1)}`$ columns have $`m_2\le x^{1+\theta/8}`$. Assume they do. Apply the quadratic-only preparation and third row of the angular calculation above. Keep $`P,S_0`$ fixed. In each round start from the still uncovered part of $`S_0`$ of size at least $`|S_0|/2`$, take $`S`$ as in (3.7), and choose the entire bin $`G`$ with $`q-z\ge-\theta`$. Then $`z\le Q+\theta<Z`$, whence $`z\le H_c+\theta`$.

Put $`B=4w+.00010`$. For $`0\le b\le B`$ use (3.10) at

```math
f=z+H'+b/2,\qquad f'=z+H'+b .
```

Both are below $`.04`$, since $`H_c+\theta+H'+B<.029`$. By taking a sum we get nested spaces $`E\subset E'`$ at these dimension exponents, with squared errors $`x^{-b/2+o(1)}`$ and $`x^{-b+o(1)}`$ on $`G`$. For their projections $`P_E,P_{E'}`$,

(3.13)

```math
\sum_{l\in S}\|P_E u_l\|^2\|P_{E'}u_l\|^2\le x^{t+f+H_c+o(1)} .
```

Indeed for each orthonormal basis vector of $`E`$ the part with squared inner product at least $`x^{-Z}`$ costs at most $`x^{t+H_c+o(1)}`$ by the angular bound. On the rest retain the second projection and use $`x^{-Z}\sum_l\|P_{E'}u_l\|^2\le x^{t+Q+f'-Z+o(1)}`$.

The projection $`J=P_{E'}^{\otimes2}-(P_{E'}-P_E)^{\otimes2}`$ satisfies

```math
\|(I-J)c_i\|^2\le 2\|(I-P_{E'})u_i\|^2+\|(I-P_E)u_i\|^4\le x^{-b+o(1)} \quad(i\in G).
```

Since $`J\preceq P_E\otimes P_{E'}+P_{E'}\otimes P_E`$, (3.13) gives $`\|JC\|_F^2\le 2x^{t+f+H_c+o(1)}`$. Take the eigenspace of $`JCC^*J`$ above $`x^{t-b-2\theta}`$. By (3.7) the squared error for $`Jc_i`$ is at most $`2K(x^{t-b-2\theta}+x^{-100})`$. Thus $`c_i`$ has precision $`b`$ at dimension exponent

```math
f+H_c+b+2\theta\le z+2H'+3b/2 .
```

Pair two copies of this approximation at $`b=jB/m`$ using the same orthogonal increments as before. Keeping $`j+k\le m`$ gives precision $`B`$ for $`u_i^{\otimes4}`$, since omitted blocks have $`j+k-2\ge m-1`$. The dimension is at most

```math
x^{2z+4H'+3B/2+o(1)} \le |G|x^{-t+4H'+3B/2+\theta+o(1)} .
```

Permanently remove only $`G`$. Stop when at least half of $`S_0`$ has been covered. Sum the spaces over these disjoint groups. Uniformity of the estimates and the factor $`|G|`$ give a single space $`L_{\rm app}`$ for the covered set $`I`$, with

```math
\dim L_{\rm app}\le x^{1+4H'+3B/2+\theta+o(1)}<x^{1+p-.001}, \qquad |I|=x^{1+t+o(1)} .
```

Indeed $`p-.001-4H'-3B/2-\theta>.000389`$ at all four corners of the $`(p,w)`$ rectangle.

**Returning to exact ranks.** Compress $`\ker P`$ by one map $`A`$ on the original lattice. On the resulting table $`Y_i=AZ_i`$ the bound on $`m_2`$ holds on $`I`$ by linearity. Since $`\|A(I-P)Z_i\|\le x^{r-100+o(1)}`$, restoring the factors $`\|PZ_i\|^4`$ gives

```math
\operatorname{dist}(Y_i^{\otimes4},A^{\otimes4}L_{\rm app}) \le x^{4r-B/2+o(1)}\le x^{2a-.00004}.
```

Here $`4r-B/2=2a-.00005`$, including $`w=0`$. Now (3.12) yields $`m_4\le x^{1+p+\theta/8+o(1)}`$. Separation on this new table and Proposition 3.1 give the contradiction.

Finally, suppose the second count fails. Select $`\lceil x^{1+t}\rceil`$ offending columns and compress $`\ker P_0`$. Their squares have distance at most $`x^{a-\delta}`$ from $`A^{\otimes2}E_2`$ for some fixed $`\delta>0`$, by the same expansion in two slots. The square volume calculation gives $`m_2\le x^{1+o(1)}`$, contradicting the quadratic lower bound just proved for every such table. ∎

Put $`w=2r-a`$. For unit columns $`u_i=P_0Z_i/\|P_0Z_i\|`$ with nonzero denominator, the corresponding squared error thresholds are $`x^{-w-\eta}`$ for the columns and $`x^{-2w-\eta}`$ for their squares, for any fixed $`\eta>0`$ in the respective ranges. Indeed restoring the lengths gives distances at most $`x^{a/2-\eta/2+o(1)}`$ and $`x^{a-\eta/2+o(1)}`$, respectively.

## 4 Selecting a scale and preparing the same columns

Set

```math
\theta=10^{-8},\quad C_*=\frac2{31}-.000945+200\theta,\quad \sigma_*=\frac{12}{47}\left(\tfrac12-C_*\right),\quad .11142\le\sigma<\sigma_*,\quad A=a=2-\sigma .
```

All finite decimals are exact. The proof will bound $`M(b)`$ by $`O_\sigma(x^a)`$ for $`x`$-avoiding lists. The first step is inherited from the short-table reduction of [5, §§1,4,5,9], with modified cutoffs and the local argument of [6]. We specify exactly the implication we require at these cutoffs.

**Input 4.1 (Outer reduction).** If $`M(b)/x^a`$ is unbounded along $`x`$-avoiding lists with $`x\to\infty`$, assume one can pass to a sequence of tables (2.1) with $`d=x^{r+o(1)},\ r=1-\rho,\ 0\le\rho\le\sigma`$ and a test set of $`n=x^{A+o(1)}`$ columns. The parameters of the reduction are $`N=\lceil x^a/\log^4x\rceil`$ distinct primes at least $`N\log^5x`$ and multiplicity weight $`m_p/p\ge x^{-.12}`$ in the reduced list. The power required to absorb the light part is $`a>1.88`$. For the whole pool assume the four-step rank implication of [6] at $`t=.67`$. Namely, when

```math
u=\max(0,(2-28\rho)/31),\qquad 6\rho+u+60\theta<t,\quad 8\rho+u+40\theta<1,\quad 1+t<A,
```

a test subset of size $`\lceil x^{1+t}\rceil`$ has square rank exceeding $`x^{1+\zeta}`$ for some fixed $`\zeta>0`$.

These inequalities hold by evaluation at $`0,1/14,\sigma`$. If $`2r<a`$, the square columns all have norm at most $`x^{a-\epsilon}`$ for some $`\epsilon>0`$. Wedge $`t^2`$ with independent additional squares, subtract $`t^2`$ and divide by their respective primes. Weak stability gives rank $`O(1+x/\log x)`$, a contradiction. Henceforth set

```math
0\le\rho\le\sigma/2,\qquad w=2r-a=\sigma-2\rho,\quad j=3/2,\quad T=A-j,\quad Y=r+1-j-2w .
```

### 4.1 The two local thresholds

Here $`H_q`$ controls distances of squares at dimension exponent one, $`H`$ controls distances of linear columns in smaller dimension, and $`H_b`$ controls squares at dimension exponent $`1+b`$. In Table 1 the default is $`b=0,\ H_b=H_q`$. In rows 5 and 6 take $`b=.0026`$ and use the auxiliary rule below. At a common endpoint choose either complete row. The last column $`\pi`$ is a reserved dimension exponent used for the initial test.

**Table 1.** Thresholds according to the dimension loss $`\rho`$.

| Row | Range | $`H_q-1`$ | $`H-1`$ | $`\pi`$ |
| --- | --- | --- | --- | --- |
| 0 | $`0,\ .0230`$ | $`\tau_0`$ | $`\tau_0`$ | .948 |
| 1 | $`.0230,\ .031`$ | $`\tau(.0028)`$ | $`H_q-1`$ | .948 |
| 2 | $`.031,\ .0375`$ | $`\tau(e_2)`$ | $`H_q-1`$ | .948 |
| 3 | $`.0375,\ .043`$ | $`\tau(e_2)`$ | $`H_q-1`$ | .948 |
| 4 | $`.043,\ .0538`$ | $`\tau(e_4)`$ | $`\tau[W_0]`$ | .944 |
| 5 | $`.0538,\ .055`$ | $`\tau(e_5)`$ | $`\tau[W_1]`$ | .944 |
| 6 | $`.055,\ \sigma/2`$ | $`\tau[W_1]`$ | $`\tau[W_1]`$ | .944 |

With $`W_i`$ from (3.1) set

```math
\begin{aligned} \tau_0&=6\rho+(2-28\rho)/(63-32/15)+180\theta,\qquad \tau[W]=5\rho+W+200\theta,\\ \tau(e)&=5p+(2r-11p)/31-e+200\theta,\quad p=\rho \quad\text{in the table},\\ e_2&=.003066-.0275(\rho-.04145),\qquad e_4=.00330+.063(\rho-.048),\\ e_5&=.00373+.14(\rho-.054). \end{aligned}
```

For the auxiliary rule use $`p=\rho+b`$ and $`H_b=1+\tau(.00390)`$. The underlying dimension $`r`$ stays fixed. No second charge for $`b`$ is made in the size threshold.

**Input 4.2 (Earlier real rank tests).** For those entries given by $`\tau_0`$ or $`\tau(e)`$, including the auxiliary rule, assume the following real rank statement. With $`n=x^{1+t+o(1)},\ t\ge\tau-10\theta`$, maximum rank and length $`x^{r+o(1)}`$ and separation (3.2), the square rank exceeds $`x^{1+b+\theta/2}`$. Here $`b=0`$ for the ordinary count, also on rows where a second width is used. The statement need only hold for $`t`$ arbitrarily close to $`\tau`$ from above.

For reproducibility, the earlier five-step test uses $`m=15`$. For the paired tests put $`W=(2r-11p)/31-e`$, $`h=(31e+160\theta)/15,\ H'=h+\eta+30\theta`$. The angular cutoff, drift count, $`\eta`$ and dimension cutoff are $`(.16,10,.000070,.110)`$ or, for the auxiliary width, $`(.17,9,.00016,.117)`$. The final precision tests require respectively

```math
39W+11p-40H',\quad (63W+37p)/2-40H',\quad (51W+43p)/2-31H'
```

to exceed $`2r+.00001`$ on rows 1–3, row 4, and row 5 or the auxiliary call. These tests record the parameter choices. They do not supply the assumed rank lemma. Row 6 at width zero instead uses Proposition 3.2 since $`\sigma_*-.11<.00145`$.

### 4.2 Preparation after every change of lattice

**Lemma 4.3.** On each table obtained in the argument there are unit columns $`u_i=P_*Z_i/\|P_*Z_i\|`$ for all but $`o(n)`$ test indices, where $`P_*`$ has corank $`o(d)`$. They satisfy (5.2) and, for every sufficiently small fixed $`\eta>0`$ and every unit $`v`$,

```math
\#\{i:|\langle v,u_i\rangle|^2\ge x^{-Y-b'+\eta}\} \le x^{H_{b'}+o(1)},\quad b'\in\{0,b\},\qquad H_0=H_q .
```

After the further trimming of Lemma 5.1 one may recover (5.4) on these same surviving, normalized columns. All these assertions use the stated algebraic and rank inputs.

*Proof.* For any common projection $`P_0`$ of corank $`o(d)`$, at most $`x^{H_{b'}+o(1)}`$ indices satisfy (2.8) with $`\dim W\le x^{1+b'+o(1)}`$. Otherwise choose an intermediate size, apply Lemma 2.5, then separation on the new lattice and Input 4.2. For the exceptional row 6 case use Proposition 3.2 directly. For the first-degree version shorten the kernel together with the approximating space by the same lemma. Distance at most $`x^{a/2-\epsilon}`$ now gives short columns, hence squares of norm at most $`x^{a-2\epsilon+o(1)}`$. Use the rank test with $`b'=0`$ or the first part of Proposition 3.2. Multiplying back lengths at most $`x^{r+o(1)}`$ shows that the squared error thresholds on unit columns are $`x^{-w-\epsilon}`$ and $`x^{-2w-\epsilon}`$, respectively, allowing a smaller positive $`\epsilon`$ after multiplication. This works also after further common first-degree projections.

Use the linear potential $`\sum_i\log(1+x^4\|PZ_i\|^2)`$ to remove directions with sum of squared normalized coordinates above $`n x^{-r+\xi}`$, counting columns of length at least $`x^{-1}`$. Each such removal decreases the potential by at least half the threshold. Thus $`O(x^{r-\xi}\log x)`$ dimensions suffice. By Lemma 2.3 fewer than $`\lceil x\rceil`$ short residuals are lost. The fixed positive loss $`\xi`$ can be taken arbitrarily small. Use Lemma 2.6 with width exponent $`\beta'`$ just above $`1/2`$, since $`3r+\beta'<2a`$. Its conclusion is unchanged by the common projection and column scalings. In Input 1.4, $`m\le x^{1+\beta'+o(1)}<s^3`$. Remove the linear generators of total dimension $`O(x^{1-\beta'+o(1)})`$. The remaining representation of a cube $`X_i`$ has a common matrix $`A_0`$ of rank exponent $`j'=1+\beta'`$, a background $`B`$ formed by concatenating three matrices $`M_D\otimes I`$ in the corresponding slot orders, and error $`x^{-120}`$. Each $`M_D`$ has rank exponent at most one. Apply any further linear projections simultaneously in all slots.

Here are details needed to obtain angle counts without a trace bound on a re-orthogonalized common space. For matrices $`C,A_0'`$ put $`M=I+CC^*,\ N=M+A_0'(A_0')^*,\ D=M^{-1}-N^{-1}`$. The potential $`\log(\det N/\det M)`$ lies between zero and $`\operatorname{rank}(A_0')\log(1+\|A_0'\|^2)`$. Removing a subspace with projector $`J`$ decreases it by at least $`\operatorname{tr}(JD)`$. Indeed the Schur complement gives the log determinant difference of the compressions of $`M^{-1},N^{-1}`$ to $`J`$. Integrating the log determinant between these compressions gives the bound, since both are at most the identity. Use $`(C,A_0')=(B/\lambda,A_0/\lambda)`$ and $`(0,M_D/\mu)`$, with $`\lambda=x^{-K-110},\ \mu=\lambda x^{-110}`$ where $`x^K`$ bounds the coefficient norms. Remove a linear direction whenever a single-slot partial trace of $`D`$ exceeds $`x^{b_0-r+\xi}`$, with $`b_0=j'`$ or 1 respectively. Removing it first in that slot and then everywhere costs in total $`x^{r-\xi+o(1)}`$ dimensions. All matrices are recomputed by compression, including the identity in each free slot. The linear potential may be enforced simultaneously.

For the cubic pair write $`D_L=M^{-1}-N^{-1},\ D_I=I-M^{-1}`$. Cut the singular values of $`M_D`$ at $`\mu`$ from below to get $`Q_D`$, whose partial traces are bounded by $`2x^{1-r+\xi}`$. With $`\mathcal I=\sum Q_D\otimes V`$ we have

```math
X_i=D_LX_i+D_IX_i+O(x^{-100}),\qquad \|(I-\Pi_{\mathcal I})D_I\|\ll\mu/\lambda .
```

In fact $`\|N^{-1}[B,A_0]\|\le\lambda/2`$, and in $`D_I=B(B^*B+\lambda^2 I)^{-1}B^*`$ the first factor outside $`\mathcal I`$ has norm at most $`\sqrt3\mu`$. All added projections of a fixed power saving in dimension discard $`o(n)`$ columns of residual norm below $`1/2`$ by the initial covariance estimate, chosen with a still smaller loss. Thus the final normalizations change the error by bounded factors.

As in (2.5), split $`\Pi_{\mathcal I}=J_0+G`$ at $`1/2`$. The low part has rank at most $`x^{2-r+\xi+o(1)}`$. Remove the third-slot partial trace directions of $`J_0`$ above $`x^{j'-r+\xi}`$, of dimension at most $`x^{2-j'+o(1)}`$. For a unit direction $`v`$ in their complement, third-slot contraction $`T_v`$ gives $`\|T_vJ_0\|_F^2,\|T_vD_L\|_F^2\le x^{j'-r+\xi}`$. Keep the first $`\lfloor x^{1+b'}\rfloor`$ left singular vectors of each and include $`Q_{12}`$. Split $`GD_IX_i`$ by the inverse on the high spectrum as in (2.5), with total squared coefficient norm at most two. For each crossing pair the contraction on its pair space has squared Frobenius norm at most $`2x^{1-r+\xi}`$. Project out the first $`\lfloor x^{r-\xi}\rfloor`$ left singular vectors in the corresponding linear space. The residual squared norm is at most $`2x^{1-2r+2\xi}`$. Project the retained quadratic space accordingly. This last projection $`P_v`$ may depend on $`v`$. If the angular threshold holds, the squared distance of $`(P_vu_i)^2`$ to this space is at most a constant times

```math
x^{Y+b'-\eta}\big(x^{j'-r-1-b'+\xi}+x^{1-2r+2\xi}+x^{-198}\big).
```

Since $`Y+b'<2r-1-2w`$, taking $`j'-j,\xi`$ small compared to $`\eta`$ puts this below $`x^{-2w-\eta/2}`$. This proves both counts. The exceptional third-slot space is common to both widths.

Finally perform the trimming in Lemma 5.1, whose proof uses only the counts and covariance. Repeat the bounded recovery and partial-trace preparation, taking $`j'\downarrow j`$. The same angle bounds persist on the new orthogonal complements, with bounded scaling losses. The low spectral part is absorbed in the common cubic rank since $`2-r<j`$. This proves (5.4) at the stated precision. One can first choose the finitely many strict angular margins and then take the projection losses still smaller. ∎

### 4.3 The inherited initial fourth-moment test

To make the scope of the last input checkable, we list its numerical hypotheses. These are the earlier fixed-projection and two-trace tests, using the contraction choices in [8] and the sampling framework of [5, 6]. Put $`\tau=H_q-1`$ and

```math
\begin{aligned} \beta&=.5+5\theta,\quad d_9=T-10\theta,\quad \kappa=\beta+\rho+5\theta,\quad q=\beta+\rho+\tau+2w+25\theta,\\ Y_9&=r-\beta-2w-17\theta,\quad v=A-1-q,\\ \mathcal P&=A-1-\kappa-\tau-6\theta-w,\quad \mathcal L=A-\kappa-w-10\theta . \end{aligned}
```

In the initial test use $`\beta`$ with its fixed margin. The limiting width $`\beta'`$ used earlier can be closer to $`1/2`$. Define

```math
D_*=\begin{cases} d_9+.2692&\text{row 0},\\ A-1-2(2w-v/2+.0005)&\text{rows 1 and 2},\\ q-v-2(v-w-400\theta)&\text{rows 3--6}. \end{cases}
```

Set $`U=(A-1-D_*)/2,\ \lambda=U-w-20\theta,\ d'=q-D_*-U`$, $`G_*=D_*+Y_9-A+r`$.

**Input 4.4 (Initial moment test).** For the original table from Input 4.1 assume the following implication, conditional on the preceding local bounds and the tests below. On row 0 the table is excluded. On rows 1–6 one can arrange the preparation of Lemma 4.3, including the angular trimming of Lemma 5.1, and obtain on the very same surviving unit columns

```math
\sum_{i,l}|\langle u_i,u_l\rangle|^4\le n x^{D_*+o(1)} .
```

The required comparisons are

```math
\begin{aligned} &\pi<r,\quad \beta+\pi-1-\theta/8>4w+22\theta,\quad 2\beta>1+\theta/8,\quad 3r+(1+\beta+\theta)/2<2a,\\ &A>1+\tau+8\theta,\quad G_*>0,\quad D_*-d_9>2\rho+w+100\theta,\quad v>w+40\theta,\\ &\mathcal P>J,\quad \mathcal L>2q-D_*+2J \qquad (J=0,d',2d'-G_*). \end{aligned}
```

We also require $`\beta-\rho-\theta>U`$ (on row 0 this follows from the stronger cap below). Rows 3–6 require $`\lambda>2d'`$. Rows 0–2 require $`\lambda>d'`$, $`\mathcal P>Z_*`$, $`\mathcal L>2q-D_*+Z_*`$, where $`Z_*=A-r-D_*-3U/2+w/2+30\theta`$. On row 0 put $`h_*=.1346,\ U_*=1/4-h_*`$ and require also

```math
\begin{gathered} U_*>\rho+w+100\theta,\quad \beta-\rho-\theta>h_*+w+100\theta,\quad \mathcal P>h_*,\quad h_*>3\rho+w+32\theta,\\ \mathcal L>A-r+h_*,\qquad \mathcal L>2(A-r)-d_9-h_* . \end{gathered}
```

This version explicitly includes the range $`\rho>.05`$. In particular the retained-signal case $`D>q-v`$ uses $`G_*>0`$, $`D_*-d_9>2\rho+w+100\theta,\ v>w+40\theta,\ \mathcal P>0`$ and $`\mathcal L>2q-D_*`$. For a larger moment exponent $`D`$ replace $`D_*`$ by $`D`$ in the large-moment tests. Then $`G_*`$ increases, $`d'`$ decreases, $`Z_*`$ has slope $`-1/4`$, $`\lambda-d'`$ is constant and $`\lambda-2d'`$ increases. These observations explain the boundary tests. The ordinary angle estimate is available since $`Y_9=Y-22\theta`$ and $`q=H_q-Y+30\theta`$. The extension and the common choice of columns are part of the input. On subsequent quotient tables the moment estimate is obtained anew from the exact cubic bound.

### 4.4 The two intermediate rows

**Proposition 4.5.** Under the stated inputs the tested family is impossible in rows 1 and 2.

*Proof.* Use the potential and short-residual alternative described in Section 5, with target $`j`$. The arguments of Lemmas 5.1–5.4 only use their displayed hypotheses. Here $`H=H_q,\ b=0,\ P=T+r-H-w>\mathcal P`$. In the long case the frame excess $`E`$ approaches zero while $`p=U-2w=-v/2+.0005`$. In Lemma 5.2 we have $`B\ge v`$ by the test $`v\le(r+Y_9-1)/2-\rho`$. Hence $`p+B/2>0`$, even if the total crossing error has no saving. Use a set free of admissible groups and the stabilized target set from Section 5. On this set (5.7) gives a centre and a joint class with count exponent $`F`$ and squared inner product exponents $`-z,-s`$ satisfying $`F-z-s\ge T`$ and $`F-s\le T+E`$. Thus $`z\le E<Y`$. The angular count bounds this set by $`x^{H+o(1)}`$. But Lemma 5.3 bounds its auxiliary mass by exponent $`T+\max(E,\rho-p)-P<T`$, since $`\rho-p<\mathcal P`$. This contradicts $`F-s\ge T`$.

The short case gives a new lattice with $`m_2\le x^{j+o(1)}`$. We give the two-inner-product argument excluding this case, to show exactly where a new lattice is used. Suppose the current square rank has upper exponent $`j'\in[r,j]`$. By Lemma 1.3 the cubic rank has upper exponent $`M=j'+\rho`$. Prepare the linear columns again. For a small fixed $`\epsilon>0`$, remove quadratic directions until

```math
\sum_i\frac{|\langle e,C u_i^2\rangle|^2}{x^{-100}+\|C u_i^2\|^2} \le n x^{-j'+\epsilon}\quad(\|e\|=1).
```

The logarithmic potential removes $`O(x^{j'-\epsilon}\log x)`$ directions. If half the residuals exceed $`x^{-40}`$, normalize them to $`v_i`$. Their covariance has upper exponent $`A-j'+\epsilon`$. The mixed rank is at most $`x^{M+o(1)}`$ by the common linear map on cubes. Write $`a_{il}=|\langle u_i,u_l\rangle|^2`$, $`b_{il}=|\langle v_i,v_l\rangle|^2`$. The trace-rank bound applied to any half of the indices shows that at least a fixed proportion of rows have $`\sum_l a_{il}b_{il}\ge x^{A-M-o(1)}`$ (apply the bound to the putative bad half). Dyadic grouping gives $`x^{A-o(1)}`$ rows each with $`\asymp N`$ centres at $`a_{il}\asymp x^{-z},\ b_{il}\asymp h`$, where $`Nh\ge x^{A-M+z-o(1)}`$ and $`z\ge0`$.

Independently select centres with probability $`h x^{-(A-j'+\epsilon)-w-2\epsilon}`$. Given a selected centre in this class, the expected sum of the other selected $`b_{il}`$, divided by its own, is $`O(x^{-w-2\epsilon+o(1)})`$. With probability $`1-o(1)`$ this ratio is at most $`x^{-w-\epsilon}`$. Such a centre is unique in its row. Thus some sample serves at least $`x^{A-\rho+z-w-3\epsilon-o(1)}`$ rows. A centre serves at most $`x^{A-r+z+o(1)}`$ by the linear covariance bound. Keep centres intact and combine small groups to size at least $`x^{H+\epsilon}`$, discarding a final incomplete group. Keep a most populous dyadic size class by total weight. The number of batches has lower exponent $`\min(A-H,r)-\rho-w-4\epsilon`$.

Map the $`v`$-slot to batch coordinates by summing the functionals $`v_l^*`$ with independent signs in each batch, then divide each column by its signed main inner product. The expected mean squared error from placing $`u_i`$ in its designated orthogonal batch is $`O(x^{-w-\epsilon})`$. The target matrix is block diagonal. In each block the first-degree count forces mean squared tail $`\gg x^{-w-\epsilon/2}`$ at rank $`\lfloor x^{r-\epsilon/2}\rfloor`$. By adding the block spectra, fewer than half that rank times the number of batches leaves at least a constant fraction of this error. Thus $`M\ge r+\min(A-H,r)-\rho-w-O(\epsilon)`$. Since $`A-H<r`$, this forces $`j'\ge j+P-2\rho-O(\epsilon)>j`$ by $`\mathcal P>2\rho`$.

Otherwise at least half the columns have squared-tensor residual norm at most $`x^{-40}`$. The high-accuracy volume argument at the end of Section 5 decreases $`j'`$ by $`\epsilon/2`$, including when it crosses one. After finitely many steps $`j'<r`$, impossible by linear separation and the independence of squares of independent columns. ∎

## 5 Two reductions of the square rank and descent on quotients

We work on rows $`3`$–$`6`$. The first reduction makes an *exact* cubic rank bound effective in every direction. The second starts a descent using exact ranks alone. We give the tests for these steps explicitly. Throughout, $`U\lesssim V`$ means $`U\le x^{o(1)}V`$, and an exponent refers to logarithms to base $`x`$ along a subsequence. Write

(5.1)

```math
\begin{aligned} &j=3/2,\quad T=A-j,\quad w=2r-a,\quad P=T+r-H-w,\quad L=j-r+w,\\ &Y=r+1-j-2w,\quad Y_0=Y-H_q+H,\quad q_0=H_q-Y=H-Y_0,\quad q_b=H_b-Y-b . \end{aligned}
```

Here $`A=a=2-\sigma,\ r=1-\rho,\ r\le H\le H_q<A`$, $`0<Y_0\le Y\le Y+b<r`$, and $`P>0`$. All exponent losses in strict comparisons can be taken arbitrarily small after fixing the row and $`\sigma,\rho`$. This convention also applies when the common rank exponent $`j`$ is approached from above.

### 5.1 Angles and the two crossing terms

On each new table satisfying (2.1) we use the preparation in 4.3, including 3.2 where applicable. There are $`n=x^{A+o(1)}`$ unit vectors $`u_i`$, obtained from the tested columns $`Z_i`$ by a common orthogonal projection of kernel dimension $`o(d)`$ and normalization. Put $`a_i(e)=|\langle u_i,e\rangle|^2`$ for unit $`e`$. We use

(5.2)

```math
\Big\|\sum_i u_i u_i^*\Big\|\lesssim x^{A-r},\qquad \#\{i:\operatorname{dist}(u_i,F)^2\le x^{-w-\epsilon}\} \lesssim x^H\quad(\dim F\le x^{r-\epsilon})
```

for every fixed small $`\epsilon>0`$. The two angle counts at $`y=Y,Y+b`$ have exponents $`B_y=H_q,H_b`$, respectively, on $`a_i(e)\ge x^{-y+\eta}`$ for fixed small $`\eta>0`$.

**Lemma 5.1.** After further common projections of total kernel dimension $`o(d)`$ and removal of $`o(n)`$ points, one can arrange, uniformly in $`e`$,

(5.3)

```math
\sum_{a_i(e)\ge x^{-y+\eta}}a_i(e) \lesssim x^{B_y-y+O(\eta)},\qquad \#\{i:a_i(e)\ge x^{-Y_0+\eta}\}\lesssim x^H .
```

The sum bound holds at both widths. Any fixed finite list of sufficiently small positive losses may be used.

*Proof.* Fix $`y`$ and choose $`\eta'>0`$ with $`y+\eta'<r`$. Suppose $`x^{y+\eta'+o(1)}`$ orthonormal directions violate the sum bound with loss $`3\eta`$. In a common dyadic range $`a_i(e)=x^{-z+o(1)}`$, $`z\le y-\eta`$, as many directions in exponent have at least $`x^{B_y-y+3\eta+z-o(1)}`$ incidences each. Choose uniformly without replacement $`x^{y-\eta-z+o(1)}`$ of them, rounding up. By Bessel's inequality each point occurs in this range for at most $`x^{z+o(1)}`$ of the directions. Conditional on selecting an incidence, the chance of selecting a second one at its point is $`o(1)`$. Thus some choice covers at least $`x^{B_y+2\eta-o(1)}`$ distinct points. In the normalized sum of the chosen directions with independent random signs, conditioning on all but one incident sign gives squared inner product at least $`x^{-y+\eta/2}`$ with probability at least $`1/2`$. This contradicts the count at loss $`\eta/2`$.

Project away a maximal orthonormal family of violating directions. By the covariance bound only $`o(n)`$ columns have residual length below $`1/2`$. On normalization every squared inner product in the remaining space grows by at most four. Using slightly smaller losses before projection absorbs these factors, also for successive projections. For the count at $`Y_0`$, use the sum bound at $`Y`$ with exponent loss less than $`\eta/2`$, then divide by $`x^{-Y_0+\eta}`$. ∎

Complete these projections before taking the common recovery and the initial moment bound, using 4.3 again as needed. Put $`c_i=u_i^{\otimes2}`$. We use the recovery of 1.4 in the form

(5.4)

```math
u_i^{\otimes3}=l_i^0+\sum_{D=12,13,23}z_{i,D}+e_i^0,\qquad \operatorname{rank}(l_i^0)_i\lesssim x^j,\qquad \|e_i^0\|\le x^{-40}.
```

Here $`z_{i,D}`$ belongs to $`Q_D\otimes V`$ with slots ordered by $`D`$, where $`V`$ is the linear space of the $`u_i`$. We identify a subspace with its orthogonal projection. Each $`Q_D`$ has rank $`\lesssim x`$ and both partial traces have norm $`\lesssim x^\rho`$. If $`\sum_{i,l}a_i(u_l)^2\lesssim n x^{T+\Delta}`$, one may take

(5.5)

```math
\sum_{i,D}(\|Q_Dc_i\|^2+\|z_{i,D}\|^2)\lesssim n x^{-U}, \qquad U=(1/2-\Delta)/2 .
```

Indeed the sum for each $`Q_D`$ is bounded by $`(\operatorname{rank}Q_D\sum_{i,l}a_i(u_l)^2)^{1/2}`$. Use the decomposition (2.5) at accuracy $`x^{-40}`$. Its low spectral part costs dimension $`\lesssim x^{1+\rho}`$, absorbed into the common space, and the bound $`G\preceq 2\sum_D D_D`$ there gives the required sum for $`z_{i,D}`$. The estimate applies on each retained set with the stated moment bound.

For a contraction $`C`$ with $`CQ_{12}=0`$ let $`v_i=\lambda_i Cc_i`$, $`\|v_i\|\le1,\ |\lambda_i|^2\lesssim x^{\alpha'},\ 0\le\alpha'<1`$. Applying $`\lambda_i(C\otimes I)`$ in (5.4) gives

(5.6)

```math
\begin{aligned} &X_i=v_i\otimes u_i=l_i+\sum_{h=13,23} B_h y_{hi}+e_i,\quad \operatorname{rank}(l_i)_i\lesssim x^j,\quad \|e_i\|\le x^{-20},\\ &\sum_{h,i}\|y_{hi}\|^2\lesssim n x^{-p},\quad p=U-\alpha',\quad \|B_h\|\le1,\quad \|C_f B_h\|_F^2\lesssim x^\rho . \end{aligned}
```

Here $`p`$ abbreviates the error exponent $`p_{\rm err}`$. We write $`C_f=f^*\otimes I`$ for unit $`f`$, and $`B_h`$ restricts $`C\otimes I`$ to the indicated pair space. Indeed, expanding $`C^*f`$ in the free slot of that pair bounds the last square by a partial trace norm times $`\|C^*f\|^2`$.

**Lemma 5.2.** For unit $`v_i`$ as above, put

```math
B=\min\{A-1-q_0,\ (r+Y-1)/2-\rho\}.
```

If $`p+B/2>0`$, then on every retained set of fixed positive proportion, with $`b_i(f)=|\langle v_i,f\rangle|^2`$,

(5.7)

```math
\sum_{i,l}a_i(u_l)b_i(v_l)\ge n x^{T-o(1)} .
```

This also holds for $`p>0`$ or exact mixed rank at most $`x^{j+o(1)}`$.

*Proof.* For a crossing pair write its orthonormal basis as matrices $`M_t`$. The rearranged operator $`\mathcal R(D)=\sum_t M_t D M_t^*`$ has squared Frobenius norm $`\operatorname{rank}Q_h`$ and norm $`\lesssim x^\rho`$ by Cauchy–Schwarz and the two partial traces. Write $`(c_i)_i=W G_2^{1/2}`$ in polar form, where $`(G_2)_{il}=a_i(u_l)`$. Then $`\sum_i\|\mathcal R(c_i)\|_F^2=\operatorname{tr}(K G_2)`$ with $`K=W^*\mathcal R^*\mathcal R W`$, $`\operatorname{tr}K\lesssim x`$, $`\|K\|_F\lesssim x^{1/2+\rho}`$. Entries of $`G_2`$ above $`x^{-Y+\eta}`$ give an operator of norm $`\lesssim x^{q_0+O(\eta)}`$ by (5.3) and symmetry. The remaining squared Frobenius norm is at most $`n x^{A-r-Y+\eta+o(1)}`$. Pairing separately gives $`\sum_i\|\mathcal R(c_i)\|_F^2\lesssim n x^{-B+O(\eta)}`$. Expanding the free slot gives $`\|B_h^*X_i\|^2\le\|\mathcal R(c_i)\|_F`$. For the row space projection $`R`$ of $`(l_i)_i`$, take the inner product of $`X`$ with $`X(I-R)`$ using (5.6). The crossing contribution is $`\lesssim n x^{-(p+B/2)/2+O(\eta)}=o(n)`$. Thus $`\operatorname{tr}(X^*XR)=n-o(n)`$, taking $`n`$ here as the retained size. Cauchy–Schwarz and $`\operatorname{rank}R\lesssim x^j`$ give (5.7). For $`p>0`$ the total squared error is already $`o(n)`$, and in the exact case take the row space of $`X`$. ∎

### 5.2 Reconstruction on a common set of sources

We record two consequences of (5.2). Call a group of $`x^{F+o(1)}`$ points admissible if they lie to squared error $`x^{-w-\Omega(1)}`$ in a subspace of dimension exponent strictly below

(5.8)

```math
\min(r,F-H+r).
```

On any initial positive proportion we can retain at least half with no such group. Indeed fix a small margin $`\kappa>0`$, requiring dimension at most $`x^{r-\kappa}\min(1,|I|x^{-H})`$ on a group $`I`$ and error squared at most $`x^{-w-\kappa}`$. Remove groups until none remain or the removed size exceeds $`x^{H+\kappa/3}`$. In the latter case the sum of their dimensions through the penultimate group is at most $`x^{r-2\kappa/3}`$, and the last adds at most $`x^{r-\kappa}`$. This contradicts (5.2). Taking $`\kappa\downarrow0`$ sufficiently slowly excludes all fixed margins on the retained set.

For sources $`\mathcal S`$ of fixed positive proportion in this set use the row projection $`R`$ of $`(l_i)_{i\in\mathcal S}`$ in (5.6). With $`Y_h=(y_{hi})_i`$ and $`\mathcal E=(e_i)_i`$, we have

(5.9)

```math
X=XR+\sum_h B_hY_h(I-R)+\mathcal E(I-R).
```

Discard $`o(n)`$ targets so that on $`\mathcal S'\subseteq\mathcal S`$

```math
R_{ii}\lesssim x^{-T},\qquad \sum_h\|(Y_h(I-R))_i\|^2\lesssim x^{-p},\qquad \|(\mathcal E(I-R))_i\|\le x^{-19}.
```

These bounds follow by averaging. For example, $`\|\mathcal E(I-R)\|_F^2\le n x^{-40}`$, so at most $`n x^{-2}`$ columns exceed $`x^{-19}`$ in norm. On division by an inner product of squared size $`x^{-s+o(1)}`$, their retained squared-error bound is $`x^{s-38+o(1)}`$. When $`s+w<r\le1`$ this is negligible compared to $`x^{-w-\epsilon}`$ for small $`\epsilon`$. This explains the constant $`38=2\cdot19`$ in the precision checks. The bounds apply simultaneously to finitely many matrices, each with its own $`R`$. When needed, stabilize the maximal counts in each dyadic range of $`a_i(e)`$ and $`b_i(f)`$ over fixed direction families. Use ranges down to $`x^{-100}`$, and take the averaging multiplier $`\exp\sqrt{\log x}`$. If any $`1+\text{maximal count}`$ drops by more than this factor, restart with $`\mathcal S'`$ as sources. The sum of the logarithms of these quantities is $`O((\log x)^2)`$, so the total removed is $`o(n)`$. The final two sets have equal maximal count exponents whenever positive. The maximizing direction may change.

**Lemma 5.3.** Suppose $`\sum_i b_i(f)\lesssim x^{T+E}`$ in all allowed directions, $`E\ge0`$. Then for every $`I\subseteq\mathcal S'`$ of size $`\lesssim x^H`$ and every such $`f`$,

(5.10)

```math
\sum_{i\in I}b_i(f)\lesssim x^{T+\max(E,\rho-p)-P}.
```

*Proof.* For $`x^{F+o(1)}`$ targets of weight $`x^{-s+o(1)}`$, contract (5.9) by $`C_f`$. Retain eigendirections of $`\sum_{\mathcal S} b_i(f)u_i u_i^*`$ above $`x^{T-s-w-\epsilon}`$ and left singular directions of each $`C_fB_h`$ with squared singular value above $`x^{p-s-w-\epsilon}`$. Their total dimension is $`\lesssim x^{\max(E,\rho-p)+s+w+\epsilon}`$ by traces. On the orthogonal complement, dividing by $`\langle v_i,f\rangle`$ gives error squared $`\lesssim x^{-w-\epsilon}+x^{s-38}`$ by the target bounds. If $`F-s>T+\max(E,\rho-p)-P`$, then $`\max(E,\rho-p)+s+w<F-H+r\le r`$, so a small $`\epsilon>0`$ gives an admissible group. Sum the resulting bounds over ranges. ∎

**Lemma 5.4.** Assume the frame bound of Lemma 5.3. On stabilized sets let $`T+J+s`$ be the maximal count exponent at $`b_i(f)=x^{-s+o(1)}`$, so $`J\le E`$. If $`J\ge0,\ \rho-p<P,\ s<r-w-\max(E,\rho-p)`$, there is a range with

(5.11)

```math
J'\ge J+P,\qquad s'\le s+L,\qquad \sum_{i\in I'} b_i(f)a_i(e)\ge x^{T-s-w-o(1)}
```

where $`I'`$ denotes that range, for some allowed $`f`$ and unit $`e`$. In particular if $`\sup_e\sum a_i(e)^2\lesssim x^{T+D_a}`$, then

(5.12)

```math
s'\le2s+2w+D_a+J',\qquad s'\le s+w+q_0-T\quad\text{if }s+w+E<Y_0 .
```

For exact rank omit all crossing conditions and terms.

*Proof.* Choose $`f`$ attaining the target count exponent $`F=T+J+s`$. In the preceding proof truncate the source covariance separately on each weight range. Their combined high spectral dimension has exponent at most $`E+s+w+\epsilon<r`$. Crossing directions cost strictly less than $`F-H+r=J+s+w+P`$ and $`r`$. Failure of (5.8) therefore forces some range to have at least $`x^{F-H+r-o(1)}`$ high directions. Its trace is $`\lesssim x^{T+J'}`$, proving $`J'\ge J+P-\epsilon`$. A high eigenvalue gives the last inequality of (5.11) up to $`\epsilon`$, and is $`\lesssim x^{A-r-s'}`$ by (5.2). Let $`\epsilon\downarrow0`$ along subsequences, retaining all the inequalities on the same finite chain of ranges. Cauchy–Schwarz with $`\sum_{\rm range}b_i(f)^2\lesssim x^{T+J'-s'}`$ gives the first bound in (5.12). For the second, angles below $`x^{-Y_0+\eta}`$ contribute $`\lesssim x^{T+E-Y_0+\eta}`$, and the rest $`\lesssim x^{q_0-s'+O(\eta)}`$ by (5.3). ∎

### 5.3 Producing an exact rank on a new lattice

For $`t_2=j-c`$ or $`j-\rho`$ start at $`C=I-Q_{12}`$. While a unit direction in its image gives a quadratic form above $`n x^{-t_2+\epsilon}`$ for

```math
\sum_i\frac{(Cc_i)(Cc_i)^*}{x^{-100}+\|Cc_i\|^2},
```

project it out. The potential $`\sum_i\log(1+x^{100}\|Cc_i\|^2)`$ drops by at least the threshold at each step, so the extra dimension removed is $`O(x^{t_2-\epsilon}\log x)`$. On the points with $`\|Cc_i\|>x^{-w-\epsilon}`$, take $`v_i=Cc_i/\|Cc_i\|`$. If at least half are such points, their frame bound is $`\lesssim x^{A-t_2+\epsilon}`$ and (5.6) holds with $`p=U-2w-2\epsilon`$. Thus the limiting values are $`E=j-t_2,\ p=U-2w`$. Normalizing costs $`2w`$ in the error only.

Otherwise the shorter half has a square approximation of rank $`k\lesssim x^{t_2}`$ and error $`x^{-w-\epsilon}`$. Restore the squared lengths. Since $`2r-w=a`$, the errors for the projected lattice squares are $`\lesssim x^{a-\epsilon}`$. Lemma 2.5 applies with a slightly smaller margin, giving exact square rank exponent at most $`t_2>1`$ on a new table. The quotient map carries all the generating columns and their label. Only the tested indices are thinned. Crossing below exponent one will require a different volume comparison.

### 5.4 First reduction

Start with $`D_*`$ from 4.4. Take

```math
\Delta_0=D_*-T,\quad U=(A-1-D_*)/2>0,\quad \Delta_1=A-r-Y_0-T=\sigma+w+H_q-H .
```

Use the prescribed $`0\le c<\rho`$ and the preceding construction with $`t_2=j-c`$. In the long residual case set

```math
E=c,\qquad p=U-2w,\qquad m=\min\{E,\max(E,\rho-p)-P\}.
```

The tests for this case are

(5.13)

```math
\begin{aligned} &p+B/2>0,\quad E<Y_0,\quad \Delta_0>\max(2P,P+\Delta_1,P+\rho-U),\\ &m<\min(P,U),\qquad (\rho-p<P\quad\text{or}\quad p>m+w),\\ &\Delta_0-2P+m+w+E<Y+b,\qquad \Delta_0-2P+2m+w+H_b-H<Y+b . \end{aligned}
```

Only the first line is needed if $`m<0`$. If $`m\ge0`$, fix $`m<Z'<\min(Y_0,U)`$ before any selections.

Retain a set free of admissible groups among the long residuals. First use the unnormalized auxiliary vectors $`(I-Q_{12})c_i`$ with test directions $`c_l`$, so $`p=U`$ in (5.6). Write $`N=(\langle (I-Q_{12})c_i,c_l\rangle)_{il}`$. Since $`0\preceq N\preceq G_2`$, its squared Frobenius norm is at most $`n x^{T+\Delta_0+o(1)}`$. Discard $`o(n)`$ indices to bound each row by this mean in exponent and ensure $`\|Q_{12}c_i\|^2\lesssim x^{-U}`$. Given a row bound $`x^{T+e+o(1)}`$, $`e\ge\Delta_0-P`$, Lemma 5.3 with (5.3) bounds the part on $`a_i(u_l)\ge x^{-Y_0+\eta}`$ by $`x^{T+e-P+o(1)}`$ after deleting targets. Restrict both indices to the retained set. For $`V_2=\|N\|_F^2`$, split $`\operatorname{tr}(G_2N)`$ at this threshold. Cauchy–Schwarz and (5.2) give

```math
V_2\le\operatorname{tr}(G_2N) \lesssim n x^{T+(\Delta_0+e-P)/2} +(n x^{T+\Delta_1+\eta} V_2)^{1/2}.
```

Deleting exceptional rows again replaces $`e`$ by $`\max(\Delta_1+\eta,(\Delta_0+e-P)/2)`$. Here one can keep the successive upper bounds at least $`e_*=\Delta_0-P`$. Indeed $`e_*>\max(\Delta_1,\rho-U,P)`$ by (5.13). Choose $`\eta`$ with $`\Delta_1+\eta<e_*`$. The update for $`e\ge e_*`$ is then exactly $`e\mapsto e_*+(e-e_*)/2`$. Starting at $`\Delta_0`$, after $`k`$ steps the excess is $`2^{-k}P`$. Choose $`k`$ fixed so this is less than $`\xi/2`$, leaving room for the small losses.

Fix $`0<Z'<\min(Y_0,U)`$. Choose $`\eta`$ also less than $`Y_0-Z'`$. For each retained centre $`l`$, symmetry and the count in (5.3) give

```math
I_l=\{i:a_i(u_l)\ge x^{-Z'}\} \subseteq\{i:a_i(u_l)\ge x^{-Y_0+\eta}\}, \qquad |I_l|\lesssim x^H .
```

The count is uniform in the centre and persists on restricting the indices. Apply (5.10) to the surviving targets in $`I_l`$, using the unnormalized family with $`p=U,\ E=e`$ and the fixed test direction $`c_l`$. The bound is $`x^{T+e-P+o(1)}`$ since $`e\ge e_*>\rho-U`$. This use of angular counting avoids any extra cutoff from the linear covariance alone. For every fixed small $`\xi>0`$ it gives

(5.14)

```math
\sum_{a_i(u_l)\ge x^{-Z'}}a_i(u_l)^2 \lesssim x^{T+D_s},\qquad D_s=\Delta_0-2P+\xi .
```

Indeed $`|N_{il}-(G_2)_{il}|\le\|Q_{12}c_i\|\|Q_{12}c_l\| \lesssim x^{-U}`$. The projections are fixed throughout.

Now use the normalized $`v_i`$. Apply Lemma 5.3 once, retaining the targets as new sources. Together with the frame bound it gives $`\sum_{i\in I}b_i(f)\lesssim x^{T+m}`$ on every set of size $`\lesssim x^H`$. Recompute (5.9) on these sources. Use Lemma 5.2 on the new *targets*, for both indices of the Gram sum. The pairs with $`a_i(u_l)<x^{-Y_0+\eta}`$ contribute at most $`n x^{T-\Omega(1)}`$ by $`E<Y_0`$. In a contributing joint range write $`a_i(u_l)=x^{-z+o(1)},\ b_i(v_l)=x^{-s+o(1)}`$, with $`n x^{F+o(1)}`$ pairs. Then

```math
F-z-s\ge T,\quad F\le H,\quad F-s\le T+m .
```

Thus $`z\le m`$, impossible if $`m<0`$. Otherwise $`z<Z'`$, so (5.14) gives $`F-2z\le T+D_s`$, hence $`s\le D_s+m`$.

For each center $`l`$ take the largest $`\lceil x^H\rceil`$ weights $`b_i(v_l)`$ among the sources. Their weighted covariance has trace $`\lesssim x^{T+m}`$. Outside them every weight is $`\lesssim x^{T+m-H}`$. Splitting at $`a_i(e)=x^{-Y-b+\eta}`$ in every direction, the remaining operator norm is

```math
\lesssim x^{T+m-H+q_b+O(\eta)}+x^{T+E-Y-b+\eta}.
```

Both terms are below $`x^{T-s-w-\epsilon}`$ by the last line of (5.13), choosing $`\xi,\eta,\epsilon`$ sufficiently small. The large weights cost dimension exponent at most $`m+s+w+\epsilon<F-H+r\le r`$, since $`F\ge T+s`$ and $`m<P`$.

If $`\rho-p<P`$, truncate the crossings as in Lemma 5.3 and take a center with $`x^{F-o(1)}`$ targets. Otherwise put $`W_i=\sum_h B_h(Y_h(I-R))_i`$ and $`L_i=\{l:a_i(u_l)\ge x^{-Y_0+\eta}\}`$ among the targets. Symmetry gives $`|L_i|\lesssim x^H`$. The small-set estimate in every direction gives

(5.15)

```math
\sum_i\sum_{l\in L_i}\|C_{v_l}W_i\|^2 \le \sum_i\Big\|\sum_{l\in L_i}v_l v_l^*\Big\|\|W_i\|^2 \lesssim n x^{T+m-p}.
```

Since $`p>m+w`$, the number of pairs with error squared above $`x^{-s-w-\epsilon}`$ is at most $`n x^{F-\Omega(1)}`$ for small $`\epsilon`$ in the selected range. A center still has $`x^{F-o(1)}`$ good targets. In either case, contracting (5.9) and dividing by $`\langle v_i,v_l\rangle`$ now gives an admissible group. This forces the short residual case, hence an exact square rank of exponent at most $`j-c`$ on a new lattice.

### 5.5 A uniform moment bound and three transfers

On a fresh lattice suppose the exact cubic rank exponent is at most $`M`$ and $`T_3=A-M`$ satisfies $`T_3+r-H-w>0`$. Then on a fixed positive proportion

(5.16)

```math
\sup_e\sum_i a_i(e)^2\lesssim x^{A-r-Y_0}=x^{T+\Delta_1}.
```

Indeed the cubic rank survives common projection and normalization. Take sources free of admissible groups and stabilize the $`a_i(e)`$ ranges for exact cubic reconstruction. Let $`D`$ be the exponent of the maximum in (5.16) on the sources. It is at least $`T_3`$ by the cubic Gram inequality and $`a_i(e)^3\le a_i(e)^2`$. A maximizing range $`a_i(e)=x^{-z+o(1)}`$ has maximal count exponent $`F=D+2z`$, also attained in exponent on the targets. Contract twice by a maximizing target direction. The source covariance with weights $`a_i(e)^2`$ has trace $`\lesssim x^D`$. Above $`x^{T_3-2z-w-\epsilon}`$ its spectral dimension has exponent at most $`F-T_3+w+\epsilon<F-H+r`$. The squared coefficient norm is $`\lesssim x^{-T_3}`$, so failure of (5.8) forces $`F\ge T_3+r-w>H`$. By (5.3), $`z\ge Y_0`$. Now $`D=F-2z\le A-r-z`$, proving (5.16).

By 1.3, since $`3r<2a`$, the first reduction gives $`M=j-c+\rho`$. Thus the required strict test is

(5.17)

```math
P+c-\rho>0 .
```

On the set from (5.16) use (5.5) anew and target $`t_2=j-\rho`$. In the long residual case put

```math
U_1=(1/2-\Delta_1)/2,\quad E_1=\rho,\quad Z=.060,\quad D_s'=(\Delta_1-2P)_+,\qquad R_1=r-w-E_1 .
```

Here $`v_+=\max(0,v)`$. The tests are

(5.18)

```math
\begin{aligned} &U_1-2w>\rho,\qquad E_1<Z<U_1,\qquad 2Z+L<r-w-\Delta_1,\\ &E_1<3P,\quad S_0,S_1<R_1,\quad S_2+w+E_1<Y_0,\quad S_2+w+q_0-T<R_1 , \end{aligned}
```

where

```math
\begin{aligned} S_0&=D_s'+E_1,\qquad S_1=D_s'+(E_1-P)_++L,\\ S_2&=2\big(D_s'+(E_1-2P)_+\big)+2w+\Delta_1+(E_1-P)_+ . \end{aligned}
```

On the long residuals again exclude admissible groups and remove exceptional rows for $`N`$ and $`Q_{12}`$, now with $`\Delta_1,U_1`$. Stabilize the unnormalized and normalized tests simultaneously. For the former $`E=\Delta_1,\ p=U_1`$, with directions $`c_l`$ fixed before stabilization. On $`a_i(u_l)\ge x^{-Z}`$ we have $`|N_{il}|^2`$ comparable to $`a_i(u_l)^2`$. Thus $`s\le2Z`$. Any such range with $`J\ge0`$ admits two applications of Lemma 5.4 by the first line of (5.18). Consequently $`J\le\Delta_1-2P`$, and (5.14) holds with $`Z,D_s'`$ in place of $`Z',D_s`$, including the ranges with $`J<0`$.

For the normalized vectors $`p=U_1-2w>\rho`$. By (5.7) some source center and joint range satisfy $`F_0-z_0-s_0\ge T,\ F_0-s_0\le T+E_1`$ with the earlier conventions. Thus $`z_0\le E_1<Z`$, so $`F_0-2z_0\le T+D_s'`$. The maximal weight range has $`J_0\ge z_0`$ and $`s_0\le D_s'+z_0\le S_0`$. Transfer once. Since $`J_1\le E_1`$, we must have $`z_0\le E_1-P`$, giving $`s_1\le S_1`$. Transfer again. Now $`z_0\le E_1-2P,\ J_1\le E_1-P`$. Revisit the *same* first transfer in (5.12) with $`D_a=\Delta_1`$, obtaining $`s_1\le S_2`$. The second bound of (5.12) on the second transfer yields $`s_2\le S_2+w+q_0-T<R_1`$. The third gives $`J_3\ge3P>E_1`$, a contradiction. We obtain a new lattice with exact square rank exponent at most $`j-\rho`$.

**Proposition 5.5.** Under the preparations and rank inputs above, the strict tests (5.13), (5.17) and (5.18) exclude the tested family on rows $`3`$–$`6`$.

*Proof.* Let $`j_*`$ be the current upper exponent for the exact square rank, $`r\le j_*\le j-\rho`$. On this lattice 1.3 gives $`M_*=j_*+\rho\le j`$. Redo the angle preparation and (5.16). Take the quadratic potential starting at the identity with threshold $`n x^{-j_*+\epsilon}`$ and separate residuals at $`x^{-40}`$. In the long case the normalized mixed columns and the unprojected square test tensored with $`u_i`$ both have exact rank exponent at most $`M_*`$. The preceding proof therefore applies with zero crossing terms and

```math
T_*=A-M_*\ge T,\quad P_*=T_*+r-H-w\ge P,\quad L_*=M_*-r+w\le L,\quad E_1=\rho+\epsilon .
```

Indeed $`\Delta_1,D_s'`$ still give upper bounds relative to $`T_*`$. All tests persist for a single sufficiently small $`\epsilon>0`$ by monotonicity and continuity, including at the positive parts.

In the short case compress the kernel of the linear projection to norm at most $`x^{-60}`$ as in Lemma 2.5. Now we have $`k=O(x^{j_*-\epsilon}\log x)`$ and error at most $`x^{-38+o(1)}`$ after restoring lengths. Take $`m`$ independent new squares directly. By tensor weak stability [4, Theorem 1.2] their volume is at least one. For $`m\ge 2k,\ m>0`$ exterior expansion uses at most $`k`$ approximation factors, giving an upper bound $`2^m x^{2rk-38(m-k)+o(m)}<1`$. Hence the next exponent is at most $`j_*-\epsilon/2`$, even across $`1`$. Each step retains a positive fraction and maps the entire generating family. After a fixed number of steps the exponent is below $`r`$. This contradicts (5.2), since a generic one-slot contraction of the squares recovers the linear columns up to nonzero scalars. Every comparison used a fixed positive margin for the chosen parameters, so the preparatory losses can be taken smaller than these margins throughout this finite descent. ∎

## 6 The open endpoint and the return to subsums

For rows 3–6 set

```math
\delta_\sigma=\frac{47}{8}(\sigma_*-\sigma),\qquad c=\max(0,\rho-P+\delta_\sigma).
```

We now verify the choices and close the conditional argument.

**Location of the boundary.** In row 6, $`H=H_q=1+C_*+9\rho/2`$. Thus $`P=1/2-2\sigma+\rho-(H-1)`$, and $`3P-\rho`$ decreases with $`\rho`$. At $`\rho=\sigma/2`$ it equals

```math
3(1/2-C_*)-47\sigma/4=2\delta_\sigma .
```

In particular $`P+c-\rho\ge\delta_\sigma`$, and where $`c>0`$, $`2P-c\ge\delta_\sigma`$ on this row. Two separate requirements explain the same obstruction. In this choice of tests the first reduction uses $`c<2P`$, while the exact cubic comparison requires $`P+c>\rho`$. Eliminating $`c`$ gives $`3P>\rho`$. Independently, the final three transfers require $`3P>E_1=\rho`$. Changing only one of the two arguments cannot remove both constraints.

**Finite certificate.** The supplied <code>parameters.py</code> uses rational arithmetic. Its <code>plain5</code>, <code>paired</code>, <code>order13</code> and <code>bridge</code> check the local parameters, <code>old_large</code> checks the initial test, and <code>run</code>, <code>left</code>, <code>right</code> check the row conditions. The variable <code>p</code> in the outer loop is $`\rho`$. In the right-hand tests <code>P0</code> denotes $`P`$. The two checks named <code>K clamp</code> and <code>first E clamp</code> compare $`E+38`$ and $`P+38`$ with $`r`$. They are redundant on this domain and track the fixed squared-error precision after (5.9). They are included in the call count below. The check <code>first Z clamp</code> compares $`Y_0`$ with $`\rho`$. The cutoff $`Z'`$ is chosen inside the open interval in the proof, without prescribing $`Z'=\rho`$. The old test uses $`\mathcal P`$ instead. For $`\rho\le .0525`$ on row 4 and on row 3 use $`\rho-p<P`$ in (5.13). For the other points use the averaged alternative, expanding both candidates $`E-P,\rho-p-P`$ of the maximum before taking the minimum with $`E`$. For example the second tail test for the second candidate becomes

```math
Y+b-\Delta_0-2\rho+2U-5w+4P-(H_b-H)>0
```

after subtracting the extra $`w`$ on the left and using $`p=U-2w`$. Both alternatives are checked at the cut. For (5.18) expand all positive parts into their two candidates where the resulting bound increases in the candidate.

For completeness, the finite checks suffice for continuous parameters as follows. The whole-pool tests break at $`1/14`$. The support and quartic tests are made on the endpoints of their fixed intervals or rectangles, with $`0\le w\le .00145`$ for the bridge. All drift multipliers are constants. For each row, endpoint substitution in the auxiliary ranges of $`q,z`$ leaves affine expressions in the row variables. The interpolated terminal tests use constant weights. The only moving interior change in $`c`$ occurs in row 4. Its location solves $`\rho=P-\delta_\sigma`$, with values $`4393069/93000000`$ and $`68834957/1457000000`$ at the two ends of the $`\sigma`$-interval. Both lie between .043 and .0525. Splitting there and at .0525 gives polygons with affine edges. The last edge of row 6 is $`\rho=\sigma/2`$. Each affine test is bounded below by its least vertex value, as is a minimum of finitely many such tests. The signs at the two ends and at one interior example are recorded below. The comparisons include repeated calls to local tests.

**Table 2.** Rational margins. The last column tests the excluded endpoint.

| Test | $`.11142`$ | $`118/1059`$ | $`\sigma_*`$ |
| --- | --- | --- | --- |
| Comparisons | 3136 | 3136 | 3136 |
| Minimum $`P+c-\rho`$ | $`741/15500000`$ | $`873241/65658000000`$ | 0 |
| Minimum $`2P-c`$ | $`741/15500000`$ | $`873241/65658000000`$ | 0 |
| Minimum $`3P-\rho`$ | $`741/7750000`$ | $`873241/32829000000`$ | 0 |
| Other tests | positive | positive | positive |

Only the three indicated types have zeros. Every point below the upper edge therefore has all the requisite strict margins by interpolation. Fix $`\sigma`$ first, then choose the small angular, projection and descent losses within the strict margins. This order keeps the initial test's fixed $`\theta`$ separate from the losses that must shrink near the endpoint. The rational certificate addresses the inequalities only.

*Conclusion of the proof of Theorem 1.1.* Choose $`\sigma\in[.11142,\sigma_*)`$ with $`1/(2-\sigma)\ge\gamma`$. If the avoiding mass were not $`O_\sigma(x^a)`$, Input 4.1 would give a table. Row 0 is excluded by Input 4.4, rows 1 and 2 by Proposition 4.5, and all remaining rows by Proposition 5.5. Thus $`M(b)\le C_\sigma x^a`$ for all sufficiently large $`x`$ on avoiding lists. For large $`K`$, take $`x=(K/(2C_\sigma))^{1/a}`$. A list of mass greater than $`K`$ cannot avoid the desired interval. For bounded $`K>1`$ discard zero entries. An entry equal to one suffices. Otherwise all terms are at most $`1/2`$, and the first partial sum reaching $`1/2`$ lies in $`[1/2,1]`$. Decrease the constant so the lower endpoint is strictly less than $`1/2`$ throughout this bounded range. Finally $`K>1`$ allows weakening the exponent to $`\gamma`$. No constant uniform as $`\gamma\uparrow\gamma_*`$ is asserted. ∎

## A Two limits of reconstruction at a single centre

We restrict attention to one inference in the transfer argument. At $`\sigma=\sigma_*,\ \rho=\sigma_*/2,\ r=1-\rho,\ A=2r,\ w=0`$ put $`H=1+C_*+9\rho/2,\ T=A-3/2,\ P=T+r-H=\rho/3`$, $`Y=.5-\rho,\ q=H-Y`$. For $`k=2,3`$ take $`E=kP`$ and $`D_s=.5-6P`$ for $`k=2`$, $`D_s=2\rho-2P`$ for $`k=3`$. These examples concern the limiting tests only.

**Proposition A.1.** There are $`x^{A+o(1)}`$ real unit vectors $`u_i`$ in dimension $`x^{r+o(1)}`$ and a quadratic orthogonal projection $`\mathcal C`$ with $`\|\mathcal C u_i^2\|\gg1`$. Write $`v_i=\mathcal C u_i^2/ \|\mathcal C u_i^2\|`$, $`a_i(e)=|\langle u_i,e\rangle|^2`$, $`b_i(f)=|\langle v_i,f\rangle|^2`$. Uniformly over unit directions the following estimates hold up to factors $`x^{o(1)}`$.

**1.** The linear frame has norm at most $`x^{A-r}`$, the sum $`\sum_i a_i(e)^2`$ is at most $`x^{T+D_s}`$, and $`\sum_{a_i(e)\ge x^{-Y-.0026}}a_i(e)\le x^q`$.

**2.** A set of size $`x^{F+o(1)}`$ cannot be approximated with vanishing mean squared error in dimension exponent strictly below $`\min(r,F-H+r)`$. For sets of at least $`x`$ points the columns $`x^ru_i`$ have mean squared tail bounded below by a positive constant in dimension $`x^{r-\epsilon}`$ for fixed $`\epsilon>0`$.

**3.** We have $`\sum b_i(f)\le x^{T+E}`$, and on any set of size at most $`x^{H+o(1)}`$ the sum is at most $`x^{T+E-P}`$.

**4.** For one distinguished centre $`*`$ put $`b_i=b_i(v_*)`$ and $`B=(\sqrt{b_i}u_i)_i`$. There is an orthogonal projection $`R`$ with $`B=BR,\ R_{ii}\le x^{-T+o(1)}`$, and $`\sum_i b_i a_i(u_*)\ge x^{T-o(1)}`$. Apart from the centre and zero weights the only classes satisfy

```math
|G_j|=x^{F_j+o(1)},\quad b_i=x^{-s_j+o(1)}\ (i\in G_j),\quad F_j=T+s_j+jP \quad(0\le j\le k).
```

For $`j<k`$, $`s_j<r-E`$ and some unit $`e`$ receives $`\sum_{G_{j+1}}b_i a_i(e)\ge x^{T-s_j-o(1)}`$. At $`j=k`$ we have $`s_k>r-E`$.

Thus the mass excess $`F_j-T-s_j`$ reaches $`E`$ in $`k`$ steps, with no class of excess $`(k+1)P`$ at this centre.

*Proof.* Choose the lists of $`s_j`$ to be $`(.370,.820,.930)`$ and $`(.073,.225,.520,.90)`$, respectively. Write $`f_{-1}=0,\ f_j=s_j+(j+1)P`$ for $`j<k`$, $`f_k=r`$. Use mutually orthogonal spaces $`D_{-1},D_0,\ldots,D_k`$ of dimensions $`2,2\lceil x^{f_0}/2\rceil,\ldots,2\lceil x^{f_k}/2\rceil`$. Split the last space into two equal parts $`D_k^\pm`$. A random unit vector in a block has independent uniform signs divided by the square root of its dimension. Use fresh signs at every occurrence. The centre is $`e_1\in D_{-1}`$. For $`j<k`$ use $`\lceil x^{F_j}\rceil`$ vectors with independent components on $`D_{j-1},D_j,D_k`$ of lengths $`\sqrt{(1-x^{-1})/2},\sqrt{(1-x^{-1})/2},x^{-1/2}`$. On $`G_k`$ use $`\lceil x^{F_k}\rceil`$ vectors with lengths $`1/\sqrt2`$ on $`D_{k-1},D_k`$. Add $`\lceil x^A\rceil`$ vectors supported on $`D_k`$.

Define $`M`$ by the diagonal block $`\operatorname{diag}(1,-1+2x^{-s_0/2})`$ on $`D_{-1}`$, the blocks $`x^{-s_{j+1}/2}I`$ on $`D_j,\ j<k`$, and zero on $`D_k`$. Since $`s_{j+1}>f_j`$, $`\|M\|_F\asymp1`$. Take $`\mathcal C`$ to project onto the orthogonal sum

```math
\mathbb RM\ \oplus\ \bigoplus_{j=0}^{k}(D_{j-1}\odot D_j) \ \oplus\ (D_k^+\odot D_k^-),
```

where $`\odot`$ denotes the symmetric cross block. Every projected length is bounded below by its adjacent cross block or the split last block, except at the centre where the $`M`$-component suffices. Thus $`v_*=M/\|M\|_F`$. The equal coordinate squares in $`D_{-1}`$ give an average $`x^{-s_0/2}`$ there. The value of $`u_i^*Mu_i`$ is comparable to $`x^{-s_j/2}`$ on each group, and is zero on the added vectors. Lengths and weights are constant within a group. The first group alone gives the required mixed sum.

**Three simultaneous estimates.** For $`N=x^{O(1)}`$ independent sign unit vectors $`z_i`$ in dimension $`d`$, with probability tending to one, all subsets satisfy

(A.1)

```math
\Big\|\sum_{i\in I} z_i z_i^*\Big\|\ll1+|I|\log x/d.
```

For $`|I|=m`$ use $`1/4`$-nets of size at most $`9^{d+m}`$ in the bilinear norm test. At each pair the sign sum has tail $`2\exp(-dt^2/2)`$ by $`\cosh u\le e^{u^2/2}`$. Union over at most $`N^m`$ sets and then over $`m`$, with $`t=C\sqrt{1+m\log x/d}`$, proves (A.1). In particular the $`l`$-th squared inner product in decreasing order is $`O(1/l+\log x/d)`$, so the fourth moment is $`O(1+N\log^2x/d^2)`$.

On the two principal blocks in each group, scale each coordinate to absolute value one. The row Gram matrix is between $`NI/2`$ and $`2NI`$ with probability tending to one. Indeed $`N`$ exceeds the row count by a power. In each unit direction the signed sum $`Z`$ has second moment one and $`\mathbb E|Z|^{2h}\le2^{h+1}h!`$ by integration of the same tail. Thus $`\mathbb E\exp(\lambda(Z^2-1))\le\exp(O(\lambda^2))`$ for small $`|\lambda|`$. The probability of a deviation of $`1/4`$ in the empirical mean of $`Z^2`$ is at most $`2e^{-cN}`$. Apply a $`1/8`$-net.

For independent blocks of dimensions $`d,e`$, $`B_i=z_i\otimes z'_i`$ satisfy

```math
\Big\|\sum_i B_iB_i^*\Big\|\le x^{o(1)}(1+N/(de)).
```

Expand the $`h`$-th trace moment. For $`l`$ distinct column labels each slot gives a connected bipartite graph of column and coordinate labels. Every edge of a nonzero term occurs at least twice, so there are at most $`h-l+1`$ distinct coordinates per slot. Summing equality patterns bounds the expectation by $`h^{O(h)}\sum_{l=1}^h N^l(de)^{1-l}`$. Take $`h=\lceil\sqrt{\log x}\rceil`$, apply Markov with factor $`x`$ and take $`h`$-th roots. Only a bounded number of block estimates are used, so fix a realization satisfying them all.

**Verification of the bounds.** Substitution gives, for $`0\le j\le k`$,

```math
F_j-f_{j-1}<q,\quad F_j-2f_{j-1}<T+D_s,\quad F_j-f_{j-1}-f_j<T,\quad f_j<F_j<A .
```

Thus (A.1) gives the first assertion on all groups. For the added vectors $`A=2r`$, and if $`m`$ exceed the angular cutoff then $`m x^{-Y-.0026}\ll1+m\log x/x^r`$. Since $`Y+.0026<r`$, their angular mass is $`O(1)`$. For separation choose a group containing a fixed fraction of a given set, using the added vectors as another group. If $`F>H-r`$, its $`D_j`$ block has constant squared mass and dimension exponent at least $`\min(r,F-H+r)`$, since $`f_j=F_j-H+r`$ for $`j<k`$. By (A.1) a projection of strictly smaller exponent captures a vanishing fraction of this energy. If $`F\le H-r`$ the dimension condition is vacuous except for the zero space. For at least $`x`$ points use the last block instead. Its length is at least $`x^{-1/2}`$, and the same estimate gives mean squared tail $`\gg x^{2r-1}`$ after rescaling.

The two-block bound and $`F_j-f_{j-1}-f_j<T`$ give frame exponent at most $`T`$ off $`M`$. The split last block uses $`A-2r=0`$, and extra cross blocks involving the small last component have an extra factor $`x^{-1}`$ in squared length. Normalization costs bounded factors. Along $`M`$ each earlier group has mass at most $`x^{T+E-P+o(1)}`$. The final group has mass $`x^{T+E+o(1)}`$, but $`H-s_k<T+E-P`$. Cauchy–Schwarz gives the stated frame bounds in every direction.

Finally the row Gram lower bounds give, for a constant $`c_0>0`$,

```math
BB^*\succeq c_0\left(x^T I_{D_{-1}}+ \sum_{j<k,\ j\ge0}x^{T-s_j}I_{D_j}+x^{T+E-r}I_{D_k}\right).
```

Use $`G_{j+1}`$ for $`D_j`$, since $`F_{j+1}-s_{j+1}-f_j=T-s_j`$, and $`G_k`$ for the last block. The small last components cost $`x^{-1-s_j+o(1)}(1+x^{F_j-r})=o(x^{T+E-r})`$ by $`|a+b|^2\ge |a|^2/2-|b|^2`$ and (A.1). The same group estimates give the successor lower bounds. Set $`R=B^*(BB^*)^{-1}B`$. For $`j<k`$ its diagonal on $`G_j`$ is $`O(x^{-s_j}(x^{-T+s_j}+x^{-1-T-E+r}))=O(x^{-T})`$. Use $`s_k>r-E`$ for the final group. The centre is in $`D_{-1}`$ and the added columns have weight zero. ∎

This projection reconstructs one weighted matrix. The construction supplies neither a common row space for all centres nor the all-centre error estimate used in Section 5. It imposes no common integral label. Thus it does not obstruct a method exploiting those features or give a counterexample to the subsum conjecture.

## B Arguments for the two algebraic inputs

We include the following derivations so that the two inputs can be examined independently of the reductions in Section 4. These arguments use only the data in the respective statements and, in the lattice argument, weak stability of tensor products.

### B.1 The unprojected tangent kernel

Write $`m=\dim W`$ and $`\psi_t(y)=t\otimes y+y\otimes t`$. All heights of spaces use saturated lattices. Wedge $`t`$ with $`d-1`$ independent additional columns, subtract $`t`$ and divide each by its prime. Hence $`d\log x=O(x)`$. Independent square columns give $`h(W)=O(m\log x)`$, and $`m\log x=O(xR)`$. The next two observations control what may be lost in a quotient.

**Contraction with a rank budget.** In a weakly stable lattice $`V`$ let $`U`$ be a rational subspace in its square. Write $`f_U(C)`$ for the dimension lost by $`U`$ when both slots are projected modulo a real space $`C`$. In a product with a fixed weakly stable first factor one may instead project only the second slot. Let $`l=\dim U\le m,\ h(U)=O(m\log x)`$. Fix $`S=\eta\log x,\ 0<2\eta<a-r`$. There is a weakly stable quotient $`P:V\to E`$ of operator norm at most $`e^S`$, with $`\operatorname{rank}\ker P=O_\eta(m/R)`$, in which the projected space loses at most $`R\dim C`$ for every further $`C`$.

Enlarge the varying linear lengths by $`e^S`$, increasing tensor height by at most $`2lS`$. In the following operations $`V,U`$ denote the current lattice and current tensor space.

*Equality quotient.* Whenever a nonzero primitive sublattice $`D\subset V`$ has covolume one, take the orthogonal quotient by $`D`$. Lift a basis of any sublattice of $`V/D`$ and append it to a basis of $`D`$. The volume equals the quotient volume since $`\det D=1`$. Hence the quotient is weakly stable. For the induced tensor projection $`Q`$, let $`L`$ be the saturated lattice of $`U`$, $`K=L\cap\ker Q`$. Extend a basis of the primitive kernel $`K`$ to one of $`L`$ and project the added vectors orthogonally off $`\operatorname{span}K`$. Their volume is $`\det L/\det K`$. Further projection by $`Q`$ is contractive, and saturation decreases image covolume. Tensor stability gives $`\det K\ge1`$, including the rank-zero convention. Thus the projected height cannot increase. Repeat while equality occurs.

*First equality time.* If there is no equality and the loss test fails for a real space $`C`$, then $`c=\dim C>0`$. At time $`s`$ multiply lengths in $`C`$ by $`e^{-s}`$ and leave $`C^\perp`$ fixed. The full lattice volume is $`e^{-cs}\det V`$, so by $`s_0=\log(\det V)/c>0`$ some equality must occur. On $`[0,s_0]`$ any rank-$`i`$ sublattice reaching volume one has initial volume at most $`e^{i s_0}`$, by the lower singular bound. Only finitely many basis wedges satisfy this bound, since $`\bigwedge^i V`$ is discrete. The candidate volume functions over all ranks are continuous, finite in number and strictly above one at zero. Their first hitting time is positive and attained. No sublattice has yet dropped below one.

*Tensor height.* In the old metric the kernel of projection by $`C`$ in both slots is the orthogonal sum of $`C\otimes C`$, $`C\otimes C^\perp`$ and $`C^\perp\otimes C`$. The new length factors on these pieces are $`e^{-2s},e^{-s},e^{-s}`$. In the one-slot version the killed part has factor $`e^{-s}`$. Take an old orthonormal basis of $`U`$ beginning with a basis of its intersection with this kernel, of dimension $`f_U(C)`$. The first vectors have new lengths at most $`e^{-s}`$, all others at most one. Hadamard's inequality bounds the ratio of the new and old volumes by $`e^{-sf_U(C)}`$. This ratio applies to the same integral lattice even for irrational $`C`$. Each shrink is followed by an equality quotient, decreasing the varying rank by at least one. The procedure thus terminates. The terminal tensor height is nonnegative, whence the total $`B=\sum s\dim C`$ obeys $`RB\le h(U_{\rm initial})+2lS`$.

*Kernel accounting.* At each stage follow the kernel of the remaining composite map to the final lattice. Each equality sublattice lies in that kernel. Quotienting preserves the kernel volume by the lifted-basis identity above. Each shrink decreases the log volume on any subspace by at most $`s\dim C`$, by the product of the smallest singular values. At the end this kernel is zero. Just after enlargement its height was at least $`S\operatorname{rank}\ker P`$, giving $`S\operatorname{rank}\ker P\le B`$. All operations after enlargement are contractive.

To retain a metric on the original lattice, freeze each discarded piece at its equality metric and change only the current orthogonal complement. The accumulated kernel has covolume one by induction, since each added quotient piece has covolume one. It remains weakly stable. Indeed, any sublattice volume dominates the product of its intersection volume with the frozen part and its projected image volume, by projecting off the intersection and then off the full frozen part. The same argument proves weak stability of the full lattice at each step. Finally any linear sublattice height increases by at most $`B`$ on returning to the original metric, by the same singular-value bound and reversal of the initial enlargement.

**Height after removing a primitive vector.** Let $`E`$ be weakly stable, $`v`$ primitive, $`F=E/\mathbb Zv`$. Every sublattice in $`F`$ has height at least $`-\log\|v\|`$ by lifting together with $`v`$. For a rational subspace $`U'`$ of $`F^2`$ (here $`F^2`$ denotes the tensor square) satisfying $`f_{U'}(C)\le L\dim C`$, we claim

```math
h(U')\ge -2L\log\|v\| .
```

The same bound works in a single varying slot with the other factor weakly stable. To see this, repeatedly take in the current quotient a primitive sublattice of least height per rank, of maximal rank among ties, stopping when this minimum is nonnegative. Minima exist by exterior discreteness, and the successive averages increase by lifting and adding volumes. Indeed, the full preimage of a primitive sublattice of the quotient has height and rank equal to the respective sums for the two pieces. A smaller next average would contradict minimality of the first, and an equal one would contradict maximality of its rank. Write $`-\delta_i<0`$ for these averages, repeated by rank. The sum of $`\delta_i`$ is at most $`\log\|v\|`$ by applying the preceding lower bound to the whole negative prefix. Assign weight zero to the final quotient. Each successive piece becomes weakly stable after multiplying lengths by $`e^{\delta_i}`$. Filter the tensor product by decreasing total weight, using bases adapted to the primitive flag. The successive orthogonal quotients are direct sums of products of the corresponding pieces. After rescaling by their weight they are weakly stable by tensor stability and the elementary kernel-image inequality for direct sums. Intersecting the filtration with $`U'`$ and comparing the resulting volumes therefore costs at most the sum of the weights with multiplicity on this induced filtration. More explicitly, lift a basis of each successive image of the intersection lattice in the graded piece. The lifted volume dominates the product of the image volumes. In a piece of weight $`w'`$ an image of rank $`b'`$ has height at least $`-b'w'`$ because scaling by $`e^{w'}`$ makes the piece weakly stable. With an adapted integral basis, each tensor projects modulo strictly larger total weights to the product of its orthogonal quotient components. Equal-weight blocks from different pairs are orthogonal. For $`u>0`$, the subspace of tensor weight at least $`2u`$ is killed on taking the quotient by the linear prefix of weights at least $`u`$. The multiplicity above $`2u`$ is thus at most $`L\#\{i:\delta_i\ge u\}`$. Integrating gives the claim.

**First quotient and lifts.** Apply the first observation to $`W`$, retaining the full changed metric on $`\Lambda`$, with kernel $`A`$ and quotient $`E`$. The total dimension removed here and in the single-slot operation below is $`O_\eta(m/R)<d/2`$ for sufficiently large fixed $`C_0`$. Both projected tags must be nonzero. Otherwise every projected building column is divisible by its own prime and has length at most $`x^{r+2\eta+o(1)}<p_i`$, contradicting spanning. Write $`Pt=g v`$ with $`v`$ primitive, $`W_E=P^{\otimes2}W`$, $`L_E=W_E\cap E^{\otimes2}`$ and $`\pi:E^{\otimes2}\to F^{\otimes2}`$ for $`F=E/\mathbb Zv`$. Let $`B_E=\{y\in E:\psi_v(y)\in L_E\}`$ and let $`T_E`$ be the torsion order of $`E^{\otimes2}/(L_E+\psi_v(E))`$. Then

```math
\operatorname{rank}B_E\le R,\qquad h(B_E)+\log T_E\ll xR .
```

Indeed $`W_E`$ is symmetric and contains $`v^2`$. In an integral basis beginning with $`v`$, the symmetric kernel of $`\pi`$ is generated by $`v^2`$ and the off-diagonal pairs $`\psi_v(e_i)`$. The diagonal generator is already in $`L_E`$, so $`T_E`$ equals the saturation index of $`\pi L_E`$ in its span. Explicitly, in the symmetric lattice this is quotienting out the whole kernel, and the symmetric lattice itself is primitive in the full tensor lattice. The kernel on $`L_E`$ has rank $`b_E=\operatorname{rank}B_E=f_{W_E}(\mathbb Rv)`$ and covolume $`2^{(b_E-1)/2}\|v\|^{b_E}\det B_E`$, by separating $`v`$ from its orthogonal complement. In $`\pi W_E`$ the loss is at most $`2R\dim C`$ for positive-dimensional $`C`$, by taking its preimage. The second observation bounds its height below by $`-4R\log\|v\|`$. Compare these volumes with $`h(W_E)\ll m\log x`$.

Lift an integral basis of $`B_E`$ to a lattice $`\widetilde B\subset \Lambda`$ with sum of log lengths $`O(xR)`$. For detail, successive independent shortest vectors of lengths $`\lambda_i`$ in a rank $`b`$ lattice of height $`h`$ satisfy $`\sum\log\lambda_i\le h+(b/2)\log b`$. Scale the associated orthogonal coordinates by $`1/\lambda_i`$. A vector with last nonzero coordinate $`i`$ has original length at least $`\lambda_i`$, hence scaled length at least one. The packing bound gives the estimate. A basis adapted to saturated prefixes is obtained by lifting each successive generator and reducing by the earlier short vectors, giving lengths at most $`(i+1)\lambda_i/2`$. In lifting again from $`E`$, reduce along the covolume-one kernel $`A`$ in the same manner. Its residual cost per lift is $`e^{O(d\log d)}`$ in length, hence $`O(x)`$ in log length.

**The mixed term.** Adjoin $`\psi_t(\widetilde B)`$ to $`W`$ to form the rational space $`W_+`$ with saturated lattice $`L_+`$. Form

```math
U=(1\otimes P)(W\cap\ker P^{\otimes2}),\qquad U_+=(1\otimes P)(W_+\cap\ker P^{\otimes2})\subset (A\otimes E)_{\mathbb Q}.
```

Then $`h(U)\ll m\log x,\ \dim U_+-\dim U\ll R`$, and

```math
h(W_+)+h(U_+)+\log I_+\ll xR,\quad I_+=[\operatorname{sat}(P^{\otimes2}L_+):P^{\otimes2}L_+].
```

Indeed adjoining the lifts has the asserted height cost by Hadamard. Factoring each projection into kernel and image bounds their heights and the index separately, since both saturated heights are nonnegative. For $`p\nmid gT_E`$, if $`\Phi(y)=0\bmod p`$, then $`Py\in B_E+pE`$ by saturation. Write $`y=a_0+b_0+pz,\ a_0\in A,\ b_0\in\widetilde B`$. Thus $`\psi_t(a_0)=l+pd_0,\ l\in L_+`$. If $`p\nmid I_+`$, the equation $`P^{\otimes2}l=-pP^{\otimes2}d_0`$ allows a lift $`l'\in L_+`$ of $`P^{\otimes2}d_0`$. Apply $`1\otimes P`$ to $`l+pl'`$ to conclude

```math
a_0\otimes Pt\in (U_+\cap(A\otimes E))+p(A\otimes E).
```

For an exact kernel vector the same argument uses exact relations.

Apply the contraction observation to $`U`$, keeping $`A`$ fixed, to obtain $`P':E\to E'`$. It is essential to budget this contraction using $`U`$, whose height is $`O(m\log x)`$. The larger $`U_+`$ has only an $`O(xR)`$ height bound, which would not by itself give the required rank budget. We apply the resulting map to $`U_+`$ afterwards and charge the $`O(R)`$ additional dimensions in full. Write $`P'Pt=g'v'`$ with $`v'`$ primitive and $`J_+=(1\otimes P')U_+`$, of height $`O(xR)`$. Its one-slot loss is at most $`R\dim C+O(R)`$ by the extra dimensions. For the map $`a_0\mapsto a_0\otimes v'`$ modulo the saturated lattice of $`J_+`$, write $`B_A`$ for its kernel and $`T_A`$ for the cokernel torsion order. As before, $`\operatorname{rank}B_A\ll R,\ h(B_A)+\log T_A\ll xR`$. Here the kernel of projection in the second slot is simply $`A\otimes v'`$. The height bound after projection follows from the one-slot observation, pulling back each positive-dimensional space at a cost of one extra dimension. This gives $`a_0\in B_A+pA`$ away from $`g'T_A`$, and $`a_0\in B_A`$ for an exact relation.

**Returning to the original lattice.** Let $`D_0=\operatorname{sat}(\widetilde B+B_A)`$. It contains $`K_0`$, has rank $`O(R)`$, and has height $`O(xR)`$, also in the original metric by the contraction budget. Outside primes dividing $`gT_E I_+g'T_A`$, every solution modulo $`p`$ lies in $`D_0+p\Lambda`$. The log of this product is $`O(xR)`$. Let $`T_0`$ be the saturation index of $`(W\cap\Lambda^{\otimes2})+\psi_t(D_0)`$. Extend a basis of $`K_0`$ to one of $`D_0`$ and append the images of the extra basis vectors to a basis of the saturated lattice of $`W`$. Project off $`K_0`$ before applying the map modulo $`W`$. This gives

```math
\log T_0+h(K_0)\le h(W)+h(D_0)+ (\operatorname{rank}D_0-\operatorname{rank}K_0)\log(2\|t\|).
```

Outside the previous product and $`T_0`$, saturation on $`D_0`$ now gives exactly $`K_0\bmod p`$ as kernel in $`\Lambda/p\Lambda`$. By Smith normal form every prime dividing $`N_0`$ occurs in the combined product. In particular,

```math
\operatorname{rad}N_0\mid g\,g'\,I_+\,T_E\,T_A\,T_0 .
```

The factors $`g,g'`$ are the two tag contents, while $`I_+`$ was needed to lift the intermediate image modulo a prime. Taking logs, with the preceding estimate for $`\log T_0+h(K_0)`$, proves the claimed bound in Input 1.2. This argument detects which primes occur and gives no bound here for their multiplicities.

### B.2 Bounded recovery without a uniform singular gap

We detail the real-variable argument for Input 1.4. Differentiating rational representations of multilinear maps has precedents, including [9, 10]. Here the specific requirements are the loss of a factor $`s`$ per open slot and polynomial coefficient bounds in the same representation.

Let $`V`$ be the Euclidean column space, $`I=\{1,2,3\}`$, and $`\Phi(a,b,c)=(a(u_i)b(u_i)c(u_i))_i`$ with output space $`U`$. For each slot $`j`$ choose $`s`$ variable covectors $`w_{j,h}`$ with coordinates in $`[-1,1]`$. For $`S\subseteq I`$ leave slots in $`S`$ open, inserting the chosen covectors in the other slots. The resulting array is a matrix

```math
\Gamma_S:\bigotimes_{j\notin S}\mathbb R^s \longrightarrow U\otimes\bigotimes_{j\in S} V .
```

Let $`L_S`$ be the concatenation of $`\Gamma_R\otimes I_{V^{\otimes(S\setminus R)}}`$ for $`R\subsetneq S`$, with the specified slot ordering and an empty matrix for $`S=\varnothing`$.

For $`\ell=|S|`$ choose $`K_\ell=x^{c_\ell}`$, $`\eta_\ell=x^{-e_\ell}`$, $`\lambda_\ell=(\eta_\ell/K_\ell)^2`$. Suppress $`S`$ on the right and put

```math
\begin{aligned} B_S&=(L^*L+\lambda_\ell I)^{-1}L^*\Gamma,\qquad R_S=\Gamma-LB_S,\qquad T_S=\binom{R_S}{\sqrt{\lambda_\ell}B_S},\\ P_S&=(I+\eta_\ell^{-2}T_S^*T_S)^{-1}. \end{aligned}
```

Thus $`\|T_Sz\|^2`$ is the minimum of $`\|\Gamma_Sz-L_Sb\|^2+\lambda_\ell\|b\|^2`$. The norms of $`P_S,R_SP_S,B_SP_S`$ are bounded by $`1,\eta_\ell,K_\ell`$, respectively. Their entries are rational functions on the cube with no poles and polynomial degrees bounded by a fixed power of $`x`$, independently of the exponents in the regularization. This follows by taking common denominators and adjugates in a fixed number of matrix operations of polynomial size. There is one interior point where every first partial derivative of every entry is bounded by its indicated bound times $`x^{C_1}`$, with $`C_1`$ independent of the regularization. Indeed, on each coordinate line a bounded rational function of degree $`D`$ has at most $`2D+1`$ monotone pieces unless constant, so its total variation is at most $`2(2D+1)`$ times its bound. Integrate and apply Markov's inequality and a union bound. Evaluate all matrices at this one point after differentiation.

Let $`r_S`$ count the singular values of $`T_S`$ strictly above $`\eta_\ell`$. The hypothesis gives $`r_\varnothing\le m`$. For $`S'=S\cup\{j\},\ j\notin S`$, differentiate $`\Gamma_SP_Se=L_SB_SP_Se+R_SP_Se`$ for a coordinate vector $`e`$ in all coordinates of $`w_{j,h}`$, restoring the new slot. The derivative on the inserted covector on the left gives $`\Gamma_{S'}((P_Se)_h)`$, with the subscript denoting the $`h`$-slice. The derivative of $`P_Se`$ uses the $`\Gamma_S\otimes I`$ block of $`L_{S'}`$. Differentiation of the other generator matrices uses the blocks indexed by $`R\cup\{j\}\subsetneq S'`$, and differentiation of their coefficients uses the blocks indexed by $`R`$. Consequently the displayed slice has a representation in $`L_{S'}`$ with coefficient norm $`\le x^{C_2}K_\ell`$ and error $`\le x^{C_2}\eta_\ell`$. Only the derivative of the residual contributes to this last error. Summing squares over $`e,h`$ and using the minimum formula gives

```math
\|(I_s\otimes T_{S'})P_S\| \le x^{C_3}(\eta_\ell+\eta_{\ell+1}K_\ell/K_{\ell+1}).
```

When the right side is less than $`\eta_{\ell+1}/4`$, $`P_S`$ has inverse norm at most two on the small right singular subspace of codimension $`r_S`$. The min-max principle now implies $`s r_{S'}\le r_S`$.

Let $`D_S`$ project onto the $`r_S`$ large right singular vectors. Expand

```math
\Gamma_S=\Gamma_SD_S+L_SB_S(I-D_S)+R_S(I-D_S).
```

The last two coefficient and error norms are bounded by $`K_\ell,\eta_\ell`$. Starting at $`\Phi=\Gamma_I(1)`$, expand the proper-subset terms recursively. At each $`S`$ merge all retained terms using a single orthonormal basis of the image of $`D_S`$. Their number at that subset is at most $`m/s^{|S|}`$. The total error is bounded by $`x^{C_4}\sum_{\ell=0}^3\eta_\ell\prod_{i>\ell}K_i`$, since each branch has strictly decreasing subset sizes. Choose a constant $`C>\max_i C_i+10,\ c_\ell=(\ell+1)C,\ e_\ell=B+C+ \sum_{i>\ell}(c_i+C)`$. This enforces the strict singular comparison and bounds total error by $`x^{-B}`$. Every retained coefficient is polynomially bounded. The top rank is zero since $`m<s^3`$. Taking output coordinates now gives common generators in the complementary slots with exactly the counts of Input 1.4.

## Contributions and review

ZougeKanade initiated and directed this work and decided to publish it as a conditional result. Zouge Mathematics is the project name. AI agents in OpenAI Codex developed the arguments, examples and programs, drafted the paper and carried out internal checks. We thank How-Tze for the two public notes discussed in Section 1. MiniMax M4 reviewed an earlier version in two stages. Its review did not cover the revised text or verify all inputs. The numerical checks test stated inequalities only. The paper has not undergone human peer review or formal verification. Inputs 4.1, 4.2 and 4.4 remain hypotheses.

## References

- [1] T. F. Bloom (ed.), [Erdős Problem 312](https://www.erdosproblems.com/312). See also the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/312.lean).

- [2] S. Korsky, *Approximating 1 by sums of unit fractions*, [arXiv:2607.04157](https://arxiv.org/abs/2607.04157).

- [3] V. Reis and T. Rothvoss, *The subspace flatness conjecture and faster integer programming*, [arXiv:2303.14605v5](https://arxiv.org/abs/2303.14605v5).

- [4] H. Chen and Y. Yuan, *On the tensor product of semistable Hermitian adelic vector bundles over an adelic curve*, [arXiv:2611.28474v1](https://arxiv.org/pdf/2611.28474v1#page=6), Theorem 1.2.

- [5] *A power improvement for reciprocal subsums approaching one from below*, [Part IV, version 1.2.2](https://github.com/ZougeKanade/math/blob/v1.2.2/preprints/001-reciprocal-subsums/companions/Part-IV/Manuscript.md).

- [6] Supplement on block projections and sampling, [discussion 10217, comment 20361568](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217#discussioncomment-20361568).

- [7] How-Tze, temporary deletions and varying widths, [discussion 10217, comment 20362391](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217#discussioncomment-20362391).

- [8] How-Tze, local reconstruction and contraction estimates, [discussion 10217, comment 20363018](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217#discussioncomment-20363018).

- [9] A. Cohen and G. Moshkovitz, *Partition and analytic rank are equivalent over large fields*, [arXiv:2102.10509v5](https://arxiv.org/abs/2102.10509v5).

- [10] G. Moshkovitz and D. G. Zhu, *Schur complements for tensors and multilinear commutative rank*, [arXiv:2603.11038v1](https://arxiv.org/abs/2603.11038v1).
