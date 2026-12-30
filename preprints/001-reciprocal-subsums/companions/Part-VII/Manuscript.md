# Mixed ranks and square projections for reciprocal subsums

*A conditional bound for Erdős problem 312*

**ZougeKanade · Zouge Mathematics 001-VII · 30 December 2026**

[PDF](Manuscript.pdf) · [LaTeX](Manuscript.tex) · [中文摘要](摘要.md) · [Evidence and code](Evidence.md) · [Series](../README.md)

## Abstract

Under explicit arithmetic hypotheses, a list of reciprocal mass greater than $`K\gt 1`$ has a subsum in $`(1-\exp(-cK^{65/118}),1]`$. We prove a transfer from mixed tensor ranks to row bounds for the original squared Gram matrix, using a common set of indices. A projection estimate tests the resulting energy against the measured residual lengths. An exact rational certificate excludes the prescribed arrays on 48 intervals. The arithmetic construction of these arrays from a counterexample sequence remains unproved. The bound for reciprocal sums is conditional. We do not obtain exponent one.

## 1. The question and the result

For a finite list $`b=(b_i)`$ of nonnegative integers, put $`1/0=0`$ and write

```math
 M(b)=\sum_i\frac1{b_i},\qquad S_I(b)=\sum_{i\in I}\frac1{b_i}.
```

Equal entries have separate indices. We call the list $`x`$-avoiding if none of the $`S_I(b)`$ belong to $`(1-\exp(-x),1]`$. The question of Erdős and Graham [1] asks for the linear exponent in $`K`$. The version in [7] allows a lower bound on the list length depending on $`K`$. In its nonnegative integer convention, appending zeros and then omitting those indices from the chosen subsum removes this length restriction. Korsky [2] obtains a gap at most $`\exp(-c\sqrt{K\log K})`$ for sufficiently large $`K`$. The proof below concerns a different, conditional estimate.

**Theorem 1.1 (conditional).** Suppose that for every sequence of $`x`$-avoiding lists with $`x\to\infty`$ and $`M(b)/x^A\to\infty`$, Input R of Section 2 supplies a subsequence and one applicable row of Section 6 on which all required cases of Z, P, M and W hold simultaneously for the same table and the same selected indices. Here $`A=118/65`$. At a shared endpoint choose one entire row. There is a constant $`c\gt 0`$ such that every finite list with $`M(b)\gt K\gt 1`$ admits a set of indices $`I`$ with

```math
             1-\exp(-cK^{65/118})\lt S_I(b)\le 1 .
```


The proof needs a bound for the mass of avoiding lists at the precise power $`118/65`$, with a bounded multiplicative constant. An estimate of the form $`x^{118/65+o(1)}`$ alone would lose the stated endpoint.

Part VI [4] uses a different set of hypotheses for every fixed $`\gamma\lt 364250000/687912301`$ with $`\gamma\gt 0`$. In particular it includes $`0.5295`$. No implication from those hypotheses to the new ones is asserted. With the new hypotheses the exponent is $`65/118=0.5508474576\ldots`$.

### 1.1. What can be checked separately

Sections 3–5 use real inner product spaces, ranks and norms. They do not require the arithmetic origin of the vectors. The key step is to start with a mixed rank after one change of lattice and improve an estimate on the old vectors without repeating that change. The row estimates must hold simultaneously for all retained centres. An improved estimate at a single centre would not justify the trace argument.

Section 6 records the precise numerical tests. It has two purposes. It fixes the input strengths required from arithmetic, and it proves that these strengths suffice throughout the parameter interval. The tables and code test the second assertion. Section 7 explains some obstacles to deriving the first assertion from an arbitrary avoiding list.

## 2. Arithmetic inputs and normalizations

All limits are along sequences $`x\to\infty`$. Write $`P\lesssim Q`$ for $`P\le x^{o(1)}Q`$ with nonnegative quantities. In estimates indexed by a family the loss is uniform over that family. Subsequence statements below must continue to hold after further restriction. All vector spaces used in the analytic argument are finite-dimensional and real, with Euclidean tensor products. The star denotes the adjoint. An unqualified norm on operators is the operator norm.

Fix the constants

```math
 \begin{aligned}
 \sigma&=12/65,& A&=2-\sigma=118/65,& B&=A-1,\\
 j&=3/2,& T&=A-j=41/130,& \theta&=10^{-7}.
 \end{aligned}
```

For $`0\le p\le 6/65`$ set $`r=1-p`$, $`w=2r-A=\sigma-2p`$. Each row of the certificate specifies a closed range for $`p`$, a bound $`Q_0`$, two positive parameters $`U,b`$, an initial test $`k_0`$ and five tests indexed by $`l=1,\ldots,5`$. The letter $`b`$ in a profile denotes a step size. The list in Theorem 1.1 will no longer be denoted by this letter in the proof. Put

```math
 H_0=1,\qquad H_l=j+(l-1)p+2l\theta\quad (1\le l\le 5),
 \qquad \beta=b+5\theta .
```


### 2.1. The reduction

**Input R (arithmetic reduction).** If there are $`x`$-avoiding lists along a sequence for which the ratio of the mass to $`x^A`$ tends to infinity, one can pass to a subsequence and choose a profile containing a limiting parameter $`p`$. The following parent and selected table can be prepared on that subsequence. The joint hypothesis of Theorem 1.1 requires the applicable bounds Z, P, M and W below for this same construction.

There is a parent table in a Euclidean lattice $`\Lambda`$ of rank $`x^{r+o(1)}`$. A nonzero label $`z`$ and columns $`Z_i`$ span its rational space. With distinct primes $`q_i`$ they satisfy

```math
 \log^+\|z\|=O(x),\qquad \|Z_i\|\lesssim x^r,\qquad
 q_i\ge x^{A-o(1)},\qquad Z_i-z\in q_i\Lambda .
```

The parent may have additional indices. A choice of indices and a common linear image give columns $`\widehat Z_i`$, indexed by $`N=x^{A+o(1)}`$ of them. Their actual square rank is

```math
  \dim\mathrm{span}\{\widehat Z_i^{\otimes 2}:1\le i\le N\}
                 =x^{d+o(1)},\qquad 0\le d\le A .
```

This is a dimension of a span before any approximate rank cutoff. It may be measured after changing the lattice. For every subset $`J`$ in this choice the density bound required from the construction is

```math
 |J|\lesssim x^{A-d}\dim\mathrm{span}\{\widehat Z_i^{\otimes 2}:i\in J\}.
```

The remaining inputs concern the same prepared table. The finite-dimensional exclusion uses only the size $`N`$, the parameter $`d`$, and one applicable row from R. The prime labels, lattice and density describe the proposed source of these data and are used for interpretation in Section 7. Only the indicated cases are required. When two rows meet, the construction may choose either complete row. Mixing their parameters is not permitted.

**Input Z (small square rank).** For $`d\le1`$, the selected family has $`N\lesssim x^{1+Q_0}`$.

For $`d\gt 1`$, take the largest $`l\in\{0,\ldots,5\}`$ with $`H_l\lt d`$, and put $`\tau=A-d`$. If $`l\lt 5`$, then

```math
                 \tau\ge t_l:=T-lp-2(l+1)\theta .
```

In particular, equality $`d=H_k`$ is assigned to the preceding level. For $`l=0`$ the test is $`k_0`$. For $`l=5`$ the fifth test is always zero and denotes exactly the terminal estimate $`U+9b\gt 2w`$.

### 2.2. Data before and after projection

**Input P (square projections).** For $`l\ge1`$ there are unit vectors $`u_i\in E`$, fixed pair spaces $`Q_{12},Q_{13},Q_{23}\subset E^{\otimes 2}`$ of dimension $`\lesssim x`$, and a subspace $`L\subset E^{\otimes 3}`$ of dimension $`\lesssim x^j`$. Each of the two partial traces of each orthogonal projector $`\Pi_{Q_{ab}}`$ has norm $`\lesssim x^p`$. Write $`D_{ab}`$ for the isometric inclusion of $`Q_{ab}\otimes E`$ into the three slots in the indicated order. With $`c_i=u_i^{\otimes2}`$, require

```math
 \begin{aligned}
 \mathrm{dist}\bigl(u_i^{\otimes3},L+\sum_{a\lt b}\mathrm{im}\,D_{ab}\bigr)
       &\le x^{-40},\\
 \sum_i\|\Pi_{Q_{ab}}c_i\|^2&\lesssim N x^{-U}
                      \quad\text{for each pair},\\
 \sum_i\sum_{ab\in\{13,23\}}\|D_{ab}^*(f_i\otimes u_i)\|^2
       &\lesssim N x^{-\beta}.
 \end{aligned}
```

The last bound is required for every choice of vectors $`\|f_i\|\le1`$ in $`E^{\otimes2}`$, including choices made after restricting the indices.

The orthogonal projections $`C_1,\ldots,C_l`$ on $`E^{\otimes2}`$ have nested ranges with $`C_k C_{k-1}=C_k`$, where $`C_0=I`$. They satisfy $`C_1Q_{12}=0`$ and $`\dim\ker C_k\lesssim x^{H_k}`$. Put

```math
 \lambda_{ki}=\|C_kc_i\|,\qquad f_{ki}=C_kc_i/\lambda_{ki},
 \qquad \Big\|\sum_i f_{ki}f_{ki}^*\Big\|\lesssim x^{A-H_k+\theta}
                 \quad(1\le k\le l).
```

The projections are fixed before the last length selection. On the selected family, still of size $`x^{A+o(1)}`$, the last lengths obey

```math
           \lambda_{li}^2=x^{-2w+v+o(1)},\qquad 0\le v\le 2w .
```

In particular all the displayed normalizations are defined. For $`l=0`$, use $`v=2w`$ and no projection conditions. The $`u_i`$ for this case come from Input M below.

**Input M (mixed ranks and separation).** For a positive integer test $`k\in\{1,2,3\}`$, require the following data through order $`k`$. A mixed test, denoted by M in the table, requires order zero, or order one when its cut flag is set. A test numbered zero needs no mixed data. There is also no mixed requirement at $`l=5`$.

There are unit vectors $`V_i`$ in a second space and the original unit vectors $`u_i`$, with $`y_i=V_i\otimes u_i`$, such that

```math
 \begin{aligned}
 \Big\|\sum_i u_i u_i^*\Big\|&\lesssim x^{B+p},&
 \Big\|\sum_i V_i V_i^*\Big\|&\lesssim x^\tau,\\
 \mathrm{rank}(y_i:i)&\lesssim x^{d+p},&
 \mathrm{rank}(V_i\otimes y_i^{\otimes h}:i)
            &\lesssim x^{d+(h+1)p}\quad(1\le h\le k).
 \end{aligned}
```

Here rank is the dimension of the span. For an order-zero request the last list is empty. The separation requirement is as follows. For every fixed $`\eta\gt 0`$, on any further subsequence one cannot find $`x^{F+o(1)}`$ indices, $`F\gt p`$, and subspaces of dimension $`\lesssim x^f`$, $`f\lt \min(F,1)-p`$, such that every selected $`V_i`$ has squared distance $`\lesssim x^{-v-\eta}`$ to the corresponding subspace. This excludes every fixed positive gain, however small. There is one subspace for the entire group at each $`x`$.

**Input W (initial angular window).** Only a mixed test needs this input. For its pair $`Y,g`$, all centres $`e=u_h`$ on the retained family satisfy, for each fixed $`Z\lt Y`$,

```math
 \sum_{i:\,a_i\ge x^{-Z}}a_i\lesssim x^{B-g},\qquad
                        a_i=|\langle u_i,e\rangle|^2 .
```

Call this statement $`W(Y,g)`$. The bound must be uniform in the choice of the index $`h`$. The centre need not be arbitrary in the ambient sphere.

The inputs are hypotheses. In particular they do not follow here from a claim that a numerical procedure has found the indicated parameters. The proof below will not use an assumed lower bound on $`v`$ beyond $`v\ge0`$, or any assumed improvement on $`U`$.

## 3. Reconstruction with a common set of indices

This section and the next two prove statements about arrays satisfying the displayed bounds. They can be used without Input R. The projections and all ambient subspaces will remain fixed during deletions.

**Lemma 3.1 (simultaneous reconstruction).** Consider a fixed finite number of matrices with the same $`N=x^{A+o(1)}`$ column indices and column norms at most one. For a matrix $`X`$ let $`R_X\ge1`$ be an upper bound on its rank. One may retain $`N-o(N)`$ common indices such that every retained column has a representation

```math
          X_i=\sum_{j\ \mathrm{retained}} a_{ji}X_j+e_i,\qquad
  \sum_j |a_{ji}|^2\lesssim R_X/N,\qquad \|e_i\|\le x^{-50}.
```

The coefficients may depend on the matrix and the target. The target itself is allowed among the sources.

**Proof.** At any stage use the currently retained columns to form

```math
       P=X^*(XX^*+\delta I)^{-1}X,\qquad \delta=x^{-100}.
```

One has $`0\preceq P^2\preceq P\preceq I`$ and $`\|X(I-P)\|\le\sqrt\delta/2`$, by singular values. If any diagonal entry exceeds $`R_X(\log x)^2/N`$, delete this index from every matrix. The potential for that matrix,
$`\log\det(I+XX^*/\delta)`$, decreases by $`-\log(1-P_{ii})\ge P_{ii}`$, by the rank-one determinant identity. All other potentials are nonincreasing. Each starts at most $`R_X\log(1+N/\delta)`$. Charging each deletion to one offending matrix gives $`O(N/\log x)`$ deletions. At termination the columns of $`P`$ give the coefficients, since $`(P^2)_{ii}\le P_{ii}`$. This proves the lemma.

Applied to the mixed matrices, the squared coefficient budgets are $`x^{p-\tau+o(1)}`$ for $`y_i`$ and $`x^{(h+1)p-\tau+o(1)}`$ for $`V_i\otimes y_i^{\otimes h}`$. The separation and covariance conditions pass to the retained set. In subsequent proofs use $`N`$ for its size. All scale statements are unchanged.

**Lemma 3.2 (successive contractions).** Under Input M through order $`k\ge1`$, if $`\tau\gt 2p`$ and $`d\gt 1`$, then

```math
                  v\ge k\tau-\frac{k(k+5)}2p .
```

The same conclusion holds for every shorter positive prefix.

**Proof.** The Gram matrix of the $`y_i`$ has trace $`N`$ and rank $`\lesssim x^{d+p}`$. Its squared Frobenius norm is at least the trace squared divided by the rank. Hence for some $`e=y_{i_0}`$, setting $`\rho_i=|\langle e,y_i\rangle|^2`$, one has

```math
               \mu=\sum_i\rho_i\gtrsim x^{\tau-p}.
```

The part below $`x^{-4}`$ contributes at most $`Nx^{-4}=o(\mu)`$, since $`(A-4)-(\tau-p)=d+p-4\lt 0`$. Choose a dyadic class carrying at least a reciprocal logarithmic fraction of the remaining sum. Passing to a subsequence gives $`x^{F+o(1)}`$ entries of size $`x^{-z+o(1)}`$, with $`0\le z\le4`$ and $`\mu=x^{F-z+o(1)}`$.

Write the centre as $`V_{i_0}\otimes u_{i_0}`$. The two covariance bounds and Cauchy–Schwarz give

```math
 x^{2F-z+o(1)}\le\Big(\sum_i\sqrt{\rho_i}\Big)^2
              \lesssim x^{\tau+B+p}.
```

Together with $`F-z\ge\tau-p`$ this implies $`p\lt F\le B+2p=1-w\le1`$. The possibility $`F=1`$ is covered by the separation hypothesis.

Choose a small fixed $`\epsilon\gt 0`$ with $`f=F-p-\epsilon\gt 0`$. Starting at the zero space $`E_0`$, enlarge $`E_{h-1}`$ by at most $`\lceil x^f\rceil`$ leading eigenvectors of
$`\sum_i \rho_i^h V_iV_i^*`$ compressed to its orthogonal complement. Denote the enlarged space by $`E_h`$. Define $`c_0=0`$ and $`c_h=c_{h-1}+\tau-(h+2)p-\epsilon`$. We claim, for every retained index,

```math
         \rho_i^h\,\mathrm{dist}(V_i,E_h)^2
                       \lesssim x^{-hz-c_h}.
```

The case $`h=0`$ is immediate. The trace before adding the new directions is at most $`\mu x^{-(h-1)z-c_{h-1}+o(1)}`$ by induction. On the remaining directions the norm is at most this bound divided by $`x^f`$. Contract the representation from Lemma 3.1 in all $`h`$ copies of $`y_i`$ against $`e`$, and project to $`E_h^\perp`$. The squared norm is bounded by a constant times that operator norm times $`x^{(h+1)p-\tau+o(1)}`$, plus $`O(x^{-100})`$. The power of the first term is $`F-z-(h-1)z-c_{h-1}-f+(h+1)p-\tau=-hz-c_h`$. Since $`h\le3,\ z\le4`$ and $`\tau\lt 1`$, one has $`hz+c_h\le h(z+\tau)\lt 15`$. The squared error is therefore $`o(x^{-hz-c_h})`$.

On the chosen dyadic class divide by $`\rho_i^k`$. If $`\Delta=k\tau-k(k+5)p/2-v\gt 0`$, choose $`\epsilon\lt \Delta/(2k)`$ in the construction. All squared distances are then $`\lesssim x^{-v-\Delta/2}`$. Use separation with $`\eta=\Delta/2`$. The dimension of $`E_k`$ is $`\lesssim x^f`$. This contradicts separation.

## 4. Mixed ranks and the original rows

For this section assume $`1\le l\lt 5`$, $`\tau\ge t=t_l\gt 2p`$, and order-zero mixed data. Use the retained indices from Lemma 3.1. An angular window $`W(Y,g)`$ can be read in terms of exponents. If a row contains $`x^{F+o(1)}`$ entries $`a_i=x^{-z+o(1)}`$ with $`z\lt Y`$, then $`F-z\le B-g`$. Conversely, testing this implication along every subsequence implies the window bound. Indeed a fixed-power failure at $`Z\lt Y`$ gives a violating dyadic class by passing to a subsequence, with $`z\le Z`$. This argument allows the centre to change with $`x`$.

**Lemma 4.1 (transfer of one window).** Suppose $`0\lt Y\le1`$, $`W(Y,g)`$ holds, and set

```math
 M=t-2p-v,\qquad L'=p+v,\qquad g'=g+M,\qquad
 Y'=\min\{Y-L',\sigma+g'\}.
```

If $`M\gt 0,\ Y'\gt 0,\ B-g'\ge p`$, then $`W(Y',g')`$ holds on the same indices.

**Proof.** Take a row centred at $`e=u_h`$ and an angular class $`F,z`$ with $`z\lt Y'`$. For $`F\le p`$ the assertion follows from $`B-g'\ge p`$. Otherwise first pass to a subsequence fixing the limiting exponents $`F,z,p,v`$. As $`z\lt Y-L'`$, we can now fix $`z+p+v\lt Z\lt Y`$. Take $`f\lt \min(F,1)-p`$ positive and close to the upper endpoint. Let $`P`$ remove the leading $`\lceil x^f\rceil`$ directions of
$`\sum_{a_j\ge x^{-Z}}a_j V_jV_j^*`$. Split the sum into the two sides of this threshold. For a positive semidefinite operator $`H`$ with decreasing eigenvalues, $`(m+1)\lambda_{m+1}(H)\le\mathrm{tr}\,H`$, padding by zeros. Apply this with $`m=\lceil x^f\rceil`$ on the first side and the covariance bound on the second to get

```math
                \Big\|\sum_j a_j PV_jV_j^*P\Big\|
                \lesssim x^{B-g-f}+x^{\tau-Z}.
```

Contract the representation of $`y_i`$ against $`e`$ in the old factor. Apply $`P`$ and divide by the target inner product. On the selected class the result is

```math
         \|PV_i\|^2\lesssim x^{z+p-\tau+B-g-f}
                            +x^{z+p-Z}+x^{z-100}.
```

If $`\min(F,1)-z\gt B-g'`$, the first exponent is strictly below $`-v`$ for $`f`$ close enough to its upper endpoint, using $`\tau\ge t`$. The other two are already strictly below $`-v`$. The choices give three fixed positive gaps below $`-v`$. Applying separation with half the smallest gap yields a contradiction. We have thus shown $`\min(F,1)-z\le B-g'`$.

For $`F\ge1`$ this forces $`z\ge1-B+g'=\sigma+g'`$, which is excluded by $`z\lt Y'`$. Hence $`F-z\le B-g'`$, as required. The spectral subspace can depend on the centre. The set of sources does not.

**Lemma 4.2 (energy on a fixed square subspace).** Let $`W(Y_i,g_i)`$ hold for $`0\le i\le k`$, with $`Y_0\gt Y_1\gt \cdots\gt Y_k\gt 0`$. Suppose $`\|\sum_i u_i u_i^*\|\lesssim x^{B+p}`$. For any subspace $`Q`$ of the square space with $`\dim Q\lesssim x`$,

```math
 \frac1N\sum_h\|\Pi_Q c_h\|^2
 \lesssim x^{-g_k}+\sum_{i=1}^k x^{-(Y_i+g_{i-1})/2}
                        +x^{-(Y_0-p)/2}.
```


**Proof.** With $`G=(|\langle u_h,u_j\rangle|^2)_{hj}`$, the matrix of square columns has polar decomposition $`W G^{1/2}`$. Thus the left numerator is $`\mathrm{tr}(KG)`$ where $`K=W^*\Pi_Q W`$ satisfies $`0\preceq K\preceq I`$, $`\mathrm{tr}\,K\lesssim x`$, and $`\|K\|_F\lesssim x^{1/2}`$.

Lower each threshold by the same sufficiently small fixed amount. The part at or above the innermost angular cutoff has operator norm at most $`x^{B-g_k+o(1)}`$, by symmetry and the maximum row sum. In the band between successive thresholds $`i-1,i`$, the squared Frobenius norm is at most $`Nx^{B-g_{i-1}-Y_i+o(1)}`$, with the lowered value of $`Y_i`$. This uses the largest entry times the sum of entries. The remaining part has squared Frobenius norm at most $`Nx^{B+p-Y_0+o(1)}`$ by the covariance bound. For the inner part $`G_{\rm in}`$, diagonalize the positive matrix $`K`$. For every other part $`G_*`$, use the Frobenius inner product. Thus

```math
 \begin{aligned}
 |\mathrm{tr}(KG_{\rm in})|&\le \|K\|_{\rm nuc}\|G_{\rm in}\|
                    =(\mathrm{tr}\,K)\|G_{\rm in}\|,\\
 |\mathrm{tr}(KG_*)|&\le\|K\|_F\|G_*\|_F .
 \end{aligned}
```

Neither truncation of $`G`$ has to be positive semidefinite. Divide by $`N`$. Since $`A=B+1`$, the displayed exponents follow on letting the fixed loss tend to zero.

### 4.1. The stopping rule

Define

```math
          D=2w-(2l-1)b,\qquad u=D-v,\qquad
          \delta=D-t+2p.
```

In a surviving class Section 5 will force $`u\ge U`$. Then $`M=u-\delta`$ and $`L'=p+D-u`$. From $`W(Y,g)`$ put

```math
       g_i=g+iM,\qquad
       Y_i=\min\{Y-iL',\ \sigma+g+M-(i-1)L'\}\quad(i\ge1).
```

For $`M\gt 0`$ these are the successive transfers of Lemma 4.1 as long as the hypotheses hold. Indeed the first cap is the smallest of the transported caps.

Suppose for some integer $`n\ge1`$

```math
 \begin{aligned}
 M&\gt 0,&g_n&\gt u,& B-g_n&\ge p,\\
 Y&\gt p+2u,&Y_i+g_{i-1}&\gt 2u &&(1\le i\le n).
 \end{aligned}
```

Stop at the first $`k`$ with $`g_k\gt u`$, possibly zero. In case $`k=0`$ the middle sum in Lemma 4.2 is empty and only $`g\gt u,\ Y\gt p+2u`$ are needed. At each transfer actually used, $`g_{i-1}\le u`$, so $`Y_i\gt u\ge0`$. Since $`p+v\gt 0`$ on the mixed rows, the thresholds strictly decrease. Lemma 4.2 gives on the retained set, for some fixed $`\eta\gt 0`$,

```math
                 \sum_h\|\Pi_Q c_h\|^2\lesssim N x^{-u-\eta}.
```

The estimate applies simultaneously to the three original pair spaces. The next step explains why this is incompatible with the observed lengths.

## 5. Return to the projected lengths

The following estimate uses the original pair spaces and the original projections. In particular we must be able to apply the last cross estimate of Input P to vectors chosen after a restriction of the indices.

**Lemma 5.1 (length estimate).** Work on any retained subset of size $`x^{A+o(1)}`$ at a level $`l\ge1`$. Suppose Input P holds and the three sums of square projections on this subset are $`\lesssim N x^{-E_*}`$ for some fixed $`E_*\gt 0`$, with $`N`$ now the subset size. Then

```math
             2w-v\ \ge\ E_*+(2l-1)\beta .
```


**Proof.** The lengths are nonincreasing in the level and bounded below by $`x^{-w-o(1)}`$. Use simultaneous dyadic classes for all the lengths and keep a class of size $`x^{A+o(1)}`$. This costs at most a power of the logarithm. After taking a subsequence, write $`\lambda_{ki}^2=x^{-a_k+o(1)}`$ uniformly, with $`a_0=0`$, $`a_l=2w-v`$. Use $`N`$ for this last class size. The total energy estimates persist with the allowed loss. Put $`f_{0i}=c_i`$.

At step $`k`$, let $`C=C_{k-1}`$ and form the matrix $`X`$ with columns $`f_{k-1,i}\otimes u_i`$. Let $`D`$ denote the sum map from the direct sum of the three pair domains at the first step, and of just the two domains $`13,23`$ at later steps. Define $`F=(C\otimes I)D`$. Each column of $`X`$ is within $`x^{-39}`$ of

```math
                  (C\otimes I)L+\mathrm{im}\, F .
```

Indeed apply $`C\otimes I`$ to the cubic approximation and divide by the previous length. For $`k\gt 1`$ this projection already annihilates the omitted pair. In the notation $`E_1=E_*`$, $`E_k=\beta`$ for $`k\gt 1`$, the two energy estimates give

```math
                        \|F^*X\|_F^2\lesssim N x^{-E_k}.
```


We first bound the number of small positive singular values of $`F`$. Put $`J=j`$ if $`k=1`$ and $`J=\max(j,H_{k-1}+p)`$ otherwise. The diagonal blocks of $`D^*D`$ are identities. Thus $`D^*D-I`$ has only off-diagonal blocks. Their number is at most six, independently of $`\dim E`$. For two different pairs the squared Frobenius norm of their overlap is the trace of the product of their pair projectors extended to three slots. Taking the two unshared traces gives the trace of a product on the common slot. For instance, for pairs $`12,13`$ this is

```math
        \mathrm{tr}\big((\mathrm{tr}_2\Pi_{Q_{12}})
                        (\mathrm{tr}_3\Pi_{Q_{13}})\big)
                        \lesssim x^{1+p}.
```

One factor has trace $`\lesssim x`$ and the other has norm $`\lesssim x^p`$. At later steps

```math
       \mathrm{tr}\big(D^*((I-C)\otimes I)D\big)
                         \lesssim x^{H_{k-1}+p},
```

by tracing slot three of each surviving pair against $`I-C`$ on the first two slots. Write $`H=D^*((I-C)\otimes I)D`$. Since $`D`$ is the sum map for at most three isometries, Cauchy–Schwarz gives $`\|D\|^2\le3`$. Thus $`0\preceq H\preceq D^*D`$ and $`\|H\|_F^2\le3\,\mathrm{tr}\,H`$. Now $`F^*F-I=(D^*D-I)-H`$, with $`H=0`$ at the first step. Since $`1+p\le j`$, these estimates give $`\|F^*F-I\|_F^2\lesssim x^J`$.

Let $`P_+`$ be the spectral projector of $`FF^*`$ for eigenvalues at least $`1/2`$. The eigenspaces with eigenvalues in $`(0,1/2)`$ have total dimension $`\lesssim x^J`$, since every corresponding eigenvalue of $`F^*F`$ contributes at least $`1/4`$ to the preceding squared norm. Write $`P_+X=FY`$ by the inverse on the large singular directions. A singular value $`s`$ there satisfies $`1/s\le2s`$, so $`\|Y\|_F^2\le4\|F^*X\|_F^2`$. The remaining part of $`X`$ is within $`x^{-39}`$ per column of a space of dimension $`\lesssim x^J`$, namely the small positive eigenspaces plus $`(I-P_+)(C\otimes I)L`$. This argument does not require a bound on the coefficients in the original cubic approximation.

Apply $`C_k\otimes I`$ and multiply column $`i`$ by $`\lambda_{k-1,i}/\lambda_{ki}`$. The resulting unit columns $`f_{ki}\otimes u_i`$ form a matrix $`X'`$ with

```math
 X'=L'+(C_k\otimes I)D Y'+E',\qquad
 \begin{aligned}
 \mathrm{rank}\, L'&\lesssim x^J,\\
 \|Y'\|_F^2&\lesssim N x^{a_k-a_{k-1}-E_k},\\
 \|E'\|_F&\le \sqrt{N}x^{-37}.
 \end{aligned}
```

Let $`R`$ project onto the row space of $`L'`$. Since $`u_i u_i^*\preceq I`$, the normalized covariance in Input P gives

```math
 \|X'R\|_F^2\le\mathrm{rank}(R)\|X'X'^*\|
       \lesssim x^{J+A-H_k+\theta}=o(N).
```

Here $`H_k-J\ge2\theta`$. Take the Frobenius inner product with $`X'(I-R)`$. The rows split orthogonally into the ranges of $`R`$ and $`I-R`$. As $`\|X'\|_F^2=N`$, this gives

```math
 \langle X',X'(I-R)\rangle_F=N-\|X'R\|_F^2=N-o(N),\qquad
 \langle L',X'(I-R)\rangle_F=0.
```

As $`(C_k\otimes I)X'=X'`$, the $`12`$ component vanishes by $`C_k Q_{12}=0`$. Apply Input P with $`f_i=f_{ki}`$ before multiplying on the right. By contraction in Frobenius norm,

```math
 \sum_{ab\in\{13,23\}}\|D_{ab}^*X'(I-R)\|_F^2
 \le\sum_{ab\in\{13,23\}}\|D_{ab}^*X'\|_F^2\lesssim N x^{-\beta}.
```

The columns after right multiplication need no product structure. It follows that

```math
 N-o(N)\le N x^{(a_k-a_{k-1}-E_k-\beta)/2+o(1)}+o(N).
```

Hence $`a_k-a_{k-1}\ge E_k+\beta`$. Summing proves the lemma.

Taking $`E_*=U`$ gives $`u\ge U+(2l-1)(\beta-b)\gt U`$. In a mixed test, $`p`$ and $`v`$ are limiting exponents fixed on this subsequence. Hence $`u=D-v`$ is fixed as well. The strict gaps in Section 4 give some fixed $`\eta\gt 0`$, so we can repeat the lemma with $`E_*=u+\eta/2`$. This would give $`u\ge u+\eta/2+(2l-1)(\beta-b)`$, a contradiction. This second application uses the old projections unchanged.

## 6. Exact profile tests and the conditional theorem

### 6.1. The certificate

There are three outer rows. In the following array the two values under $`b`$ are interpolated linearly from left to right. The last column gives the tests at levels one through five.

```math
 \begin{array}{c|c|c|c|c|c}
 \mathrm{row}&p&U&b&k_0&\mathrm{tests}\\ \hline
 1 &[0,.027]&.036&.064,\ .027&2&1,1,1,1,0\\
 2 &[.027,.034]&.033&.052,\ .0255&2&1,1,1,1,0\\
 3 &[.078,6/65]&.0427&.0139,\ .0139&1&1,0,0,0,0
 \end{array}
```

These are sufficient budgets for this formulation. In particular the order-one assumption on the first two rows is explicit. The last entry is the terminal test $`U+9b\gt 2w`$ in every row.

Rows 4 through 48 subdivide $`[.034,.078]`$ and use $`k_0=2`$. The file [`profiles.json`](profiles.json) is part of the statement. Divide the fields left, right and offset by $`10^7`$, and the fields U and step by $`10^8`$ to get the endpoints, offset, $`U`$ and constant $`b`$. The five tests are integers or records $`(\mathrm{M},c,n,y,h)`$ with cut flag $`c`$, maximum transfer count $`n`$, and $`Y=y/10^8,\ g=h/10^8`$. All decimal constants in the certificate are exact.

On row 3 use $`Q_0=.52`$. For positive offset $`o`$ use $`Q_0=7p/2+o`$. The entire row must be contained in the stated support for its offset. In the overlap use the offset printed in the row.

```math
 \begin{array}{c|ccccc}
 \mathrm{support}&[.044,.051]&[.051,.056]&[.054,.056]&[.056,.064]&[.064,.071]\\
 o&.0800&.0785&.0778&.0790&.0800
 \end{array}
```

These five triples are included in the main checker. No supplementary descent file is needed for the test. In the remaining rows use

```math
            Q_0=4p+\frac{2(1+p)}{15+8(1-s_0)^2}+10^{-6}.
```

Here $`s_0=.09`$ up to $`.044`$, then $`.15`$ on $`[.071,.0765]`$ and $`.16`$ on $`[.0765,.078]`$, with the choice determined by the full row. The change to $`.16`$ ensures $`s_0(1-Q_0-p)\gt p`$ at the right edge. Only $`Q_0\lt B`$ is needed below.

### 6.2. Elimination of every level

**Proposition 6.1 (exclusion of the arrays).** Fix $`p`$ in the stated interval, one complete row containing it, $`N=x^{A+o(1)}`$ and $`0\le d\le A`$. For the corresponding levels of Section 2 the applicable conditions Z, P, M and W are incompatible. This conclusion needs no lattice, prime labels or density assumption.

**Proof.** Input Z and $`Q_0\lt B`$ exclude $`d\le1`$. For $`l=0`$, Lemma 3.2 contradicts $`v=2w`$ by the tests

```math
    t_0\gt 2p,\qquad k_0t_0-k_0(k_0+5)p/2\gt 2w .
```

For $`l=5`$, Lemma 5.1 rules out the class because $`U+9b\gt 2w`$. More generally, the test zero just checks $`U\gt D`$. A positive integer test $`k`$ checks

```math
              t\gt 2p,\qquad U-D+kt-k(k+5)p/2\gt 0 .
```

This contradicts $`u\gt U`$ by Lemma 3.2.

For a mixed test set $`R=D`$ if uncut and $`R=D-t+3p`$ if cut. In the cut case apply Lemma 3.2 with $`k=1`$. Thus a survivor must have $`U\le u\le R`$. The following strict inequalities suffice, even if this interval is empty:

```math
 \begin{aligned}
 t-2p&\gt 0,& U-\delta&\gt 0,& g+(n-1)U-n\delta&\gt 0,\\
 B-g-n(R-\delta)-p&\gt 0,&Y-p-2R&\gt 0 .
 \end{aligned}
```

For $`1\le i\le n`$, require both quantities below to be positive at $`u=R`$ for $`i=1`$ and at $`u=U`$ for $`i\ge2`$:

```math
 \begin{aligned}
 &Y-i(p+D)+g-(i-1)\delta+(2i-3)u,\\
 &\sigma+2g-(i-1)(p+D)-i\delta+(2i-3)u .
 \end{aligned}
```

Indeed these are the two expressions for $`Y_i+g_{i-1}-2u`$ before taking their minimum. Their common slope is $`2i-3`$. The remaining tests use the least gain, the least final excess, the greatest final gain and the largest cost in the far band. They imply the stopping rule of Section 4. Lemma 5.1 now excludes the class.

All tests just listed are affine in $`p`$ on each closed row after the indicated substitutions. Checking both endpoints proves them throughout, including at the junctions. The supplied [`verify.py`](verify.py) performs the comparisons with rational numbers. Among 225 entries on the middle rows, the counts for tests $`0,1,2,3,\mathrm M`$ are $`102,19,24,28,52`$, respectively. Four mixed tests use a cut, at row and level $`(16,3),(34,1),(35,1),(42,1)`$. There are 46 two-transfer tests and six three-transfer tests. The smallest middle test margin is $`228717/1300000000`$ at row 40, level 1, $`p=.069`$. This minimum concerns the level tests, excluding the preliminary checks on the profiles.

For example, take row 27, level 3, at $`p=.057`$. The data are

```math
 U=.02602219,\quad b=.01854019,\quad Y=.28100001,\quad g=.005215.
```

There is no cut. At $`u=U`$ the excesses $`g_2-u`$ and $`g_3-u`$ are respectively

```math
             -6571263/1300000000,\qquad 3667779/1300000000.
```

The two excesses are increasing in $`u`$, with slopes one and two. Thus the lower endpoint of the enlarged test interval needs the third transfer for this stopping comparison. A larger $`u`$ can allow an earlier stop. The angular thresholds are checked separately. The latter fraction is the least margin among the mixed tests. This completes the finite check.

### 6.3. From avoidance to approximation

**Proof of Theorem 1.1.** If the ratios of avoiding mass to $`x^A`$ were unbounded as $`x`$ tends to infinity, Input R would produce a subsequence contradicting Proposition 6.1. Thus for all sufficiently large $`x`$ the mass of every avoiding list is at most $`C_0x^A`$ for some $`C_0\gt 0`$. Set $`x=(K/(2C_0))^{1/A}`$. For sufficiently large $`K`$, a mass greater than $`K`$ forces a subsum in the required interval. For bounded $`K\gt 1`$, take an entry one if available. Otherwise each reciprocal is at most $`1/2`$, and the first prefix reaching $`1/2`$ has sum in $`[1/2,1]`$. Decrease $`c\gt 0`$ so that $`cK^{1/A}\lt \log 2`$ throughout that bounded range. The strict lower endpoint and the included upper endpoint follow.

## 7. What the arithmetic must still supply

One proposed route to the hypotheses begins with a reduction of avoiding lists to primes, estimates for the discarded light terms, covering and inverse arguments, and a selection of dense families of square columns. The result here needs a construction at the limiting value of $`A`$. A loss of an unspecified fixed power, or a mass estimate with an unbounded factor at that endpoint, is insufficient. Neither the range for $`p`$ nor the density and weak stability properties needed in such a construction are derived here.

The same prime is important in a proposed source of Input M. If $`\Gamma`$ is a lattice, $`D_2`$ a subgroup, and $`Y_i\in D_2+q_i\Gamma`$, then

```math
  Y_i\otimes Z_i\ \in\
   D_2\otimes\mathbb Z z+q_i(\Gamma\otimes\Lambda).
```

This follows by expanding both congruences. It is only a congruence. A bound for real rank still needs height estimates, control of the relevant quotients and a comparison using the sizes of the primes. Common linear maps followed by scalar normalizations preserve upper bounds on rank. Index-dependent changes of the maps need separate justification. If a short column is built from a square and the old column has degree one, the mixed ranks used here involve degrees $`3`$ and $`2+3h`$, up to $`11`$. The higher ranks are requested only for the indicated prefixes.

For example, for $`d\gt H_l`$ a kernel of dimension $`\lesssim x^{H_l}`$ can contain only $`o(N)`$ of the prepared square columns, by the density inequality. If a compression and a quotient give surviving integral vectors of lengths between $`1`$ and $`x^{w+o(1)}(\lambda_{li}+x^{-30})`$, the lower bound $`\lambda_{li}\ge x^{-w-o(1)}`$ follows. Proving these estimates for a common map, preserving the original pair estimates, and proving separation for the new short vectors are substantive requirements. At $`w=0`$ one needs $`v=0`$ in the limiting formulation.

Finally, the five schedules in [`descent.json`](descent.json) are supplementary scalar checks for the proposed small-rank estimates. They do not imply Input Z. Likewise the budgets in the profiles specify the required initial windows, cross estimates and projections. Their simultaneous arithmetic realization remains open in this paper. The linear algebra in Sections 3–5 and the finite incompatibility test in Section 6 concern arrays obeying the displayed bounds. They do not construct them from reciprocal lists. The question with exponent one remains open under this analysis.

## Contributions and review

ZougeKanade initiated and directed this project. Zouge Mathematics is the project name. AI agents in OpenAI Codex developed the arguments, selected the profiles, implemented the checks and drafted this paper. The work builds on the prime reduction and projection programme in Parts IV and VI [3,4]. We thank How-Tze for the public arguments on deletion, reconstruction and contraction [5,6]. The combination of a short square column with its original degree-one column and the scalar schedules arose in parallel work within the project. We make no claim of priority. Human peer review and formal verification remain outstanding.

DeepSeek V4.1 Flash 1214, accessed via OpenCode Go, read an earlier anonymous draft in two stages in one session. We revised the quantifiers, proof details and certificate after that reading. The model did not review the revised version or verify the upstream arithmetic.

## References

1. T. F. Bloom (ed.), [Erdős Problem 312](https://www.erdosproblems.com/312).
2. S. Korsky, [Approximating 1 by sums of unit fractions, arXiv 2607.04157v2](https://arxiv.org/abs/2607.04157v2).
3. ZougeKanade, [A power improvement for reciprocal subsums approaching one from below, Part IV, v1.2.2](https://github.com/ZougeKanade/math/blob/v1.2.2/preprints/001-reciprocal-subsums/companions/Part-IV/Manuscript.md).
4. ZougeKanade, [Local rank growth and reciprocal subsums near one, Part VI, v1.2.4](https://github.com/ZougeKanade/math/blob/v1.2.4/preprints/001-reciprocal-subsums/companions/Part-VI/Manuscript.md).
5. How-Tze, [Temporary deletions and varying widths, discussion 10217, comment 20362391](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217#discussioncomment-20362391).
6. How-Tze, [Local reconstruction and contractions, discussion 10217, comment 20363018](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10217#discussioncomment-20363018).
7. Google DeepMind, [Formal Conjectures, Erdős Problem 312, statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/312.lean).
