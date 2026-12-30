[Zouge Mathematics 004](../README.md) · [← Section 5](05-period.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md) · [Section 7 →](07-gaps.md)

<a name="sec-channels"></a>

# 6. One left inverse for several incoming maps

Suppose a signal from $`F_i`$ is embedded in $`E_i`$ by $`Y_i`$. A
linear map back to $`F_i`$ must recover this signal exactly. It also acts
on contributions from several other sources. Allowing a separate map
for each contribution would change the answer. For instance, in one
group with $`Y=e_1`$ and incoming columns $`e_1+e_2,e_1-e_2`$, the
minimum sum of squared responses is $`2`$, whereas two separate left
inverses can annihilate their respective columns.

Take a finite set of groups. All spaces are finite-dimensional inner
product spaces over $`\mathbb R`$ or $`\mathbb C`$. Let $`r=\sum_i\dim F_i\gt 0`$.
Each $`Y_i:F_i\to E_i`$ is injective. For each ordered pair $`i,j`$
take finitely many maps $`B_{ija}:F_j\to E_i`$, possibly none. Loops
are allowed. For a tuple of matrices $`X=(X_j)`$ on the $`F_j`$, set

```math
C_i(X)=\sum_{j,a}B_{ija}X_jB_{ija}^*,\qquad
 \Phi_D(X)_i=D_iC_i(X)D_i^*,\qquad D_iY_i=I_{F_i}.
```

Write $`\tau(X)=\sum_i\mathrm{tr}\,X_i`$. The order is the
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

For $`u\gt 0`$, the inequality $`\lambda\lt u`$ holds exactly when there
exist $`H_i\succeq0`$ such that

<a name="ch-dual"></a>

**(6.2)**

```math
uY_j^*H_jY_j-\sum_{i,a} B_{ija}^*H_iB_{ija}\succ0
 \quad\text{for all }j .
```

A strict inequality is vacuous on a zero-dimensional space. If
$`\lambda\gt 0`$, some optimal $`D`$ satisfies, for a fixed constant $`c`$,

```math
\|\Phi_D^k\|\le c(1+k)^{2r-2}\lambda^k \qquad (k\ge0).
```

The exponent $`2r-2`$ is sharp.

The right side of [(6.1)](#ch-opt) is the reciprocal of the weak
Collatz–Wielandt quotient for the ordered pair
$`X\mapsto (Y_iX_iY_i^*)_i,\ X\mapsto(C_i(X))_i`$, with the extended
value convention of [[8](07-gaps.md#ref-friedland)]. The main issue in passing to the
left side is attainment when the limiting quadratic forms are singular.

*Proof.* Denote the maximum on the right by $`\lambda`$. It exists since $`0`$
is feasible, normalized positive tuples form a compact set and
$`\sum_i\mathrm{tr}(Y_iX_iY_i^*)`$ has a positive minimum there.
Any feasible pair satisfies $`\Phi_D(X)\succeq uX`$ for every $`D`$.
Iteration gives the required lower bound.

For $`u\gt \lambda`$, the compact convex set of tuples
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
 =H_i^{1/2}\Pi_{\mathrm{im}(H_i^{1/2}Y_i)}H_i^{1/2}
 \preceq H_i,\qquad
 \Phi_D^*(Z)\preceq u' Z
```

for some $`0\le u'\lt u`$. Here $`\Pi`$ denotes orthogonal projection.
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
$`\sum_i\mathrm{tr}\,H_i=1`$ and take a subsequence as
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

Assume $`\lambda\gt 0`$. Iterating the kernel and quotient construction
gives a common triangular filtration with $`s\le r`$ levels, since
each nonzero quotient removes at least one dimension. Choose adapted
coordinates $`S_i`$ in which the positive forms on the successive
quotients are identities. Write $`\mathcal S(X)_i=S_iX_iS_i^*`$ and
$`\Psi=\mathcal S\Phi_D\mathcal S^{-1}`$. For an edge
$`e=(i,j,a)`$ from $`j`$ to $`i`$, put $`A_e=S_iD_iB_{ija}S_j^{-1}`$
and $`A_e^{qp}=P_{i,q}A_eP_{j,p}`$, using the coordinate projection
$`P_{i,q}`$ onto level $`q`$ in group $`i`$. We have $`A_e^{qp}=0`$
for $`q\gt p`$. For each source $`j`$ and $`q\le p`$,

```math
\sum_{e:\,j\to *}(A_e^{qp})^*A_e^{qp}
 \preceq c_{qp}P_{j,p},\qquad c_{pp}=\lambda,\quad c_{qp}=b\ (q\lt p).
```

The diagonal bound is the adjoint inequality on each successive
quotient, with its own threshold at most $`\lambda`$. Finiteness
gives a common $`b\gt 0`$ for the remaining blocks.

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
[[9](07-gaps.md#ref-hu)]. Choose isomorphisms $`Y_i:F_i\to U_i`$, viewed as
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
$`(1+\lambda)S_i\preceq S`$. On $`L=\mathrm{im}\,S`$, let
$`R_i=S^{-1/2}S_iS^{-1/2}`$. These positive matrices sum to $`I_L`$
and satisfy $`R_i\preceq I_L/(1+\lambda)`$. Therefore
$`(1+\lambda)\mathrm{tr}\,R_i\le\mathrm{rank}\,R_i \le\dim(U_i\cap L)`$. Summing gives
$`(1+\lambda)\dim L\le\sum_i\dim(U_i\cap L)`$.

Conversely fix any left inverses and set $`P_i=Y_iD_i`$.
The map $`\mathcal T(X)=\sum_iP_iXP_i^*`$ factors through the tuple
$`(D_iXD_i^*)_i`$. The composition in reverse order is $`I+\Phi_D`$.
Thus $`\rho(\mathcal T)\le1+\rho(\Phi_D)`$ by equality of nonzero
spectra. For $`a\gt \rho(\mathcal T)`$ the convergent series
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
operator in coordinates [[1](07-gaps.md#ref-shorted)]. By a change of basis put
$`Y=(I,0)^t`$ and write $`C=\left(\begin{smallmatrix} A&B\\B^*&L\end{smallmatrix}\right)`$.
Since $`\ker L\subseteq\ker B`$, elimination gives
$`Q=A-BL^\dagger B^*`$ and $`D=(I,-BL^\dagger)`$, with $`\dagger`$
the Moore–Penrose inverse. In fact $`C-YQY^*\succeq0`$, and
congruence by any left inverse bounds any feasible $`Q`$ from above.
The same elimination gives
$`\mathrm{im}\,S_Y(C)=Y^{-1}(\mathrm{im}\,C)`$.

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

The image formula gives $`K_i^k=\mathrm{im}\,\mathcal G^k(\mathbf I)_i`$.
Every choice produces an image containing this one, since
$`0\preceq A\preceq B`$ implies $`\ker B\subseteq\ker A`$.
The spaces decrease. If they
stabilize at a nonzero tuple, take $`X_i`$ to be the projections onto
the stable $`K_i`$. Then $`C_i(X)`$ has image containing $`Y_i K_i`$,
so $`C_i(X)\succeq uY_iX_iY_i^*`$ for a common $`u\gt 0`$, impossible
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
in $`x`$ for $`y\gt 0`$, so equality at step two forces $`d=1/2`$
followed by $`d=2/11`$. In fact for a fixed choice the first
coordinate after two steps exceeds $`1/11`$ by

```math
2d^2(d-1/2)^2+\frac{11}{18}(d-2/11)^2\gt 0 .
```

Thus no fixed choice attains that two-step norm.
The fixed choice $`d=0`$ does attain the optimal spectral radius $`1/9`$.

---

[← Section 5](05-period.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md) · [Section 7 →](07-gaps.md)
