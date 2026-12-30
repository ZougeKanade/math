[Zouge Mathematics 004](../README.md) · [← Section 2](02-shifts.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md) · [Section 4 →](04-fibres.md)

<a name="sec-normal"></a>

# 3. Ambient interpolation along an elliptic normal curve

Let $`C`$ be a smooth elliptic curve over an algebraically closed field of
arbitrary characteristic.  A complete linear system $`|H|`$ of degree
$`D\geq 5`$ embeds $`C`$ in $`\mathbb P=\mathbb P^{D-1}`$.
We ask for the least degree in which forms on $`\mathbb P`$ realize
arbitrary local data at points of $`C`$, including coefficients in the
normal directions.  The answer uses the two largest multiplicities, the
total multiplicity, and at most one comparison in $`\mathrm{Pic}^0(C)`$.
There is one further obstruction for cubics in $`\mathbb P^4`$.

For general bounds on the regularity of fat points see
[[11](07-gaps.md#ref-NagelTrok)].  A related restriction theorem for thickenings of
elliptic curves with general moduli in characteristic zero appears in
[[2](07-gaps.md#ref-BallicoCossidente), Proposition 4.10].
We give a lifting argument using products of quadrics, then apply it
to finite schemes with prescribed multiplicities along $`C`$.
The criterion concerns surjectivity.  It does not compute the rank in
every degree where surjectivity fails.

### 3.1. Local data and the criterion

Write $`\mathcal I=\mathcal I_{C/\mathbb P}`$ and $`r=D-2`$.
At each of finitely many points $`P\in C`$, fix a nonincreasing list
$`m_{P,1}\geq\cdots\geq m_{P,h_P}\gt 0`$ of integers.  In the completed
ambient local ring take parameters $`z,x_1,\ldots,x_r`$ with
$`\mathcal I_P=(x_1,\ldots,x_r)`$, so $`z`$ restricts to a parameter
on $`C`$.  Put $`a_+=\max(a,0)`$.

<a name="nr-local"></a>

**Definition 3.1.** Put $`e_P(t)=\sum_{j=1}^{h_P}(m_{P,j}-t)_+`$.
The scheme $`Y`$ of normalized successive conditions has completed
ideal at $`P`$ given by

<a name="nr-jets"></a>

**(3.1)**

```math
\sum_{\beta} x^\beta f_\beta(z)\in\mathcal I_{Y,P}
 \quad\Longleftrightarrow\quad
 \mathrm{ord}_z\,f_\beta\geq e_P(|\beta|)\quad\text{for every }\beta .
```

Thus the data prescribe $`f_\beta`$ modulo $`z^{e_P(|\beta|)}`$.
A single entry $`m`$ at $`P`$ gives the ordinary fat point with ideal
$`\mathfrak m_P^m`$.  Several entries at $`P`$ describe successive
centres along the strict transform of $`C`$.  Repeating the same
ordinary jet evaluation would simply duplicate its data.

To see the intrinsic meaning of [(3.1)](#nr-jets), let
$`M_j=\sum_{i=1}^j m_{P,i}`$ and $`M_0=0`$.
After $`j`$ blow-ups the chart following $`C`$ has $`x=z^j u`$.
Removing the factors prescribed at the successive centres requires

```math
\min_\beta\bigl(\mathrm{ord}_z\,f_\beta+j|\beta|\bigr)\geq M_j
 \qquad(1\leq j\leq h_P).
```

The minimum is invariant under adapted changes of parameters.
With $`z`$ of weight one and each $`x_i`$ of weight $`j`$, the new
curve parameter has weight at least one and the new normal parameters
belong to $`(x)`$, hence have weight at least $`j`$.  Applying the
inverse change gives equality.  The maximum of $`M_j-jt`$ over
$`0\leq j\leq h_P`$ is $`e_P(t)`$.

A sequence of positive multiplicities at successive centres that is
not yet nonincreasing can be normalized by replacing adjacent $`a\lt b`$ by
$`\lceil(a+b)/2\rceil,\lfloor(a+b)/2\rfloor`$.
Only the intervening prefix sum changes.  After subtraction of $`jt`$
its new value is the rounded-up average of its neighbours, bounded
by their maximum for integral $`t`$.  This preserves the ideal.
The sum of all prefix sums strictly increases and is bounded, so the
process terminates.  The resulting list is determined by the values
$`e_P(t)-e_P(t+1)=\#\{j:m_{P,j}\gt t\}`$.

List the normalized entries over all points as
$`m_1\geq\cdots\geq m_n`$, writing $`P_i`$ for their supports, with
repetitions.  Set

```math
Z_t=\sum_i(m_i-t)_+P_i,\qquad S_t=\deg Z_t,\qquad S=S_0 .
```

We use additive notation for line bundles and $`\sim`$ for linear
equivalence.  For $`d\geq0`$ write

```math
\mathrm{ev}_d\colon H^0(\mathbb P,\mathcal O_{\mathbb P}(d))
          \longrightarrow H^0(Y,\mathcal O_Y(d)).
```

<a name="thm-normal"></a>

**Theorem 3.2. Full interpolation.** For $`n\geq2`$, the map $`\mathrm{ev}_d`$ is surjective if and only if
all three conditions hold.

1. $`m_1+m_2\leq d+1`$.
2. $`S\leq Dd`$, and if $`S=Dd`$ then $`Z_0\not\sim dH`$.
3. If $`D=5`$ and $`d=3`$, at most six entries equal $`2`$.

In particular, put

```math
d_0=\max\{m_1+m_2-1,\lceil S/D\rceil\}.
```

The least degree is $`d_0`$ if conditions $`2`$ and $`3`$ hold there,
and $`d_0+1`$ otherwise.  For a single entry the least degree is
$`m_1-1`$, and the empty list imposes no conditions.

We record two descriptions of $`Y`$ for a nonempty list.  For $`j\geq1`$ put
$`E_j=\sum_{i:m_i\geq j}P_i`$, viewed as a divisor on $`C`$ and
as a subscheme of $`\mathbb P`$. Each index is counted, so a
point $`P`$ occurs with multiplicity
$`\#\{i:P_i=P,\ m_i\ge j\}`$. Then

<a name="nr-product"></a>

**(3.2)**

```math
\mathcal I_Y=\prod_{j=1}^{m_1}\mathcal I_{E_j/\mathbb P}.
```

Indeed, at $`P`$ the factors are $`(x,z^{c_j})`$, where
$`c_j=\mathrm{mult}_P\,E_j`$ decreases weakly with $`j`$.
For each monomial of normal degree $`t`$, the least attainable exponent
of $`z`$ is $`\sum_{j\gt t}c_j=e_P(t)`$, by using normal factors first
where $`c_j`$ is largest.

Next let $`N=N_{C/\mathbb P}`$, and write $`B(L)=B\otimes\mathcal O_C(L)`$
for a vector bundle $`B`$.  The filtration on $`\mathcal O_Y(d)`$ by
powers of $`\mathcal I`$ has graded pieces

<a name="nr-graded"></a>

**(3.3)**

```math
\frac{\mathcal I^t\mathcal O_Y(d)}{\mathcal I^{t+1}\mathcal O_Y(d)}
 \simeq F_t|_{Z_t},\qquad
 F_t=(\mathrm{Sym}^t\,N^\vee)(dH).
```

In fact, the normal monomials form a local basis of
$`\mathcal I^t/\mathcal I^{t+1}`$, and [(3.1)](#nr-jets) truncates each
coefficient by the same divisor $`Z_t`$.  With
$`R_t=\binom{r+t-1}{t}`$ this gives

```math
\mathrm{length}(Y)=\sum_{t\geq0}R_t S_t
                         =\sum_i\binom{m_i+D-2}{D-1}.
```

The last equality counts ambient monomials of degree less than $`m_i`$
for each entry separately.

### 3.2. Necessary conditions

For distinct $`P_1,P_2`$, the ideal at $`P_j`$ is contained in
$`\mathfrak m_{P_j}^{m_j}`$ for $`j=1,2`$. Restricting to their
secant line therefore gives a quotient of length $`m_1+m_2`$.
If $`P_1=P_2=P`$, use the tangent line at $`P`$. Each $`x_i`$
restricts to order at least two there since its differential annihilates
the tangent direction. Thus every term in
the ideal in [(3.1)](#nr-jets) restricts to order at least

```math
2t+(m_1-t)_++(m_2-t)_+\geq m_1+m_2 .
```

Again the data have a quotient of that length on the line.
Since degree $`d`$ forms on a line have dimension $`d+1`$, this proves
condition $`1`$, hence $`d\geq1`$ when interpolation is possible for
$`n\geq2`$.  The order-zero piece of [(3.3)](#nr-graded)
requires surjectivity from $`H^0(C,dH)`$ onto the data on $`Z_0`$.
Its source has dimension $`Dd`$, and when $`S=Dd`$ the kernel is
nonzero exactly for $`Z_0\sim dH`$.  This proves condition $`2`$.

For the classical cubic exception in characteristic zero see
[[6](07-gaps.md#ref-AH)]. We prove the obstruction directly in arbitrary characteristic.
Consider ordered septuples in $`\mathbb P^4`$ for which every five
points span the space. This is a dense open condition. Indeed, send
the first five points to the coordinate points and scale the coordinates
so the sixth is $`(1:\cdots:1)`$. The seventh can then be any
$`(b_0:\cdots:b_4)`$ with nonzero, pairwise distinct coordinates.
These conditions are open by the minor tests and have solutions over
every algebraically closed field.

Put $`a_i=1/b_i`$. The binary quartics
$`q_i(U,V)=\prod_{j\ne i}(U-a_jV)`$ form a basis by evaluation
at the $`(a_i:1)`$. Their map parametrizes a rational normal quartic
through the first five points, the sixth at $`(1:0)`$ and the seventh
at $`(0:1)`$, since $`q_i(0,1)=(\prod_j a_j)b_i`$.
In standard Veronese coordinates on this quartic the matrix
$`(X_{i+j})_{0\le i,j\le2}`$ has rank one along it.
All cofactors vanish there, so its determinant vanishes to order
at least two. The coefficient of $`X_0X_2X_4`$ is one in every
characteristic.

On the locus of distinct septuples, evaluation of cubics at the
seven double points is a map between vector bundles of rank $`35`$.
For every septuple in the dense open set above we have constructed
a nonzero cubic in the kernel. Hence the closed rank-$`\le34`$
locus contains that dense open set and equals the whole distinct
locus. In particular the bound holds for all seven distinct points
on $`C`$.

For the specialization, let $`E`$ be the sum of the seven tautological
graphs on $`C\times C^7`$.  This is a relative effective divisor,
finite flat of degree seven over $`C^7`$ (adding each graph adds a
line bundle on that graph to the filtration of $`\mathcal O_E`$).
The inclusion of $`E`$ in $`\mathbb P^4\times C^7`$ is a regular
embedding of codimension four, since $`C`$ is smooth and $`E`$
is Cartier in $`C\times C^7`$.  Writing $`\mathcal J`$ for its ideal,
we have $`\mathcal J/\mathcal J^2`$ locally free of rank four on
$`E`$.  The exact sequence

```math
0\longrightarrow\mathcal J/\mathcal J^2
 \longrightarrow\mathcal O/\mathcal J^2
 \longrightarrow\mathcal O_E\longrightarrow0
```

gives a finite flat family of length $`35`$. At a point repeated
$`c`$ times the fibre ideal is $`(x_1,x_2,x_3,z^c)^2`$, the ideal
for $`c`$ successive double entries by [(3.2)](#nr-product).
The cubic evaluation target is therefore a vector bundle of rank
$`35`$ on $`C^7`$. The bound holds on its dense open locus of
distinct points and hence on all of $`C^7`$. Adding entries only
increases the truncation exponents, so the enlarged target maps
onto this one. This proves condition $`3`$.

### 3.3. Lifting normal terms by quadrics

Let $`W=H^0(\mathbb P,\mathcal I(2))`$ and $`G=N^\vee(2H)`$.
Set

```math
\nu=\frac{D^2}{D-2},\qquad \mu=2D-\nu=\frac{D(D-4)}{D-2}.
```

These are the slopes of $`N`$ and $`G`$, respectively, where slope
means degree divided by rank.

<a name="nr-lift"></a>

**Proposition 3.3.** If $`t\geq0`$ and $`d\geq2t+1`$, the normal term map

```math
H^0(\mathbb P,\mathcal I^t(d))\longrightarrow H^0(C,F_t)
```

is surjective already on the span of products of $`t`$ members of
$`W`$ with forms of degree $`d-2t`$.  For every effective divisor
$`Z`$ on $`C`$, put $`\alpha=Dd-\nu t-\deg Z`$.  Restriction
$`H^0(C,F_t)\to H^0(Z,F_t|_Z)`$ is surjective if $`\alpha\gt 0`$
and injective if $`\alpha\lt 0`$.  The dimension of its kernel minus
that of its cokernel is $`R_t\alpha`$.

We first describe the bundles needed to pass from fibrewise generation
to global sections.  For any line bundle $`L`$ of degree at least three
on $`C`$, the maps $`\mathrm{Sym}^q\,H^0(C,L)\to H^0(C,qL)`$
are surjective for $`q\geq1`$.  Indeed $`L`$ separates subschemes of
length two by Riemann–Roch.  In degree three the embedding is a plane
cubic, so quadratic multiplication is an isomorphism by dimension and
the absence of a quadric through the cubic.  For higher degree, induct
using $`L-P`$.  Products then span $`H^0(C,2L-2P)`$, and sections
of $`L`$ of orders zero and one at $`P`$ give products of orders zero
and one to finish the quadratic case.  For $`q\geq3`$, choose two
sections of $`L`$ with no common zero.  Tensoring their evaluation
sequence by $`(q-1)L`$ gives a kernel $`(q-2)L`$ with vanishing
$`H^1`$, which proves the remaining multiplication assertions.

Let $`p_1,p_2`$ be the projections of $`C\times C`$ and $`\Delta`$ the
diagonal.  For $`j=1,2`$ set

```math
K_j=p_{2*}\bigl(p_1^*\mathcal O_C(H)\otimes
                         \mathcal O_{C\times C}(-j\Delta)\bigr).
```

The fibre at $`P`$ is $`H^0(C,H-jP)`$ by base change.  The quotient
of $`H^0(C,H)\otimes\mathcal O_C`$ by $`K_j`$ has a filtration by
the $`j`$ coefficients of the jet, with factors
$`\mathcal O_C(H)\otimes(\Omega_C^1)^{\otimes i}`$, $`0\leq i\lt j`$.
Thus $`K_j`$ has rank $`D-j`$ and degree $`-jD`$.
The Euler sequence identifies $`K_1`$ with
$`\Omega^1_{\mathbb P}(1)|_C`$, and its map to $`\Omega_C^1(H)`$
takes the linear term along $`C`$.  The conormal sequence therefore gives

```math
K_2=N^\vee(H),\qquad G=K_2(H),
```

which verifies the stated slopes.

The first normal terms of quadrics give an exact sequence

<a name="nr-quadrics"></a>

**(3.4)**

```math
0\longrightarrow M\longrightarrow W\otimes\mathcal O_C
                   \longrightarrow G\longrightarrow0.
```

To check surjectivity at $`P=(1:0:\cdots:0)`$, a quadric in $`W`$
already has zero $`X_0^2`$ coefficient.  Its first normal term vanishes
at $`P`$ precisely when all $`X_0X_i`$ coefficients vanish for $`i\gt 0`$,
since its tangent term along $`C`$ is zero.  This works also in
characteristic two.  Hence the fibre kernel is

<a name="nr-relations"></a>

**(3.5)**

```math
\ker\bigl(\mathrm{Sym}^2\,H^0(C,H-P)
                      \longrightarrow H^0(C,2H-2P)\bigr).
```

By quadratic multiplication this has dimension $`(D-1)(D-4)/2`$,
whereas $`\dim W=D(D-3)/2`$.  The difference is $`r`$, proving
[(3.4)](#nr-quadrics), and $`M`$ has slope $`-2D/(D-1)`$.
The multiplication kernels in [(3.5)](#nr-relations) form a subbundle
of $`\mathrm{Sym}^2\,K_1`$ by fibrewise surjectivity.  Inside the
constant bundle of quadrics this subbundle equals $`M`$.

<a name="nr-split"></a>

**Lemma 3.4.** After pullback by multiplication by $`(D-1)(D-2)`$ on $`C`$, each
of $`M`$ and $`G`$ becomes a direct sum of copies of a line bundle.
The line bundles for the two sums may differ.

*Proof.* Choose an origin $`O`$.  Write $`[a]`$ for multiplication by $`a`$
on $`C`$, $`\tau_Q`$ for translation by $`Q`$, and $`\sigma(L)`$
for the point representing $`L-(\deg L)(O)`$ in
$`\mathrm{Pic}^0(C)\simeq C`$.  Thus
$`\sigma(\tau_Q^*L)=\sigma(L)-(\deg L)Q`$.
We use the see-saw principle [[10](07-gaps.md#ref-Mumford)] in the following form.
A line bundle on $`C\times C`$ trivial on every fibre of $`p_2`$
comes from the second factor.  Indeed, its direct image is a line
bundle by cohomology and base change, and the evaluation map from
the pullback is an isomorphism on each fibre.

Put $`a=D-j`$ and $`B_j=H-j(O)`$.  On $`C_x\times C_z`$ the family
defining $`[a]^*K_j`$ has line bundle $`H-j([a]z)`$ on the fibre
over $`z`$.  This is isomorphic to $`\tau_{[j]z}^*B_j`$, since both
have degree $`a`$ and point sum $`\sigma(H)-[aj]z`$.
By see-saw the two families differ by $`p_2^*T_j`$ for some line
bundle $`T_j`$.  Translation in $`x`$ by $`[j]z`$ is an automorphism
over the second factor, so pushing forward yields

```math
[D-j]^*K_j\simeq H^0(C,B_j)\otimes T_j .
```

The isomorphism of families for $`j=1`$ also identifies their squares,
compatibly with multiplication of sections.  Consequently

```math
[D-1]^*M\simeq
 \ker\bigl(\mathrm{Sym}^2\,H^0(C,B_1)\to H^0(C,2B_1)\bigr)
                  \otimes T_1^{\otimes2}.
```

The assertion follows using $`G=K_2(H)`$ and the common multiple.

 □

*Proof of Proposition [3.3](#nr-lift).*

For a bundle which becomes a sum of copies of a line bundle on this
finite cover, negative slope implies $`H^0=0`$.  Indeed a nonzero
section stays nonzero after pullback and the slope is multiplied by
the degree of the cover.  Positive slope implies $`H^1=0`$ by duality
on $`C`$.  This argument works for inseparable maps as well.
The splitting property persists under line twists, tensor products
and symmetric powers.  It also holds for the kernel of
$`G^{\otimes t}\to\mathrm{Sym}^t\,G`$, since after pullback
this is a fixed vector space kernel tensored by a line bundle.

Put $`L=(d-2t)H`$.  Tensor [(3.4)](#nr-quadrics) successively by
$`G^{\otimes i}(L)`$ for $`0\leq i\lt t`$.  Each kernel has slope

```math
-\frac{2D}{D-1}+i\mu+\deg L\gt 0
```

because $`\deg L\geq D`$.  Taking sections therefore gives surjections

```math
W^{\otimes t}\otimes H^0(C,L)
 \longrightarrow H^0(C,G^{\otimes t}(L))
 \longrightarrow H^0(C,F_t).
```

For the second arrow the kernel bundle, when nonzero, has slope
$`t\mu+\deg L\gt 0`$.  This uses the symmetric quotient directly,
without division by $`t!`$.  Lift the sections of $`L`$ to forms by
the multiplication assertion above.  Products map to products in
the graded algebra of $`\mathcal I`$, proving the lifting assertion.

Finally $`F_t=(\mathrm{Sym}^t\,G)(L)`$ has positive slope and
$`F_t(-Z)`$ has slope $`\alpha`$.  The restriction sequence identifies
the kernel and cokernel with $`H^0(C,F_t(-Z))`$ and $`H^1(C,F_t(-Z))`$,
respectively.  The vanishing statements and Riemann–Roch give the
claims.

 □

In particular, for $`u\geq1`$ and $`d\geq2u-1`$, restriction to the
whole thickening defined by $`\mathcal I^u`$ is surjective.  Given a
section there, lift its successive residual terms for
$`t=0,\ldots,u-1`$ by Proposition [3.3](#nr-lift).  Each correction
preserves all lower normal orders.

### 3.4. The zero-slope case and sufficiency

One intermediate restriction can have slope zero even when all
three conditions of Theorem [3.2](#thm-normal) hold.  Its obstruction
is detected by the divisor in condition $`2`$.

<a name="nr-nine"></a>

**Lemma 3.5.** Suppose $`D=6`$, $`d=3`$ and $`Z`$ is an effective divisor of degree
nine on $`C`$.  Then

```math
h^0(C,F_1(-Z))=
 \begin{cases}
  1 & \text{if }2Z\sim3H,\\
  0 & \text{otherwise}.
 \end{cases}
```

*Proof.* Put $`A=2H-Z`$, of degree three.  By $`F_1(-Z)=K_2(A)`$ and the
projection formula the sections in question are those of

```math
\mathcal B=p_1^*\mathcal O_C(H)\otimes p_2^*\mathcal O_C(A)
                   \otimes\mathcal O_{C\times C}(-2\Delta).
```

Consider $`f(x,y)=[2]x+y`$.  On the fibre parametrized by
$`x\mapsto(x,z-[2]x)`$ the line bundle has class

```math
H+[-2]^*\tau_z^*A-2[3]^*(z).
```

Here the pullback of the diagonal is the scheme-theoretic fibre
of $`[3]`$ over $`z`$, with its multiplicities.

Recall that $`[n]^*L`$ has degree $`n^2\deg L`$ and point sum
$`[n]\sigma(L)`$.  For clarity, the identity
$`[n]^*(O)\sim n^2(O)`$ follows by applying see-saw to the sum
of the pullbacks of $`(O)`$ under $`x+y`$ and $`x-y`$.
This sum is equivalent to $`2p_1^*(O)+2p_2^*(O)`$, as seen first
on fibres of $`p_2`$ and then at $`x=O`$.  Pulling back along
$`x\mapsto([n]x,x)`$ gives, for $`L_n=[n]^*\mathcal O_C(O)`$,

```math
L_{n+1}+L_{n-1}\sim 2L_n+2(O).
```

The initial classes are $`L_0\sim0`$ and $`L_1\sim(O)`$.
For $`n\ne0`$, choose $`Q`$ with $`[n]Q=P`$.  Pullback by
$`\tau_{-Q}`$ now gives $`[n]^*(P)\sim n^2(Q)`$.  This proves both
formulas by additivity, including in characteristics two and three.

The restriction of $`\mathcal B`$ to each fibre of $`f`$ thus has
degree $`6+4\cdot3-2\cdot9=0`$, and its point sum is

```math
\sigma(H)-2\bigl(\sigma(A)-3z\bigr)-6z
       =\sigma(2Z-3H).
```

If $`2Z\not\sim3H`$, every fibre has zero section space.
Otherwise all fibre restrictions are trivial.  The change of
coordinates $`(x,y)\mapsto(x,f(x,y))`$ makes $`f`$ a projection,
so see-saw gives a pullback from its base.  Restriction to $`x=O`$
identifies the base line bundle with $`A-2(O)`$, of degree one.
It has exactly one independent section.

 □

*Completion of the proof of Theorem [3.2](#thm-normal).*

Assume $`n\geq2`$ and conditions $`1`$–$`3`$.  Put $`b=m_2`$, so
$`d\geq2b-1`$.  To realize prescribed data, correct the pieces of
[(3.3)](#nr-graded) in order of increasing $`t`$.  For $`0\leq t\lt b`$
Proposition [3.3](#nr-lift) applies, and each correction by a form in
$`\mathcal I^t(d)`$ leaves the preceding pieces unchanged.
At $`t=0`$, condition $`2`$ gives surjectivity by the restriction
sequence on $`C`$ and duality.

For $`1\leq t\lt b`$ put $`\alpha_t=Dd-\nu t-S_t`$, and use the same
formula at $`0`$ and $`b`$.  The function $`S_t`$ is convex in $`t`$
and $`S_b=m_1-b`$.  Hence

<a name="nr-concave"></a>

**(3.6)**

```math
\alpha_t\geq (1-t/b)\alpha_0+(t/b)B,\qquad
 B=Dd-\nu b-(m_1-b),\qquad \alpha_0\geq0.
```

If $`d\geq2b`$, condition $`1`$ yields

```math
B\geq (D-1)(d-2b)+\mu b-1\gt 0,
```

since $`\mu\geq5/3`$.  If $`d=2b-1`$, then $`m_1=b`$ and

```math
B=\mu b-D=\frac{D}{D-2}\bigl((D-4)b-(D-2)\bigr).
```

For $`b=1`$ there are no intermediate orders.  For $`b\geq2`$ the
last expression is positive except for the following cases.

- For $`D=5`$, $`b=3`$, we have $`B=0`$. Both intermediate slopes are nonnegative by [(3.6)](#nr-concave) and are nonintegral since $`\nu=25/3`$.
- For $`D=5`$, $`b=2`$, let $`k`$ count the double entries. Then $`\alpha_1=20/3-k\gt 0`$ by condition $`3`$.
- For $`D=6`$, $`b=2`$, we have $`\alpha_1=9-k`$ with $`k`$ as above.  Since $`S\leq18`$, equality to zero requires exactly nine double entries and no others.  Then $`Z_0=2Z_1\not\sim3H`$. Lemma [3.5](#nr-nine) gives zero kernel, and the cokernel is zero by Proposition [3.3](#nr-lift).

Thus all orders below $`b`$ can be prescribed.

If $`m_1=b`$ this exhausts the target.  Otherwise the residual data
are supported at $`P_1`$, with $`e_{P_1}(t)=(m_1-t)_+`$ for $`t\geq b`$,
even when other entries have this support. In a local trivialization
write $`I=\mathcal I_{C/\mathbb P,P_1}`$ for the stalk of the curve
ideal. By [(3.1)](#nr-jets), coefficients of normal order $`t\ge b`$
are truncated exactly as for an ordinary point of multiplicity $`m_1`$.
Thus $`I^b\cap\mathcal I_{Y,P_1}=I^b\cap\mathfrak m_{P_1}^{m_1}`$.
The residual space is the image of $`I^b`$ modulo
$`\mathfrak m_{P_1}^{m_1}`$.
By [(3.4)](#nr-quadrics) and Nakayama's lemma, quadrics in $`W`$
generate $`I`$.  Write the residual data as a sum of
products of $`b`$ such quadrics with local coefficients.  Only the
coefficients modulo $`\mathfrak m_{P_1}^{m_1-b}`$ matter.  Each is
represented in an affine chart by a polynomial of degree at most
$`m_1-b-1`$, which homogenizes to degree $`d-2b`$ by condition $`1`$.
This gives a final correction vanishing to order at least $`b`$ on
the whole curve.

The first two numerical inequalities force $`d\geq d_0`$.
At $`d_0+1`$ the total inequality is strict, and seven double entries
would already force $`d_0\geq3`$.  Thus one increase always suffices.
For a single entry the affine monomials of degree below $`m_1`$ give
precisely the required local basis, proving the remaining assertion.

 □

<a name="nr-examples"></a>

**Example 3.6.** With $`H=5(O)`$, take seven successive double entries at $`O`$.
Here $`d_0=3`$ and $`S=14\lt 15`$, yet the least degree is four by
condition $`3`$.  Adding one simple entry at the same support gives
$`Z_0=15(O)\sim3H`$.  Both obstructions now occur and the least
degree is still four.

With $`H=6(O)`$, take eight successive double entries at $`O`$ and
a ninth at $`Q`$, allowing $`Q=O`$.  Now $`d_0=3`$, $`S=18`$, and
$`Z_0-3H=2(Q)-2(O)`$.  Cubics suffice precisely when $`[2]Q\ne O`$.
For $`[2]Q=O`$ the least degree is four.

---

[← Section 2](02-shifts.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md) · [Section 4 →](04-fibres.md)
