[Zouge Mathematics 004](../README.md) · [← Section 3](03-normal.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md) · [Section 5 →](05-period.md)

<a name="sec-fibres"></a>

# 4. Interpolation on complete fibres of a curve

Instead of prescribing independent jets in the ambient projective
space, prescribe a small space of functions on each entire fibre of
a map to the line. For instance, one may require a value to be constant
on each fibre. Such spaces occur in constructions of locally
recoverable codes [[3](07-gaps.md#ref-btv)]. We ask how many of the allowed data
can be realized as we increase the permitted pole order at one point.

### 4.1. A formula independent of the finite fibres

Let $`C`$ be a smooth projective geometrically integral curve of
genus $`g`$ over a field $`K`$, with $`P\in C(K)`$. Take a function
$`y\in K(C)`$ whose polar divisor is

```math
(y)_\infty=WP+D,\qquad W\ge1,\qquad
 P\notin\mathrm{supp}\,D,\qquad b=\deg D\ge1 .
```

Write $`d=W+b`$. For a divisor $`G`$ write $`L(G)=H^0(C,\mathcal O(G))`$
and $`\ell(G)=\dim_K L(G)`$. Let $`E`$ be a divisor of degree $`e`$
disjoint from $`P`$ and $`D`$. Fix an integer $`a`$ and an $`r`$-dimensional
space $`0\ne U\subset L(E+aP)`$ satisfying

<a name="fi-gap"></a>

**(4.1)**

```math
e+a\lt d .
```

For a monic $`p(Y)\in K[Y]`$ of degree $`s\ge2`$ put
$`Z=(p(y))_0`$, of degree $`sd`$, with all multiplicities retained.
Set $`\mathcal A=\sum_{j=0}^{s-1}y^j U`$. The labels are the
restrictions to $`Z`$ of the functions
$`F_0=\sum_{j=0}^{s-1}y^j H_j`$, $`H_j\in U`$. All restrictions at
$`Z`$ use the sheaf $`\mathcal O(E)`$, also when $`Z`$ meets $`E`$.
Write

```math
N_p(m)=\dim_K\bigl(\mathcal A|_Z\cap L(E+mP)|_Z\bigr).
```

Here and below the restriction of a space means its image. Each jump
in $`N_p`$ has size one since $`P`$ is rational.

Use $`u=1/y`$ and define spaces at the poles away from $`P`$ by

```math
\begin{aligned}\mathcal J&=H^0(C,\mathcal O(E-D)/\mathcal O(E-sD)),&
 V&=\sum_{j=1}^{s-1}u^j U\pmod{sD}\ \subset\mathcal J,\\
 J_k&=\mathrm{im}\bigl(L(E+kP-D)\to\mathcal J\bigr),&
 \mathcal B&=\mathcal A\cap\bigcup_{m\in\mathbb Z} L(E+mP).\end{aligned}
```

Reduction modulo $`sD`$ uses the full local multiplicity at each
point. No choice of local coordinates is necessary.

<a name="thm-fibres"></a>

**Theorem 4.1. Complete fibres.** The space of labels has dimension $`rs`$. For every integer $`m`$,

<a name="fi-count"></a>

**(4.2)**

```math
N_p(m)=\dim_K(\mathcal B\cap L(E+mP))+\dim_K(V\cap J_{m-sW}).
```

The first term reaches $`rs-\dim_K V`$ by $`m=(s-1)W+a`$.
The second vanishes for $`m\lt sW+b-e`$, and
$`N_p(m)=rs`$ for $`m\ge sd+2g-1-e`$. In particular the jump
positions for fixed $`s`$ are independent of the roots of $`p`$,
their multiplicities and their fields of definition. The map defined
by $`y`$ may be inseparable.

*Proof.* We first check that the label determines all $`H_j`$. Extend scalars
to split $`p`$. If a coefficient polynomial $`\sum_j H_jY^j`$
gives the zero label, evaluation at a root $`t`$ gives a section of
$`L(E+aP)`$ vanishing on the complete divisor $`(y-t)_0`$.
Its degree is insufficient by [(4.1)](#fi-gap), so that section is zero.
Divide the polynomial by $`Y-t`$ in the coefficient space $`U`$.
The resulting function vanishes on the residual divisor, with one
copy of the entire fibre removed. Iterating proves injectivity,
which descends to $`K`$.

For each label take the local class of $`F_0/p(y)`$ in $`\mathcal J`$.
At $`D`$ it is represented by

```math
\frac{\sum_{j=0}^{s-1}u^{s-j}H_j}{u^s p(1/u)} .
```

The denominator has constant term one. Multiplying by its inverse
modulo $`u^s`$ acts on the coefficients of $`u,\ldots,u^{s-1}`$
by an invertible triangular matrix over $`K`$. Thus the image is
$`V`$ even when these local coefficients have relations.
The kernel consists precisely of functions regular at $`D`$, hence
is $`\mathcal B`$.

Any representative of the same label has the form
$`F=F_0-p(y)w`$. At $`Z`$, divisibility in the sheaf
$`\mathcal O(E)`$ ensures $`w`$ is regular as a section of that
sheaf. Away from $`P,D,Z`$ this follows from the same condition
on $`F`$. At $`D`$ the exact requirement is

```math
w\equiv F_0/p(y)\pmod{sD},
```

which in particular forces vanishing at $`D`$. Conversely, these
conditions suffice away from $`P`$. If $`w\ne0`$, let
$`k=-\mathrm{ord}_P\,w`$. Then $`w\in L(E+kP-D)`$ implies
$`e+k-b\ge0`$, so

```math
sW+k\ge sW+b-e\gt (s-1)W+a .
```

The leading term at $`P`$ in $`p(y)w`$ cannot cancel against $`F_0`$.
Below this range only $`F_0`$ itself can work. Once a nonzero
correction is possible, all of $`\mathcal B`$ already fits, and
the remaining labels are exactly the preimage modulo this kernel of
$`V\cap J_{m-sW}`$. This proves [(4.2)](#fi-count). Finally
$`H^1(C,\mathcal O(E+kP-sD))=0`$ when
$`e+k-sb\ge2g-1`$, by duality, so $`J_k=\mathcal J`$ there.

 □

### 4.2. An equality criterion and two-point dimensions

<a name="fi-first"></a>

**Corollary 4.2.** Suppose $`E=0,\ U=K`$. Write $`0,d_1,\ldots,d_{s-1}`$ for the jump
positions in increasing order. Then $`d_1\ge sW+b`$. Equality holds
exactly when $`D\sim bP`$ and, for a function $`B`$ with
$`(B)=D-bP`$, the class of $`A=yB`$ modulo $`(s-1)D`$ lies in
the subalgebra generated by $`B`$ over $`K`$. In that case
$`d_j=sW+jb`$ for every $`1\le j\lt s`$.

*Proof.* The classes $`u^j`$, $`1\le j\lt s`$, are independent by order of
vanishing, so only the constants contribute at low orders. A nonzero
$`J_b`$ requires the degree-zero divisor $`bP-D`$ to be principal.
Then $`J_b`$ is spanned by the class of $`B`$. Its membership in $`V`$
means $`B=\sum_{j=1}^{s-1}c_ju^j\bmod sD`$, with $`c_1\ne0`$.
Dividing by $`u`$ and inverting the truncated change of variable with
nonzero linear term yields the asserted condition on $`A`$. Conversely
if $`A`$ is a polynomial in $`B`$ modulo $`(s-1)D`$, its constant
term is a unit since $`A`$ has order zero along $`D`$. Expand
$`u=B/A`$ and invert in the same way. The powers $`B^j`$,
$`1\le j\lt s`$, now give a triangular basis of $`V`$.
A nonzero linear combination with last index $`j`$ has pole order
$`jb\lt sb`$. Any lift of smaller pole order would give a nonzero
difference vanishing on $`sD`$, impossible by degree. This proves
the whole list.

 □

For $`D=Q`$ a second rational point and $`E=0,\ U=K`$, we get

<a name="fi-two"></a>

**(4.3)**

```math
N_p(sW+k)=\ell(kP)-\ell(kP-sQ)\qquad(k\ge0).
```

Indeed, $`V=\mathcal J`$ and the dimension of $`J_k`$ is
$`\ell(kP-Q)-\ell(kP-sQ)`$. Constants show that
$`\ell(kP-Q)=\ell(kP)-1`$. In the reverse direction, take $`s\gt k`$
in [(4.3)](#fi-two) to read off $`\ell(kP)`$, then recover the
two-point dimensions by subtraction, using the same constant argument
for $`s=1`$. Such a choice of $`y`$ always exists for
$`W\ge\max(1,2g)`$. By Riemann–Roch, lowering either multiplicity
in $`WP+Q`$ gives a proper subspace, and the union of two proper
subspaces cannot fill a vector space. For the divisor theory of
two-point codes see [[7](07-gaps.md#ref-duursmapark)].

On an elliptic curve, put $`\xi=[P-Q]`$ in the degree-zero Picard
group. Substitution into [(4.3)](#fi-two) gives the positive jumps

```math
sW+\begin{cases}
 \{2,\ldots,s\} & s\xi\ne0,\\
 \{2,\ldots,s-1\}\cup\{s+1\} & s\xi=0 .
 \end{cases}
```

For a set $`A`$ we use $`n+A=\{n+a:a\in A\}`$, and an interval
with reversed endpoints is empty. Thus for torsion $`\xi`$ the
excess of the last jump over $`s(W+1)`$ has least eventual period
equal to the order of $`\xi`$. The same degree-zero obstruction that
governs equality in Theorem [3.2](03-normal.md#thm-normal) is visible here in a
different interpolation problem.

For example, embed this elliptic curve by $`H=D_0(P)`$, $`D_0\ge5`$,
over an algebraically closed field. Let $`R_l`$ be the image on
$`Z`$ of degree $`l`$ ambient forms, using the natural trivialization
of $`\mathcal O_C(lD_0P)`$ away from $`P`$.
Proposition [3.3](03-normal.md#nr-lift) at $`t=0`$ gives
$`R_l=L(lD_0P)|_Z`$ for $`l\ge1`$. Thus

```math
\dim_K(R_l\cap\mathcal A|_Z)=N_p(lD_0).
```

This samples the jump count at the multiples of $`D_0`$. Several
jumps may contribute to the same ambient degree.

### 4.3. Computing all degrees on the projective line

Take coprime polynomials $`A,B\in K[X]`$ of degrees $`d\gt b\ge1`$,
with $`A`$ monic. Use $`P=\infty,\ y=A/B,\ W=d-b,\ E=0`$,
$`U=K[X]_{\lt h}`$, $`1\le h\le d`$, and $`a=h-1`$.
Put $`Q=B^s p(A/B)`$, which is monic of degree $`sd`$.
As $`Q\equiv A^s\bmod B`$, the class of $`B`$ is invertible modulo
$`Q`$. Each nonzero label in $`\mathcal A|_Z`$ has a unique polynomial
representative of degree less than $`sd`$ modulo $`Q`$. Their degrees
are precisely the jumps, by polynomial division.
For $`h\le b`$, set

```math
\mathcal V_h=\sum_{i=0}^{s-2}K[X]_{\lt h}\frac{B^i}{A^{i+1}}
             \pmod{B^{s-1}},
```

and let $`\Delta_h`$ be the possible degrees of nonzero representatives
of this space of degree less than $`b(s-1)`$. Then the list is

<a name="fi-pencil"></a>

**(4.4)**

```math
\{0,\ldots,h-1\}\ \cup\ (sW+b+\Delta_h).
```

Indeed, a correction $`w`$ in the proof of Theorem [4.1](#thm-fibres)
must be divisible by $`B`$. Dividing by $`B`$ gives exactly
$`\mathcal V_h`$, and its reduced representatives minimize degree.
The first nonzero coefficient at $`B^i`$ cannot vanish modulo
$`B^{i+1}`$, since $`A`$ is a unit and $`h\le b`$. This accounts for
$`(s-1)h`$ independent columns, leaving precisely $`U`$ at low degrees.

For $`b\le h\le d`$ the list is

```math
[0,h-1]\ \cup\
 \bigcup_{j=1}^{s-1}[jW+b,jW+h-1]\ \cup\ [sW+b,sd-1],
```

with integer intervals. Indeed the first $`b`$ columns at each power
of $`B`$ already span the entire local quotient. For a polynomial
$`F_0`$ with largest index $`j\gt 0`$, multiplication by $`B^j`$
and reduction modulo $`B`$ force $`B\mid H_j`$. Conversely choose
any such $`H_j`$. Working downwards, add a suitable $`H_i`$ to
each intermediate polynomial before the next multiplication by
$`A/B`$, making that polynomial divisible by $`B`$. Each step
prescribes only a residue modulo $`B`$. The highest term cannot
cancel because $`jW+b\gt (j-1)W+h-1`$.

<a name="fi-example"></a>

**Example 4.3.** Take $`A=X^3+1,\ B=X^2,\ h=1,\ s=3`$ over $`\mathbb Q`$.
In the quotient by $`X^4`$ the two columns are $`1-X^3`$ and
$`X^2`$. Thus $`\Delta_1=\{2,3\}`$ and the jumps are $`0,7,8`$.
The same answer holds for $`p(Y)=Y^3`$ and $`p(Y)=Y^3-2`$.
Taking only values at the distinct points of the zero set would
discard the multiplicities in the first example.

---

[← Section 3](03-normal.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md) · [Section 5 →](05-period.md)
