# Comparable shifts from the ordinary spectral large sieve

[Full PDF](Manuscript.pdf) · [LaTeX source](Manuscript.tex) · [Display equations](displays.tex) · [Paper and supporting files](README.md)

For the application in the [manuscript](Manuscript.md), the positive shift $a$ is comparable to $x$. In this range we give a shorter list of sufficient spectral inputs for the [dispersion argument](MovingShift.md). We use the Kuznetsov formula, its ordinary spectral large sieve, standard Hecke theory and the good-prime bound of Kim–Sarnak. No weighted large sieve over exceptional eigenvalues is needed. In particular this proof gives an alternative to invoking either Theorem 1.8 or Theorem 10.1 of [Lichtman v1](https://arxiv.org/abs/2309.08522v1). It uses his dispersion framework. All deductions in this note are on paper.

There are two reasons for the restriction to comparable shifts. The shift is then already charged its full size in (D1). Also the largest possible argument of the Kuznetsov test function, before subdivision, is bounded below by a constant. The short blocks in which the exceptional transform grows have correspondingly smaller squared coefficient norm.

## Localizing the coefficient estimate

Use (D1) through (D11) and the Poisson completion in the last section of the dispersion appendix, stopping before (D12). We suppose $a\asymp x$ throughout. Put

<p align="center"><img src="equations/086.svg" alt="D_0=x^\delta C/B,\qquad T_0^2=\frac{aD_0Y}{C^2 Z} =x^{2\delta+o(1)}."></p>

Here $xY=x^{\delta+o(1)}CBZ$. The case $`H\lt 1`$ is empty. Otherwise $Z=S^2$ tends to infinity, and $D_0,Y\ll Z$. We keep $D,E$ for the scales of $|m|,y$ after completion, so $D\le D_0$ and $E\le Y$ up to fixed factors.

On every such $y$ block we have

<p align="center"><img src="equations/087.svg" alt="\sum_{z,\,y\sim E}|b_{y,z}|^2\ll x^{o(1)} EHS . \tag{C1}"></p>

Indeed in (D11) take $v=1$ and retain the restriction $|fk|\sim E$. Each positive product has at most $x^{o(1)}$ signed factorizations, and for each $k\ne0$ the collision count is at most $HS x^{o(1)}$. This saves a factor $E/Y$ compared with using the full norm at every scale. Recall also that $(z,a)=1$ on this support.

## Standard spectral inputs and a coefficient estimate

We use the Kuznetsov formula and the ordinary spectral large sieves of [Deshouillers and Iwaniec](https://doi.org/10.1007/BF01390728). To fix signs and normalization, take $q_0=1,\ \kappa=0$ in [Drappeau, Lemma 4.5](https://arxiv.org/pdf/1504.05549v4#page=12) and [Proposition 4.7](https://arxiv.org/pdf/1504.05549v4#page=13). At level $z$ and trivial character, take the cusps $\infty,0$ with scaling matrices the identity and

<p align="center"><img src="equations/088.svg" alt="w_z=\begin{pmatrix}0&amp;-1/\sqrt z\\ \sqrt z&amp;0\end{pmatrix}."></p>

Both cusps have large sieve parameter $1/z$. At zero this follows also by isometry under the Fricke involution. The cusps are inequivalent since $`z\gt 1`$.

Write $\rho_j(n)=\sqrt{|n|}\rho^{\rm Dr}_j(n)$ at either cusp, with the coefficient on the right as in Drappeau. The positive measures $d\omega(j)$ in the three quadratic forms (4.23)–(4.25) have weights $\Gamma(k)$ for holomorphic forms, $1/\cosh(\pi t_j)$ for Maass forms and $dt/(4\pi\cosh(\pi t))$ for each Eisenstein series. Fixed overall constants do not affect any estimate. Use the sesquilinear pairing at indices $m,\pm ay$ in (4.13)–(4.19). The minus sign uses the $K$-Bessel transform and has no holomorphic contribution. For sequences $u$ on a dyadic scale $L\ge1/2$ of polynomial size the input is

<p align="center"><img src="equations/089.svg" alt="\int_{|j|\le K}\Big|\sum_{n\sim L}u_n\rho_j(n)\Big|^2d\omega(j) \ll_\eta x^\eta (K^2+L/z)\|u\|_2^2,\qquad K\ge1. \tag{C2}"></p>

The parameter in the cutoff is the weight or the absolute spectral parameter as appropriate. A singleton index $1$ can equally be taken at scale $3/4$. A height cutoff of one can be enlarged to two. The Maass sum includes exceptional forms. Any fixed $`\eta\gt 0`$ is allowed. The negative indices needed for the opposite sign have the same bound, by reflection. One may take a parity basis in weight zero.

We specify the Hecke input. Work in orthonormal bases of eigenvectors of the good Hecke operators, fiberwise for the continuous spectrum. In using the trace formula we first separate the two coefficient sums, take absolute values term by term in the spectrum, and apply Cauchy's inequality on each height range. Change basis only in the resulting positive sums of squares, where unitary invariance holds fiberwise. Complex conjugation, when present, may be absorbed by conjugating the corresponding sequence for the norm estimate. For $l$ coprime to the level we use

<p align="center"><img src="equations/090.svg" alt="\lambda_j(l)\rho_j(n)=\sum_{d\mid(l,n)}\rho_j(ln/d^2), \qquad |\lambda_j(l)|\le\tau(l)l^{\vartheta/2},\qquad \vartheta=7/32."></p>

The relation follows by taking the Fourier coefficient of index $n$ of the normalized good Hecke operator. It holds at zero since the Fricke operator commutes with these operators for trivial character. It works on oldspaces as well and requires no division by the first coefficient. For holomorphic forms use Deligne, and for Maass cusp forms use the finite-place Kim–Sarnak bound in the normalization discussed in [Lichtman §9](https://arxiv.org/html/2309.08522v1#S9). For the continuous spectrum the good eigenvalues are divisor sums of unitary factors. For almost every real $t$, the continuous fiber decomposes orthogonally by inducing character pairs. All oldvectors for one pair have the same good Hecke eigenvalues, so orthonormalization within that space preserves them. See [Young, §§4 and 6–8, especially Theorem 8.1 and (8.3)](https://arxiv.org/pdf/1710.03624v2#page=19). The value at $t=0$ is immaterial to this integral. Reflection $w\mapsto-\overline w$ commutes with $w_z$ and with the good operators. It exchanges the signed indices at both cusps in weight zero, so the same coefficient identities and norm estimates apply at negative indices.

It follows for $u$ on $E\ll z$ that

<p align="center"><img src="equations/091.svg" alt="\int_{|j|\le K}\Big|\sum_{n\sim E}u_n\rho_j(an)\Big|^2d\omega(j) \ll_\eta x^\eta a^\vartheta K^2\|u\|_2^2. \tag{C3}"></p>

Indeed inversion of the displayed relation gives

<p align="center"><img src="equations/092.svg" alt="\rho_j(an)=\sum_{d\mid(a,n)}\mu(d)\lambda_j(a/d)\rho_j(n/d)."></p>

Expanding the right hand side gives coefficient $\sum_{d\mid e}\mu(d)$ on the term indexed by $e\mid(a,n)$. Apply the triangle inequality in spectral $L^2$, the eigenvalue bound, and (C2) on the sequence $u_{dn'}$ at scale $E/d$. Empty scales are discarded. Each restricted norm is at most $`\|u\|_2`$, and powers of $\tau(a)$ are absorbed by starting with a smaller $\eta$. This proves (C3) uniformly in $z$ on the support of (C1).

## Reduction to a single trace formula at each level

For these scaling matrices the admissible moduli are $\gamma=c\sqrt z$ with $(c,z)=1$. Indeed right multiplication of
$`\left(\begin{smallmatrix}p&q\\zu&c\end{smallmatrix}\right)`$
by $w_z$ gives upper left entry $q\sqrt z$ and lower right entry $-u\sqrt z$. For each $q\bmod c$ coprime to $c$ there is precisely one residue $-u$ with $q(-u)\equiv\bar z\bmod c$. The determinant then determines $p$. Changing the two lifts corresponds to left and right integral translations. Thus the generalized sum equals

<p align="center"><img src="equations/093.svg" alt="S(m,\pm ay\bar z;c)=S(m\bar z,\pm ay;c)."></p>

This also identifies the modulus restriction directly.

Set $T=\sqrt{aDE}/(C\sqrt Z)$. A block after completion has an overall factor $B/C$, coefficients $\alpha_m$ of norm $\ll\sqrt D$ and $b_{y,z}$ as above, and a smooth weight on $c,m$ with all scaled derivatives bounded. For fixed $z$, we can take out another factor $C\sqrt z$ and use the trace formula with weight

<p align="center"><img src="equations/094.svg" alt="\frac{1}{\gamma} f\left(\frac{4\pi\sqrt{may}}{\gamma}\right)."></p>

Here $f$ is supported on a fixed multiple of the scale $T$ with bounded derivatives in scaled coordinates. The two sequences may acquire separate phases of modulus one.

More explicitly, let $u=m/D$, $v=y/E$ and $w=4\pi\sqrt{may}/(\gamma T)$. Then
$c/C=4\pi\sqrt{uvZ/z}/w$.
Absorb $c/C$ in the old smooth weight to compensate for the new factor $1/\gamma$. Substitute for $c/C$, insert fixed smooth cutoffs in $u,v$ equal to one on the blocks, and take the Fourier transform in these two variables only. The result and its first two $w$ derivatives decay faster than any power in the two transform variables, uniformly on a compact subinterval of $`w\gt 0`$. Fourier inversion supplies the separate phases, and an integrable majorant pays for the derivatives. A fixed smooth partition of the $w$ interval fits the support convention in the transform estimates. This explains the reduction with constants uniform even when $T$ is very small.

## Summing the spectra

For a fixed level, Cauchy's inequality, (C2) and (C3) bound the absolute spectral pairings up to height $K\ge1$, before insertion of the transform, by

<p align="center"><img src="equations/095.svg" alt="\ll_\eta x^\eta a^{\vartheta/2}K^2\sqrt D\,\|b_{\cdot,z}\|_2 ."></p>

Here and below the vector is restricted to the $E$ block. We claim that inserting the transforms and summing all heights replaces $K^2$ by

<p align="center"><img src="equations/096.svg" alt="(1+|\log T|)(1+T+T^{-1/2})."></p>

For trivial character the three kernels against $`f(v)\,dv/v`$ are, up to fixed factors or phases of modulus one,

<p align="center"><img src="equations/097.svg" alt="J_{k-1}(v),\qquad \frac{J_{2it}(v)-J_{-2it}(v)}{\sinh(\pi t)},\qquad \cosh(\pi t)K_{2it}(v)."></p>

These are precisely the orders and spectral factors in (8.3)–(8.5) of Lichtman, with the quotient interpreted by continuity at zero. For the real parameters and the holomorphic weights, use the bounds in [Lichtman, Lemma 8.3, (8.12) and (8.14)](https://arxiv.org/html/2309.08522v1#S8). Up to a sufficiently large constant times $1+T$ the transform costs
$O((1+|\log T|)/(1+T))$. On larger dyadic intervals of height $K$ the sum of costs after (C2)–(C3) is bounded by a constant times

<p align="center"><img src="equations/098.svg" alt="\sum_{K\gg1+T} K^2(K^{-5/2}+T K^{-3})\ll 1."></p>

For exceptional parameters use height one in the spectral sieves and Selberg's $3/16$ bound, so the Bessel orders have magnitude at most $1/2$. Uniformly up to parameter zero, the exceptional transforms are
$\ll (1+|\log T|)(1+T^{-1/2})$.
For $T\le1$ this follows from the power series for $J_\nu$ by taking a derivative in the order for the divided difference near zero. The derivative introduces at most one logarithm. For $K_\nu$ use its positive integral representation to dominate by $K_{1/2}$. For $T\ge1$ use the large argument bounds for bounded orders, also for the divided difference by analyticity in the order. This proves the claim for both signs. In these arguments the spectral measure, including the Maass denominator, stays inside (C2) and (C3).

## Returning to the dispersion inequality

The outside factors are $(B/C) C\sqrt z$. Summing in $z$ by Cauchy's inequality and applying (C1) therefore bounds the squared block by

<p align="center"><img src="equations/099.svg" alt="\ll_\eta x^\eta B^2 Z^2 a^\vartheta\, D E H S \left(1+T^2+T^{-1}\right). \tag{C4}"></p>

We have adjusted the arbitrary loss $\eta$ to absorb logarithms and divisor bounds. The expression
$DE(1+T^2+T^{-1})$ is increasing in $DE$. At the largest scales it is
$\ll x^{2\delta+o(1)} D_0Y$.
Since $Y\asymp FHS$ and $B^2 D_0=x^\delta BC$, (C4) is

<p align="center"><img src="equations/100.svg" alt="\ll_\eta x^{\eta+3\delta+o(1)} a^\vartheta BC Z^2(HS)^2 F ."></p>

Take $`\eta\lt \delta`$. After division by $`D_*^2`$, (D1) and the last identity before the end of the first spectral proof in the dispersion appendix bound this by

<p align="center"><img src="equations/101.svg" alt="\ll x^{-15\epsilon+6\delta+o(1)}."></p>

This has room for summing all blocks and gives the required $x^{-6\epsilon}$ saving before squaring. The diagonal has the elementary bound following (D10). For the zero frequency the Ramanujan estimate in the Poisson completion, squared and combined with (D11) at $v=1$, costs

<p align="center"><img src="equations/102.svg" alt="x^{o(1)}B^2YZ(HS)^2 F \ll x^{o(1)}BC Z^2(HS)^2 F,"></p>

since $Y\ll Z$ and $B\le C$ up to a constant. Thus the same division pays for it without either of the stronger spectral estimates in the dispersion appendix. Substitution in (D10) finishes the argument.

Only the shift term of the maximum in the last inequality of (D1) was used here for nonzero frequencies. The power on $a$ comes from Hecke eigenvalues at finite places. The argument concerns the comparable-shift range used for the counting theorem. The wider range of positive shifts retains the separate proof in the dispersion appendix. The trace formula, the ordinary spectral sieves and the automorphic inputs specified above remain external dependencies.

## A sparse-modulus estimate for the initial truncation

There is also a simplification before (D3) for the same shifts. We give explicit uniform bounds since they allow the exceptional modulus step to be read independently. In this section $X$ is an integer upper bound on both $a$ and all products $nm$. Choose $x\le X\asymp x$ in the application. Put

<p align="center"><img src="equations/103.svg" alt="z=\left\lfloor x^{1/(\log\log x)^3}\right\rfloor,\quad Y_0=x^{1/\log\log x},\quad M(\mathcal W)=\sum_{q\in\mathcal W}\frac{\tau(q)^4}q ."></p>

Here $\tau$ is the number of positive divisors. Suppose $\mathcal W\subset[1,Q]$ consists of moduli each with a divisor at least $Y_0$ supported on primes at most $z$. For fixed nonnegative integers $A,k$ and $Q\le X$, $Q^{k+1}\le X^k$, we obtain uniformly for sufficiently large $x$, even allowing $x\le X\le x^2$,

<p align="center"><img src="equations/104.svg" alt="\sum_{q\in\mathcal W}\tau(q)^3|\Delta(q)| \le 7 X/(\log x)^A. \tag{C5}"></p>

All coefficients are bounded by one. Only $1\le a\le X$ is required. In (D2) every discarded full modulus has such a divisor and at most $\tau(q)^3$ ordered presentations. The fixed power saving in its maximum size allows a fixed $k$.

For $b\ge0$ integral use

<p align="center"><img src="equations/105.svg" alt="\sum_{n\le X}\frac{\tau(n)^b}n\le(1+\log X)^{2^b}."></p>

Indeed the next moment is at most the square of the previous one by summing over divisors and using submultiplicativity. Removing the reciprocal costs at most $X$. In particular $\tau(a)Q\le X$ eventually, as seen by taking the moment of order $2(k+1)$ and bounding the fixed logarithmic power by $X$.

For any fixed nonnegative integer $B$ set $D=2B+546$ and $\eta=D(\log\log x)^2/\log x$. Eventually $p^\eta\le4/3$ for every $p\le z$. Writing $u_p=p^\eta/p$, we have
$`(1-u_p)^{-1}\le(1+u_p)^4`$ since $0\le u_p\le2/3$. Thus

<p align="center"><img src="equations/106.svg" alt="\sum_{\substack{d\le X\\p\mid d\ \Rightarrow\ p\le z}} d^{\eta-1} \le\prod_{p\le z}(1+u_p)^4\le(1+\log x)^{16}."></p>

The last bound follows from the second Mertens theorem. For the first bound one can stay with finite sums. Remove one prime from the allowed set. Each removed term divided by that prime in its index is back in the original set, so the original sum is at most $(1-u_p)^{-1}$ times the smaller sum.

Choose one witnessing divisor $d$ per modulus and sum over $(d,q/d)$. Since $Y_0^\eta=(\log x)^D$ this gives

<p align="center"><img src="equations/107.svg" alt="(\log x)^D\sum_{q\in\mathcal W}1/q \le (1+\log x)^{16}(1+\log X)."></p>

Cauchy with the eighth reciprocal moment proves $M(\mathcal W)\le(\log x)^{-B}$, using $1+\log X\le(\log x)^2$.

Fold the rectangle by $t=nm$ at cost at most $\tau(t)$. By $q\le\tau(q)\varphi(q)$, the average part on the left of (C5) costs at most $M(\mathcal W)\sum_{t\le X}\tau(t)$. The residue part costs at most $\sum_{t\le X}\tau(t)S(t)$ where

<p align="center"><img src="equations/108.svg" alt="S(t)=\sum_{\substack{q\in\mathcal W\\t\equiv a\bmod q}}\tau(q)^3."></p>

The term $t=a$ costs at most $\tau(a)Q M(\mathcal W)$. Counting a single class gives $\sum_{t\le X}S(t)\le2X M(\mathcal W)$. For $t\ne a$ we have $S(t)\le\tau(|t-a|)^4$. Apply

<p align="center"><img src="equations/109.svg" alt="r s\le Ls+(r^4+s^2)/L\qquad(s\ge0,\ L&gt;0)"></p>

with $r=\tau(t)$, $s=S(t)$. The positive distances occur at most twice, so the sum of the last two numerator terms is at most $3X(\log x)^{512}$. Taking $L=(\log x)^{A+512}$ and $B=2A+512$ gives (C5). For $X\asymp x$ the same full moments prove (D3) by Cauchy in $t$, with each positive distance still occurring at most twice. The wider shift range uses the separate short-divisor argument in the dispersion appendix.

To apply (C5) to the exact signed-box notation take $X=\lceil 4Kx\rceil$ when $UV\le Kx$ and $a\le Kx$, $K\ge1$. Allow every subcollection of exceptional triples, even with a joint complex weight bounded by one. The triple multiplicity estimate and (C5) give a bound of $7(4K+1)x/(\log x)^A$.

## Removing divisors of the shift uniformly

One can delete $n\mid a$ before using the first coefficient in the dispersion argument. We spell out the order of the uniform bounds. Take $x\le X\le x^2$ enclosing the shift and the rectangle, for instance as in (C5). For each fixed $`\delta\gt 0`$ the full moments above give
$\max_{1\le t\le X}\tau(t)\le x^\delta$ eventually. Take a moment of order $`m\gt 3/\delta`$, sum over $[1,X]$ and absorb the fixed logarithmic power by $x$.

For every $q$-class test of the first coefficient, including the auxiliary coprimality condition, the change costs at most $2\tau(a)$. In the box $2U\ge x^\epsilon$ and $2\le U\le X$. For each integer $j\ge2$ choose $B_j$ so

<p align="center"><img src="equations/110.svg" alt="\tau(a)(\log x)^j\le B_j x^\epsilon"></p>

for all $x\ge2$ and all these shifts. Use the preceding moment bound with $\delta=\epsilon/2$ for sufficiently large $x$, and $\tau(a)\le x^2$ throughout the bounded initial interval. Thus adding $4B_j2^j$ to the original constant at precision $j$ suffices. This selects the whole constant function before any later request for SW precision.

For the signed error let $Q$ now be the maximum full modulus allowed by the three block endpoints and let $v=2V$ be the upper endpoint for the second coefficient. Put $`H_4=\sum_{q\le Q}\tau(q)^4/q`$. For large $x$ the first two level restrictions give $Qx^\epsilon\le x$ and $v x^\epsilon\le4Kx$. Indeed the full modulus is at most $32x^{1-8\epsilon}$, and $2U\ge x^\epsilon$ as noted above.

Use the multiplicity majorant $\tau(q)^3$ on any subcollection. The total absolute change, including the unit-class averages, is at most

<p align="center"><img src="equations/111.svg" alt="\tau(a)\{QH_4+v(P^4+H_4)\},\qquad P=x^{\epsilon/6}."></p>

In fact each deleted $n$ has at most one partner with $nm=a$, paid by $QH_4$. Every other partner costs at most $\tau(|nm-a|)^4\le P^4$ on the residue side. The average costs at most $H_4$ per partner. For every fixed $A$, eventually $\tau(a), H_4,(\log x)^A\le P$. The displayed cost is then at most $2(1+4K)x/(\log x)^A$. This proves simultaneous control for the original signed sum and all subsequent class tests.

Together the two deletions give an equivalence at the signed interface with $a\le Kx$ and the original scale assumptions. In the restricted version the first sequence vanishes on divisors of $a$, and each of the last two modulus variables separately has smooth part below $Y_0$. The unrestricted bound implies this version by multiplying each of the last two weights by its own indicator. Conversely, (C5) pays for the discarded triples. On the remaining triples delete the shift divisors using the preceding bound, then apply the restricted estimate with the enlarged class constants. The separate restrictions matter for preserving the product structure. A large smooth divisor of the full modulus is used only as a majorant for the discarded set.
