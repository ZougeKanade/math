# Two free variables in progressions

[Full PDF](Manuscript.pdf) · [LaTeX source](Manuscript.tex) · [Display equations](displays.tex) · [Paper and supporting files](README.md)

We give the instance of [Lichtman, version 1, Proposition 3.2](https://arxiv.org/pdf/2309.08522v1#page=9) used in the manuscript, starting from the complete Weil bound. Lichtman attributes the progression estimate to earlier work and indicates a proof by Weil's bound and the fundamental lemma. We include the truncation and the order of parameter choices. The argument is uniform even for shifts larger than needed here.

## A rectangle

For a positive modulus $q$ and reduced residue $a$ put

<p align="center"><img src="equations/112.svg" alt="E_q(n;a)={\bf1}_{n\equiv a\bmod q}-{\bf1}_{(n,q)=1}/\varphi(q)."></p>

For any two finite intervals of consecutive integers $I,J$ we have

<p align="center"><img src="equations/113.svg" alt="\left|\sum_{i\in I,j\in J} E_q(ij;a)\right| \ll_\delta q^{1/2+\delta}\qquad(\delta&gt;0). \tag{A1}"></p>

For $q=1$ the sum vanishes. A full period in either variable contributes zero after fixing the other. A nonunit gives zero and a unit gives one solution among the $\varphi(q)$ reduced residues. Remove full periods, so both lengths are at most $q$.

Write $e_q(t)=\exp(2\pi it/q)$ and $`F_I(h)=\sum_{i\in I}e_q(-hi)`$. Let $R(a)$ count solutions in the rectangle. Fourier inversion gives

<p align="center"><img src="equations/114.svg" alt="R(a)=q^{-2}\sum_{h,k\bmod q} F_I(h)F_J(k) \sum_{u\bmod q}^{*} e_q(hu+ka\bar u)."></p>

Averaging $R$ over reduced $a$ gives the coprime term of (A1). If either frequency is zero the inner sum is independent of $a$. For the other frequencies the [complete Weil bound](https://people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf#page=14) (Iwaniec and Kowalski, Corollary 11.12) is
$`\tau(q)\sqrt{q\,(h,ka,q)}\le \tau(q)\sqrt q\,\sqrt{(h,q)}`$.
Centering costs at most a factor two. The geometric sum gives
$|F_I(h)|\ll q/\min(h,q-h)$ for $`0\lt h\lt q`$. Moreover

<p align="center"><img src="equations/115.svg" alt="\sum_{1\le h\le q/2}\frac{\sqrt{(h,q)}}h \le \sum_{d\mid q}d^{-1/2}\sum_{1\le j\le q/(2d)}j^{-1} \le \tau(q)(1+\log q)."></p>

Use the geometric bound without the gcd in the other coordinate. This proves (A1).

For a convenient explicit variant, let $`H_q=\sum_{j=1}^q 1/j`$. Keep the original intervals of arbitrary length. Compare two unit classes first, which removes both axes, and average over the second class at the end. For every nonzero frequency use the bound

<p align="center"><img src="equations/116.svg" alt="|F_I(h)|\le q\left(\frac1h+\frac1{q-h}\right)."></p>

It follows from the geometric series independently of the length. Replace the square-root gcd by $(h,q)$ and overestimate the second sum with the same weight. Each weighted Fourier sum is at most $2q\tau(q)H_q$, using reflection and $`\sum_{d\mid q}\sum_{d\mid h,\ 1\le h\lt q}d/h\le\tau(q)H_q`$. Consequently an explicit upper bound in (A1) is $`8\sqrt q\,\tau(q)^3 H_q^2`$. A fixed multiplier coprime to $q$ changes the unit class, and a nonunit multiplier makes every summand zero.

## Roughness on both coordinates

Let $z_0=X^{1/(\log\log X)^3}$. Take integer subintervals
$I\subset(U,2U]$, $J\subset(V,2V]$ and the weight $E_q(mij;a)$ for a fixed positive integer $m$. If $`(m,q)\gt 1`$ the weight vanishes.

Label the events $p\mid i$ and $p\mid j$ separately for each prime $p\le z_0$. Let $r$ count the events holding. For a prescribed $`D\gt 0`$ take $K=\lceil C_D\log\log X\rceil$. By the alternating binomial identity,

<p align="center"><img src="equations/117.svg" alt="\left|{\bf1}_{r=0}-\sum_{k&lt;K}(-1)^k{r\choose k}\right|\le {r\choose K}."></p>

Each selected subset of events gives products $d,e$ on the two sides. The same prime may appear on both sides. There are at most $(2+2z_0)^{K+1}=X^{o(1)}$ subsets of size at most $K$. If $`(de,q)\gt 1`$ both terms vanish. Otherwise write $i=di',j=ej'$. The new variables lie in intervals and the residue becomes $a(mde)^{-1}$. Thus the truncated polynomial costs at most $X^{o(1)}q^{1/2+\delta}$ by (A1).

For the absolute approximation error use the sum of the two nonnegative terms defining $E_q$. Apply (A1) to each subset of size $K$ to replace the progression by the coprime term at the same total error. The count before imposing coprimality is at most $4UV/(de)$ since the variables are positive. Thus the additional cost is at most

<p align="center"><img src="equations/118.svg" alt="\frac{8UV}{\varphi(q)} \frac{(2\sum_{p\le z_0}1/p)^K}{K!} \ll_D \frac{UV}{\varphi(q)(\log X)^D}."></p>

The first bound follows by expanding a power of a positive sum and keeping the distinct tagged choices. Mertens' upper estimate and $K!\ge(K/e)^K$ give the last inequality for $C_D$ sufficiently large. This proves the rough rectangle bound

<p align="center"><img src="equations/119.svg" alt="O_{\delta,D}\left(X^{o(1)}q^{1/2+\delta} +\frac{UV}{\varphi(q)(\log X)^D}\right). \tag{A2}"></p>

## A product interval

Assume $`U,V\gt X^{3\epsilon}`$, $UVM\asymp X$, and $m\in(M,2M]$.
A nonempty block forces $M\ge1/2$. Restrict $mij$ to an interval in $[X,2X]$. Partition $(U,2U]$ into $H=\lceil(\log X)^B\rceil$ equal real strips and intersect with the integers. On each strip the admissible $j$ form an interval depending on $i$. Inner and outer rectangular approximations leave at most two boundary rectangles of height $O(V/H+1)$, even if the inner interval is empty. Indeed each endpoint $w/(mi)$ varies by $O(X/(mUH))=O(V/H)$, and clipping is nonexpanding. The total cardinality of the boundary rectangles is $O(U(V/H+1))$.

Use (A2) on each inner rectangle. On the boundary bound the absolute contribution by the sum of the nonnegative terms, replace the progression by the coprime term using (A2), and use the cardinality bound. This gives

<p align="center"><img src="equations/120.svg" alt="O_{\delta,D}\left(HX^{o(1)}q^{1/2+\delta} +\frac{UV}{\varphi(q)} \left(\frac H{(\log X)^D}+\frac1H+\frac1V\right)\right). \tag{A3}"></p>

All arguments allow a further prefix restriction on $i$. Thus partial summation inserts $\log i$ at cost $O(\log X)$, since $U\ll X$.

## Summation

Let $`|\alpha_m|\le\tau(m)^{B_0}`$ for fixed nonnegative integer $B_0$.
Then $\sum_{m\sim M}|\alpha_m|\ll M(1+\log X)^c$ for fixed $c$. Indeed an ordered choice of $B_0$ divisors of a prime power with exponent $e$ is described by $B_0$ exponents. Record at each of the $e$ levels the subset reaching it. The subsets form a decreasing chain so their multiplicities recover the exponents. This gives the pointwise majorant by the $2^{B_0}$-fold divisor function. Summing it uses harmonic sums.

Sum the absolute values over $q\sim Q$ coprime to $a$, with $Q\le(X/M)^{2/3-3\epsilon}$. Reciprocal totients cost $O(1+\log X)$ by expanding $q/\varphi(q)=\sum_{d\mid q}\mu^2(d)/\varphi(d)$ and using the convergent Euler product with local increments $1/(p(p-1))$. For target saving $(\log X)^{-A}$ choose $`B\gt A+c+5`$, then $`D\gt A+B+c+5`$. The second term of (A3) suffices. For the first term set $Y=X/M\gg X^{6\epsilon}$. With $\delta=\epsilon$,

<p align="center"><img src="equations/121.svg" alt="M Q^{3/2+\delta} \le X Y^{(2/3-3\epsilon)(3/2+\epsilon)-1} \le X Y^{-3\epsilon}."></p>

This absorbs all fixed logarithms and the $X^{o(1)}$ count of subsets. The required estimate follows by the triangle inequality in $m$.

## Product truncation with a boundary term

An alternative to the order cutoff in (A2) gives a particularly simple finite inequality.

Use the same two tagged sets of small primes, and write $d,e$ for the products selected on the two sides. In inclusion-exclusion retain $de\le Y$, where $Y=\lfloor X^{1/\log\log X}\rfloor$. At a given pair of integers only subsets of active tags contribute. With no active tag, the retained sum is exact. Otherwise choose one active tag and pair each subset missing that tag with the subset obtained by adding it. Pairs wholly retained cancel. Each crossing leaves an error of modulus one. Its discarded member satisfies

<p align="center"><img src="equations/122.svg" alt="Y&lt;de\le Yz_0 ."></p>

Thus the absolute pointwise error is at most the number of active subsets in this band. Subsets are uniquely specified by $(d,e)$, including when the same prime is selected on both sides. There are $X^{o(1)}$ pairs up to $Yz_0$.

Apply the comparison separately to the progression count and to its nonnegative coprime average. The retained discrepancies cost (A1) per subset. For each boundary subset charge (A1) once and twice the coprime average. The latter costs at most $8UV/(\varphi(q)de)$. Put $\eta=1/\log z_0$. The sum of $1/(de)$ over the band is at most

<p align="center"><img src="equations/123.svg" alt="Y^{-\eta}\prod_{p\le z_0}(1+p^{-1+\eta})^2 \ll \exp(-(\log\log X)^2)(\log X)^{O(1)},"></p>

by $p^\eta\le \exp(1)$ and Mertens' bound. This proves (A2) with the same quantifiers. A single copy gives the corresponding one-variable argument with the elementary rounding estimate used in §2.1 of the manuscript.

More explicitly, suppose $I=(A,B]$, $J=(C,D]$ have natural endpoints, $z=\lfloor z_0\rfloor\ge1$, $Y$ is a positive integer and $\eta\ge0$. The same comparison bounds the modulus of the discrepancy on the two rough variables by

<p align="center"><img src="equations/124.svg" alt="\left(8Yz\sqrt q\,\tau(q)^3 H_q^2 +\frac{2BD}{\varphi(q)Y^\eta}\right) \prod_{p\le z}(1+p^{\eta-1})^2 ."></p>

For every retained or crossing subset its count of one is bounded by $Yz(de)^{\eta-1}$. For a crossing subset its reciprocal product is at most $(de)^{\eta-1}/Y^\eta$. Summing both estimates uses the same expansion over the two copies of each prime. This avoids counting or deduplicating products.

## A telescoping estimate for the product interval

The same Euler product gives a finite version with a product cutoff. Write $\mathcal R$ for the preceding bound. For any positive integers $h,r$ with $B-A\le hr$ the cost of one upper product endpoint is at most

<p align="center"><img src="equations/125.svg" alt="h\mathcal R+rD/\varphi(q)."></p>

Indeed for $`m\gt 0`$ and product at most $T\ge0$, use the nonincreasing height
$f(i)=\min(D,\lfloor T\rfloor\mathbin{\rm div}(m\max(1,i)))$.
Keep the condition $`j\gt C`$ and roughness in the two nonnegative measures. Split the first interval into at most $h$ strips of width at most $r$. For a strip $(l,u]$, compare the progression count at the variable height to the rectangular counts at $f(u)$ and $f(l)$. Compare the model count at these two heights as well. The rectangle discrepancy costs at most $\mathcal R$ and the model count changes by at most
$r(f(l)-f(u))/\varphi(q)$. The height losses telescope. This argument also handles an empty vertical interval.

Subtracting two prefix sums costs twice the bound, uniformly under any further prefix restriction on the first coordinate. Partial summation inserts the logarithm at most at cost $2\log B$ for $B\ge2$. Taking $h=\lceil(\log X)^b\rceil$ and $r=\lceil(B-A)/h\rceil$ gives a boundary term of relative size $O(1/h+1/U)$. Here $b$ denotes the logarithmic mesh exponent. With the previous choices of $Y,\eta$ the same summation over $m,q$ applies.

## Explicit parameter choices

Here we quantify the estimate in the summation paragraph above. Take $`0\lt \epsilon\lt 1/100`$. Use upper endpoints $u=2U,v=2V,w=2M,d=2Q$, with $UVM$ between $X/K$ and $KX$. The input block with parameter $u$ is $(u/2,u]$. Use $v,w,d$ for the other free variable, the coefficient variable and the modulus. Let $b$ bound the divisor exponent of the coefficients, $A$ be the requested saving and $K\ge1$ the fixed scale-comparison constant. Take

<p align="center"><img src="equations/126.svg" alt="\delta=\epsilon^2,\qquad D=A+20+2^{b+1},\qquad T=(\log X)^D,\qquad Y=\lceil X^{\delta/2}\rceil,\qquad \eta=(\log\log X)^2/\log X,\qquad z=\lfloor z_0\rfloor."></p>

The following bounds hold for all sufficiently large $X$, uniformly over the boxes. First $Yz\le X^{2\delta}$, $T^{24}\le X^\delta$ and $T^{24}\le Y^\eta$. For the last inequality compare logarithms using $\log\log X\ge48D/\delta$. For $p\le z$,
$p^\eta\le\exp(1/\log\log X)\le2$. Thus the Euler product $P$ above is at most $\exp(4\sum_{p\le X}1/p)\le(\log X+1)^8\le T$.

Put $V_0=X/(w/2)$. The two large free variables and comparability give $V_0\ge X^{5\epsilon}$ eventually. We have $d\le 2V_0^{2/3-3\epsilon}$ and

<p align="center"><img src="equations/127.svg" alt="uvw\le8KX,\qquad wd\sqrt d\, X^{2\delta}\le X/X^\delta ."></p>

For the second bound use $d^{3/2}\le4V_0^{1-9\epsilon/2}$ and $8X^{3\delta}\le V_0^{9\epsilon/2}$. All four upper endpoints are at most $X^2$. In particular $1+\log n\le(\log X)^2$ on these parameters.

For the reciprocal divisor moment
$`M_j(n)=\sum_{m\le n}\tau(m)^j/m`$, splitting each integer over its divisors and using $\tau(ef)\le\tau(e)\tau(f)$ gives $M_{j+1}(n)\le M_j(n)^2$. Thus $M_j(n)\le(1+\log n)^{2^j}$. We obtain

<p align="center"><img src="equations/128.svg" alt="\sum_{m\sim w/2}|\alpha_m|\le wT,\quad \sum_{q\le d}1/\varphi(q)\le T,\quad \sum_{q\le d}8\sqrt q\,\tau(q)^3 H_q^2\le8d\sqrt d\,T."></p>

Here $q\le\tau(q)\varphi(q)$ follows by summing the totients over divisors. The complete-sum costs use $M_3$ and $H_q\le1+\log d$.

Take $h=\lceil T^{10}\rceil$, $r=\lceil u/T^{10}\rceil$, so $h\le2T^{10}$ and $r\le2u/T^{10}$ since $u\ge X^\delta$. For either choice of the logarithmic weight, the absolute discrepancy summed over moduli is bounded by

<p align="center"><img src="equations/129.svg" alt="wT\cdot 2T\cdot 2\left[ 2T^{10}\left(X^{2\delta}\,8d\sqrt d\,T +\frac{2uv}{T^{24}}T\right)T +\frac{2u}{T^{10}}vT\right]."></p>

Multiply by $T$. The three terms are at most $64X/T^9$, $128X/T^8$ and $64X/T^5$, since $K\le T$. In particular the sum of absolute discrepancies is at most $256X/(\log X)^A$ for every fixed $A,b,K,\epsilon$ after choosing the threshold.
