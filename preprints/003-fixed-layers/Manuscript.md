# Three Characterizations of the Divisibility Level for Prime Reweighting on Finitely Many Factor Layers

[Full PDF](Manuscript.pdf) · [LaTeX source](Manuscript.tex) · [Display equations](displays.tex) · [Paper and supporting files](README.md)

**Author**  ZougeKanade

**Project**  Zouge Mathematics (project name only, no institutional affiliation implied)

**AI research contributors**  OpenAI Codex

**External AI reading of an earlier draft**  Gemini Hydrogen

Preprint · Revision 1 · 6 December 2026

## Abstract

Fix a positive integer $K$. For an even target $N$, give each prime $`p \lt  N`$ a nonnegative bounded weight. We require weight zero whenever $N-p$ is prime and weight one whenever $N-p$ has more than $K$ prime factors counted with multiplicity. How far can we preserve ordinary divisibility statistics of $N-p$, summed in absolute error over divisors up to $N^\theta$? We allow each divisor its own interval and small-modulus progression in the source variable $p$. We require arbitrarily large logarithmic savings for all but a correspondingly small exceptional set of targets.

We prove that the supremum of the feasible levels equals the supremum in each of two other problems. One asks for bounded densities on positive simplices with prescribed signs, support and vanishing marginal sums. The other asks for feasibility along infinitely many denominators in a family of finite linear programs. Multinomial sampling and Dirichlet smoothing preserve the coefficient bounds in opposite directions. Below the common supremum, the resulting weights work on the actual primes. Above it, even interval tests without progressions force a positive fraction of the natural two-prime scale in error, for each fixed weight bound and almost all even targets in a quantitative sense. The argument does not decide attainment at the supremum in general.

This preprint presents paper proofs. Neither main theorem has a complete Lean verification. The manuscript has not undergone human peer review. See [Evidence and scope](Evidence.md).

## 1. The three problems

Write $\Omega(m)$ for the number of prime factors counted with multiplicity, with $\Omega(1)=0$. Layer $j$ consists of the complements $m=N-p$ with $\Omega(m)=j$. The possible complement $m=1$ is outside the positive layers. Its weight is subject to the ordinary bounds and it is absent from the proportional windows used below. All logarithms are natural. All levels belong to $(0,1)$. We use supremum zero for an empty family of levels.

### 1.1. Weights on the full source of primes

For a fixed even integer $N\ge4$ let $w_N$ assign real weights to **all** primes below $N$. The conditions on an admissible assignment with bound $`C \gt  0`$ are

<p align="center"><img src="equations/001.svg" alt="\begin{aligned} 0&amp;\le w_N(p)\le C,\\ w_N(p)&amp;=0\quad\text{if }N-p\text{ is prime},\\ w_N(p)&amp;=1\quad\text{if }\Omega(N-p) &gt; K. \end{aligned}"></p>

Let $`E_d(N,w_N;B)`$ be the maximum of

<p align="center"><img src="equations/002.svg" alt="\left|\sum_{\substack{p &lt; N,\ p\ \mathrm{prime},\ p\in I\\p\equiv h\bmod q,\ d\mid N-p}} (w_N(p)-1)\right|"></p>

over intervals $I$, positive integers $q\le(\log N)^B$, and residues $h\bmod q$. For large $N$ this is a maximum over finitely many distinct tests. Put

<p align="center"><img src="equations/003.svg" alt="D_\theta(N,w_N;B)=\sum_{1\le d\le N^\theta}E_d(N,w_N;B). \tag{1}"></p>

Write $D_\theta^0$ for the same sum with $q=1$ only. Call $\theta$ **arithmetically feasible**, written $\theta\in\mathcal A_K$, if there exists a finite $`C \gt  0`$ such that for every fixed $`A,B,J \gt  0`$ and all sufficiently large real $Y$, all even $N\in[Y,2Y)$ except $O(Y/\log^J Y)$ admit an assignment as above with

<p align="center"><img src="equations/004.svg" alt="D_\theta(N,w_N;B)\ll Y/\log^A Y. \tag{2}"></p>

The constants and starting point may depend on the fixed parameters. The weight bound precedes the choice of $A,B,J$. The weights and the exceptional set may depend on them. A single assignment has to satisfy (2) with the maximum taken **inside** the divisor sum.

### 1.2. Measures and ordered projections

For $1\le j\le K$ put

<p align="center"><img src="equations/005.svg" alt="\Delta_j=\left\{x\in(0,1]^j:\sum_{i=1}^j x_i=1\right\},\qquad d\nu_j(x)=\frac{dx_2\cdots dx_j}{j!\prod_i x_i}."></p>

The first coordinate is determined by the others. The chart measure is invariant under permutations, since changing the omitted coordinate has absolute Jacobian one. At $j=1$ the reference measure is a unit atom at $(1)$. These measures need only be finite on the regions cut away from the faces.

For a tuple $`\sigma=(\sigma_j)_{1\le j\le K}`$ of finite signed Borel measures on the corresponding simplices define

<p align="center"><img src="equations/006.svg" alt="P_r\sigma=\sum_{j\ge r,\ 1\le j\le K} \sum_{\iota:[r]\hookrightarrow[j]} (x\mapsto(x_{\iota(1)},\ldots,x_{\iota(r)}))_*\sigma_j. \tag{3}"></p>

Here $[r]=\lbrace 1,\ldots,r\rbrace$. The empty projection records the sum of all masses. We put $`V_r(t)=\lbrace y\in[0,\infty)^r:\sum_{i=1}^r y_i \lt  t\rbrace`$, including the empty tuple when $`t \gt  0`$. A full projection has mass only at coordinate sum one.

Write $\theta\in\mathcal C_K$ if there exist $`\eta,C \gt  0`$ and symmetric Borel functions $g_j$ on $\Delta_j$ such that

<p align="center"><img src="equations/007.svg" alt="\begin{gathered} -1\le g_j\le C,\qquad g_1(1)=-1,\\ g_j(x)=0\ \text{when }\min_i x_i &lt; \eta,\\ \sigma_j=g_j\nu_j,\qquad (P_r\sigma)|_{V_r(\theta)}=0\quad(0\le r &lt; K). \end{gathered} \tag{4}"></p>

The density here is the **change** to a unit weight. Testing (4) against bounded Borel functions supported in the sense of vanishing outside $V_r(\theta)$ is equivalent to the measure identity. All these integrals exist absolutely. On the support the chart density is bounded by $1/(j!\eta^j)$ and the chart lies in the unit cube. Completion-measurable representatives give the same definition by taking Borel versions, imposing the support cutoff, clipping and symmetrizing. The point layer must retain its specified value.

For later use, put $w=1-\sum y_i$. On $`\sum y_i \lt  1`$ with positive marked coordinates the marginal has density, relative to $dy/\prod y_i$,

<p align="center"><img src="equations/008.svg" alt="\mathcal M_r g(y)= \sum_{l=1}^{K-r}\frac{1}{l!} \int_{\substack{u_i &gt; 0\\ \sum u_i=w}} g_{r+l}(y,u)\,\frac{du_2\cdots du_l}{\prod_i u_i}. \tag{5}"></p>

Here $g$ is symmetric and bounded with support away from the faces. Each summand uses the chart that eliminates the first unmarked coordinate. Fubini and the $(r+l)!/l!$ injections give (5). For $l=1$ use $g_{r+1}(y,w)/w$. Formula (5) also gives the empty mass. For $`r \gt  0`$, (4) only requires almost-everywhere vanishing on the visible region. The construction will require uniform control at individual marked vectors.

### 1.3. Finite grids

For each positive integer $n$ and $1\le j\le K$ use all **ordered** positive integer tuples $k$ of length $j$ and sum $n$, with atom at $k/n$ and reference mass

<p align="center"><img src="equations/009.svg" alt="v_{j,n}(k)=\frac{n}{j!\prod_i k_i}. \tag{6}"></p>

Use symmetric real unknown masses $z_j(k)$. The constraints are

<p align="center"><img src="equations/010.svg" alt="-v_{j,n}(k)\le z_j(k)\le C v_{j,n}(k),\qquad z_1(n)=-1,\qquad z_j(k)=0\quad(\min k_i/n &lt; \eta),"></p>

<p align="center"><img src="equations/011.svg" alt="\left\|(P_r z)|_{V_r(\theta)}\right\|_{\mathrm{TV}}\le 1/n \qquad (0\le r &lt; K). \tag{7}"></p>

Total variation is the sum of absolute masses after collecting coincident projected points. Equivalently test against every function of modulus at most one vanishing off the region. The sign of the collected mass gives equality in this dual bound. A finite program uses an auxiliary variable for each visible projected point, bounding both signs of its collected mass, with sum at most $1/n$ for each $r$. In particular no cancellation between distinct points is allowed. At rational parameters all coefficients are rational. For any real level $\theta$, a projected count tuple $a$ is visible exactly when $`\sum_i a_i \lt  \lceil n\theta\rceil`$. Thus one may use the rational level $\lceil n\theta\rceil/n$ at this denominator, retaining the strict inequality even when $n\theta$ is an integer.

Write $\theta\in\mathcal L_K$ if fixed positive rational $\eta,C$ work for infinitely many $n$. Shrinking $\eta$ and enlarging $C$ explains why rationality of these two bounds is harmless.

For a small check on the conventions, take $K=3$, $n=12$, $\eta=1/4$ and $C=7$. The following table gives the mass **per ordered tuple**, with all permutations included and unlisted masses zero.

| Counts up to permutation | Mass per tuple | Number of tuples |
|---|---:|---:|
| $(12)$ | $-1$ | 1 |
| $(3,9)$ | $-1/6$ | 2 |
| $(6,6)$ | $7/6$ | 1 |
| $(3,3,6)$ | $1/18$ | 3 |

The masses sum to zero. At level $1/2$ the only visible nonempty projection of a listed atom is the single count $3$, whose collected mass is $-1/3+1/3=0$. At level $61/120$ this same assignment fails. The newly visible single count $6$ has mass $5/2$, and the pair $(3,3)$ has mass $1/3$ because both injections count. The [exact check](certificates/grid.py) includes the box constraints and the endpoints. This example tests one assignment at a single denominator.

### 1.4. Results and scope

**Theorem 1.** For every fixed positive integer $K$,

<p align="center"><img src="equations/012.svg" alt="\begin{aligned} \alpha\in\mathcal A_K &amp;\Longrightarrow (0,\alpha)\subseteq\mathcal C_K,\\ \mathcal L_K &amp;\subseteq\mathcal C_K,\\ \alpha\in\mathcal C_K &amp;\Longrightarrow (0,\alpha)\subseteq\mathcal L_K\cap\mathcal A_K. \end{aligned} \tag{8}"></p>

In the last line, each smaller grid level works at every sufficiently large denominator with tolerance $\exp(-c n)$ for some fixed $`c \gt  0`$, with the support cutoff and upper bound fixed as $n$ varies. For the same smaller levels one can choose the arithmetic assignments at each scale before choosing $A,B,J$. The three suprema therefore coincide. Write $\Theta_K$ for their common value. Every strictly smaller positive level is feasible in all three problems and every strictly larger level below one fails in all three.

**Theorem 2.** Put

<p align="center"><img src="equations/013.svg" alt="\begin{gathered} \mathfrak S(N)=2\prod_{p &gt; 2}\left(1-\frac{1}{(p-1)^2}\right) \prod_{\substack{p\mid N\\p &gt; 2}}\frac{p-1}{p-2},\\ H(N)=\mathfrak S(N)\frac{N}{\log^2 N}, \end{gathered}"></p>

with products over primes. For $`\Theta_K \lt  \theta \lt  1`$ and each fixed $`C \gt  0`$ there is a $`c \gt  0`$ such that for every fixed $`J \gt  0`$ and all sufficiently large real $Y$, outside $O_J(Y/\log^J Y)$ even targets in $[Y,2Y)$, every admissible assignment with bound $C$ satisfies

<p align="center"><img src="equations/014.svg" alt="D_\theta^0(N,w_N) &gt; cH(N). \tag{9}"></p>

Dependence on $K,\theta,C$ is understood. In particular $c$ is independent of $J$.

**Relation to earlier work.** Ford and Maynard [FM, §6] give the antecedent for (5). By symmetry the factor $1/l!$ amounts to integrating the free coordinates in increasing order, giving the integral in their (6.2). Their condition holds pointwise through the boundary of the marked region and their class of functions has additional regularity and support restrictions. Their Theorem 6.3 constructs arithmetic sequences under Type I and Type II constraints, including examples with unit reference sequence. Their Theorem 6.4 relates cancellation to fragmentation identities. Aquila [A, §9, Proposition 9.2] constructs sequences for a reflected problem with a presieved reference sequence, imposing additional bilinear and twisted tests in specified ranges. These comparisons concern the mathematical formulations. Our proofs use neither construction.

Here the source consists of the actual primes below each target. We require deletion of every prime partner, cap the number of prime factors on the movable layers and ask for ordinary divisibility tests with progressions and interval maxima. We establish necessity for arbitrary bounded changes on this source, discretization in both directions with the sign constraints intact, and realization at every lower level. We use no Type II condition on the reweighted sequence. Bilinear exponential sum estimates enter the construction.

The quantifier over infinitely many grids matters. The theorem gives neither a decision by one finite program nor an answer about attainment in general. It does not assert any uniformity as $K$ grows with $Y$. Each target has its own assignment, although the construction in §6 uses one common function of the complement at a given scale. They do not exhibit an even integer without a Goldbach representation.

For orientation, when $K=2$ the nonempty visible projection has density $g_2(t,1-t)/(1-t)$ relative to $dt/t$ for $`0 \lt  t \lt  \theta`$. At $\theta\ge1/2$ cancellation and symmetry force $g_2=0$ almost everywhere, so the empty projection cannot cancel. Conversely for $`\theta \lt  1/2`$ take a positive constant on $\theta\le t\le1-\theta$ and zero outside. The constant can be chosen to give total second-layer mass one. Hence Theorem 1 gives $\Theta_2=1/2$. In this example one can also exclude the endpoint. For grids this follows from the second implication in (8). The proof in §2 keeps the same upper bound $C$ on the continuous changes at every strictly smaller level $\beta$. Arithmetic feasibility at $1/2$ would therefore give

<p align="center"><img src="equations/015.svg" alt="1\le \frac C2\int_\beta^{1-\beta}\frac{dt}{t(1-t)}"></p>

for every $`\beta \lt  1/2`$ in $(0,1)$, which fails as $\beta$ increases to $1/2$.

**Proof outline.** In §2 the freedom to restrict each divisor row to an interval allows us to impose a lower bound on all prime factors. Two independent windows then give positive reference measures against which even arbitrary choices of changes are bounded. Section 3 passes between these measures and finite grids. For the return to the primes, §4 uses the grids to control each individual fiber. This is essential in §5, where the prime factors of a fixed divisor are held fixed during integration. Section 6 handles all row maxima. Section 7 proves Theorem 2 independently of the companion preprint.

## 2. Why arbitrary assignments give continuous measures

We first isolate two elementary limiting arguments. The first concerns measures supported on compact subsets of the simplices.

**Lemma 3 (domination and passage of projections).** Fix $`C \gt  0`$ and $`0 \lt  \eta \lt  1/K`$ and put $`T_j=\Delta_j\cap[\eta,1]^j`$. Suppose finite symmetric positive measures $\mu_{j,b}$ on $T_j$ converge weakly to $`\nu_j|_{T_j}`$ as $b\to\infty$. Suppose symmetric signed measures $\sigma_{j,b}$ on the same sets satisfy

<p align="center"><img src="equations/016.svg" alt="-\mu_{j,b}\le \sigma_{j,b}\le C\mu_{j,b}, \qquad \sigma_{1,b}=-\mu_{1,b}."></p>

If $`P_r\sigma_b`$ tends to zero on every continuous test with compact support inside $V_r(t)$, for $`0\le r \lt  K`$, then $t\in\mathcal C_K$ for $`0 \lt  t \lt  1`$. It also suffices to have convergence to zero on a countable family of relatively compact half-open rectangular boxes covering the positive part of $V_r(t)$ and generating its Borel sets, closed under nonempty finite intersections. In this formulation assume that box boundaries have zero mass under the limiting positive projections, and at $r=0$ test the total mass.

*Proof.* The variations are uniformly bounded. Take one weakly convergent subsequence in all layers by weak-* compactness on bounded sets of signed measures and separability of the continuous test spaces. The two order inequalities pass to the limit by testing nonnegative continuous functions. In particular the upper bound in the conclusion can be the original $C$. Radon–Nikodym gives bounded relative densities. Choose Borel representatives, clip them to $[-1,C]$, fix the first layer at $-1$, extend by zero off $T_j$ and symmetrize over all coordinate permutations. This preserves the measures and gives (4) pointwise for the bounds, support and first layer. Projections are continuous maps and (3) has finitely many terms. For the box version apply weak convergence to the positive measures $`\sigma_{j,b}+\mu_{j,b}`$ and $\mu_{j,b}$. The limiting projections are dominated in variation by a constant times the positive ones. Restrict first to any one box in the countable cover. Its intersections with the family give a generating class closed under intersections, including the box itself. Uniqueness of finite measures gives cancellation there. The countable cover gives cancellation throughout the positive part. No mass escapes to a zero coordinate. This proves the lemma. $\square$

In applications below, faces of ordinary coordinate boxes have zero limiting projected mass inside $V_r(t)$ for $`r \gt  0`$. Indeed full projections have sum one and all the remaining projections there are absolutely continuous by (5) applied to the core indicators. We take rational half-open boxes with closure in the positive part of $V_r(t)$. At $r=0$ we always use the constant one.

For a squarefree $`m \gt  1`$ of length $j=\Omega(m)$, let $L(m)$ be the list of its prime logarithms divided by $\log m$, in any order. Give it the empirical probability measure that puts equal mass on its $j!$ orderings. Write $X=\log Y$.

**Lemma 4 (product shapes).** Fix $`0 \lt  a \lt  b`$ and $`0 \lt  \eta \lt  1/K`$. Count squarefree $m\in(aY,bY]$ of length $j$ with $L(m)\in T_j$, placing their empirical measures as above. After division by $(b-a)Y/X$, these positive measures converge weakly to $`\nu_j|_{T_j}`$.

*Proof.* It suffices to test a fixed polynomial in the coordinates, by uniform approximation on the cube and the constant test. Sum over ordered prime tuples $`t_1,\ldots,t_j`$ with product $m$ and divide by $j!$. Every factor on the support is $\ge Y^{\eta/2}$ for large $Y$. Allowing repeats costs $O_K(Y^{1-\eta/2})$, since at most $j!$ tuples give one product, and we can sum $bY/p^2$ over large primes.

Replace each prime counting measure by $dt/\log t$. Here and below the classical prime number theorem with arbitrarily large logarithmic savings follows from the progression estimate in §5. For clarity, restrict all variables to $[Y^{\eta/2},bY]$. With the other variables fixed and product $U$, cut the remaining variable at $bY/U$. Each constraint on a normalized coordinate reduces to an interval in its logarithm. Each coordinate is monotone or constant in this variable. A fixed polynomial test thus has bounded variation including the cutoffs. Partial summation gives error $\ll_D (Y/U)X^{-D}$ for any fixed $D$. The sums or integrals of the reciprocal of each of the other variables cost $O(X)$ apiece. This proves the replacement with room to spare.

In logarithmic coordinates $s_i=\log t_i$, set $s=\sum s_i=\log m$ and $`x_i=s_i/s`$. The Jacobian from $`(s,x_2,\ldots,x_j)`$ to $(s_i)$ is $s^{j-1}$. Consequently

<p align="center"><img src="equations/017.svg" alt="\frac{1}{j!}\prod_i\frac{dt_i}{\log t_i} =\frac{dm}{\log m}\,d\nu_j(x). \tag{10}"></p>

The product interval contributes $(1+o(1))(b-a)Y/X$. This includes $j=1$. $\square$

### 2.1. Removing small factors using the measured rows

Fix $\alpha\in\mathcal A_K$ and $`0 \lt  \beta \lt  \alpha`$. Choose $`0 \lt  \eta \lt  1/K`$ so small that $`\beta+K\eta \lt  \alpha`$. For a target with an admissible assignment put $`f_N(p)=w_N(p)-1`$. Its support has $\Omega(N-p)\le K$.

Consider a box test for $r$ marked coordinates as in Lemma 3, with $t=\beta$. On a product $`m=N-p \gt  1`$, sum the test over ordered distinct prime divisors, using their logarithms divided by $\log m$. Keep only products with **all** prime factors at least $m^\eta$. On squarefree products the resulting sum equals the projected test on any ordering. Averaging over orderings therefore leaves it unchanged, with no extra factorial. For $r=0$ this procedure just imposes the lower bound on every prime factor.

For now allow repeated prime factors in $m$. Impose the lower bound on each marked prime. Then remove products having any smaller prime divisor by inclusion–exclusion on their distinct small prime divisors. Only subsets of size at most $K-r$ can matter, because a term with nonzero change has at most $K$ distinct factors and the marked primes are disjoint from the small ones. This truncation is made before expanding into rows. The product $d$ of the marked primes and the selected small primes satisfies

<p align="center"><img src="equations/018.svg" alt="d\le m^{\beta+K\eta}\le N^\alpha."></p>

For fixed $d$, the number of ways to assign these roles is bounded in terms of $K$. Indeed $d$ is squarefree with at most $K$ prime factors. Each assignment of roles contributes with the sign determined by the number of selected small primes. The box inequalities and each small or large comparison are intervals in $\log m$ when the primes are fixed. Their intersection with any fixed windows for $p,m$ gives an interval of source primes. The signed sum over this interval is a test in (1) with $q=1$. We impose no further restriction on the number of factors in that row. The change itself is zero beyond the allowed layers. Hence the absolute projected change is at most $`O_K(D_\alpha^0(N,w_N))`$ **before** removal of repeats. This proof also applies to the empty projection. We may define the test to be zero at $m=1$.

Only after undoing inclusion–exclusion do we discard products with repeated prime factors. On a fixed proportional window their total contribution for each $N$ is $O_{K,C}(Y^{1-\eta/2})$ by the square count in Lemma 4. A bound on the mass of products with a very small prime factor was never required.

### 2.2. Two independent windows

Take both $p$ and $m$ in $W=(.55Y,.65Y]$. Use (2) with $A=J=4$ and $B=1$. Place empirical measures in each layer for all pairs in these windows having $m$ squarefree, $L(m)\in T_j$, $p$ prime and $N=p+m$ good. Form signed measures by multiplying each pair's contribution by $f_N(p)$. Normalize both by $(.10Y/X)^2$.

Before removing bad targets, the two variables range independently. Indeed the support forces both odd for large $Y$ and $`Y\le p+m \lt  2Y`$. Bad targets remove at most $O(Y^2/X^4)$ pairs. Lemma 4 and the prime number theorem now give exactly the positive limits in Lemma 3. The signed measures satisfy the order inequalities and the unit-layer identity because every prime partner was removed. Each marked box sum after normalization tends to zero by §2.1. Indeed the $O(Y)$ good targets contribute in absolute value at most
$O_{K,C}(Y(Y/X^4+Y^{1-\eta/2}))$
before normalization, with the implicit error constant from (2) also understood. Lemma 3 gives $\beta\in\mathcal C_K$. This proves the first implication of (8) using no targetwise lower bound for Goldbach representations.

## 3. Discretization

**Grid to continuum.** Take a sequence of feasible denominators tending to infinity. Reduce the support cutoff to some $`\eta \lt  1/K`$ if necessary. Restrict the positive grid measures (6) to $T_j$. In the chart they converge to $`\nu_j|_{T_j}`$ by ordinary Riemann sums. The cell volume is $n^{1-j}$ and the density at $k/n$ is $n^j/(j!\prod k_i)$. The polytope boundary is null for $`j \gt  1`$, and $j=1$ is exact. Now (7) and Lemma 3 prove the second implication of (8), without decreasing the level.

**Continuum to grid.** Suppose (4) holds at $\alpha$ and take $`0 \lt  \beta \lt  \alpha`$. Reduce the cutoff to $`\eta \lt  1/K`$. At $x\in T_j$, sample $n$ times independently with category probabilities $x_i$. Write

<p align="center"><img src="equations/019.svg" alt="b_k(x)=\frac{n!}{\prod k_i!}\prod x_i^{k_i}"></p>

for the count probabilities. Integrate this law against $\sigma_j$, then discard outcomes for which some $`k_i/n \lt  \eta/2`$. In particular we discard zero counts. Symmetry and the unit atom are preserved. The total variation discarded is exponentially small in $n$, uniformly after summation over layers, by the binomial deviation bound below and finiteness of $`\sum_j\lVert \sigma_j\rVert_{\mathrm{TV}}`$.

We use the following form of Hoeffding's inequality throughout. For a binomial count in $m$ independent draws, either one-sided deviation by $m a$ from its mean, with $`a \gt  0`$, has probability at most $\exp(-2ma^2)$. Indeed the log moment generating function of one centered Bernoulli variable has value and first derivative zero at the origin. Its second derivative is a Bernoulli variance under exponential tilting, at most $1/4$. Apply the exponential Markov bound with parameter $\pm4a$.

For positive counts the elementary simplex integral gives

<p align="center"><img src="equations/020.svg" alt="\int_{\Delta_j}\prod_i x_i^{k_i-1}\,dx_2\cdots dx_j =\frac{\prod_i(k_i-1)!}{(n-1)!}, \qquad \int_{\Delta_j} b_k(x)\,d\nu_j(x)=v_{j,n}(k). \tag{11}"></p>

The first formula starts at one in dimension zero. Integrating one coordinate $t$ and rescaling the others by $1-t$ reduces it to the integer beta integral, obtained by integration by parts. The second follows by cancellation of factorials. Thus the signed masses retained lie in the required interval at every grid point.

Fix an injection selecting $r$ coordinates. Before discarding, the law of the selected counts depends only on the selected probabilities, because all remaining categories may be merged. This is the same transition rule in every layer. Extend the rule to selected probabilities of sum one by giving the remainder probability zero. For any test of modulus at most one vanishing outside $V_r(\beta)$, integrate its conditional expectation against $P_r\sigma$. The part in $V_r(\alpha)$ vanishes by (4). On the complement the sum of the selected counts has binomial law with mean at least $n\alpha$, so reaching the test costs at most $\exp(-2n(\alpha-\beta)^2)$ by Hoeffding's inequality. For $r=0$ use the empty mass directly. The cost of discarding is still exponentially small after the bounded number of injections. Taking the supremum over tests proves the asserted exponential version of (7). Fix rational bounds by decreasing the support threshold and increasing the upper bound once, independently of $n$.

## 4. Smoothing with the coefficient bounds intact

We need a realization that tolerates individual large marked primes, even when their logarithmic coordinates lie in a null set. Fix

<p align="center"><img src="equations/021.svg" alt="0 &lt; \theta &lt; \gamma &lt; \beta &lt; \alpha,\qquad \alpha\in\mathcal C_K."></p>

Use §3 at level $\beta$, writing $`h \gt  0`$ for the fixed support threshold of the grids. At a positive count tuple $k$ replace its atom by the Dirichlet probability distribution with parameter vector $k$, whose density in the simplex chart is

<p align="center"><img src="equations/022.svg" alt="d_k(x)=\frac{(n-1)!}{\prod_i(k_i-1)!}\prod_i x_i^{k_i-1}."></p>

For a point use the point itself. By (11), multiplying this probability by $v_{j,n}(k)$ gives relative density exactly $b_k(x)$ with respect to $\nu_j$. Thus the smoothed relative density is

<p align="center"><img src="equations/023.svg" alt="G_{j,n}(x)=\sum_{k_i\ge1,\ \sum k_i=n} \frac{z_j(k)}{v_{j,n}(k)} b_k(x). \tag{12}"></p>

It is symmetric, has $G_{1,n}(1)=-1$, and lies in $[-1,C]$ **everywhere**. The omitted multinomial outcomes have coefficient zero. Coupling $n$ independent draws at two probability vectors bounds its Lipschitz constant by $O_C(n)$ in the sum norm. Set $`F_{j,n}=G_{j,n}`$ where every coordinate is at least $h/2$, and zero elsewhere, using the displayed weak inequality at equality.

**Lemma 5.** For all sufficiently large $n$, uniformly on positive marked vectors of sum at most $\gamma$, including the empty vector,

<p align="center"><img src="equations/024.svg" alt="|\mathcal M_r F_{\cdot,n}(y)|\ll \exp(-c&#x27; n)\qquad(0\le r &lt; K) \tag{13}"></p>

for some $`c' \gt  0`$.

*Proof.* First ignore the last cutoff. A projected Dirichlet law has parameters equal to the selected counts and their remaining total. This follows by integrating over the other coordinates after rescaling by their total mass and using (11). Full projections do not meet the indicated region. At a selected grid vector of sum less than $\beta$, projection of the smoothed measure therefore uses a density depending only on that selected grid vector. Its absolute size is at most $n^r$. Indeed a Dirichlet density with $s$ positive parameters $a_i$ of sum $n$ is

<p align="center"><img src="equations/025.svg" alt="\frac{(n-1)!}{(n-s)!} \left(\frac{(n-s)!}{\prod_i(a_i-1)!}\prod_i y_i^{a_i-1}\right),"></p>

where here the remaining coordinate is included. The parenthesis is a multinomial probability with $n-s$ draws, and $s=r+1$. For every fixed marked vector in the open simplex this formula is obtained by a change of variables in the fiber integral itself. It gives the same kernel for every injection having those selected counts, even across different layers. We may collect masses before applying the density bound. By (7) with exponential tolerance their contribution is exponentially small.

For selected grid sum at least $\beta$, the number of selected draws in the parenthesis differs from its mean by at least $n(\beta-\gamma)-O_K(1)$. This gives an exponentially small bound on the density. All grid variations together are bounded independently of $n$ by cutoff and the Riemann sum in §3. The number of injections per tuple is bounded as well.

For the final cutoff a marked coordinate below $h/2$ makes every term zero. Otherwise we only lose points with some **unmarked** coordinate below $h/2$. In the full Dirichlet density its count parameter is at least $nh$. The same probability bound makes the full density exponentially small there, even after multiplication by the polynomial prefactor. The discarded part of each fiber has chart volume at most one, in the coordinates used in (5). This also covers a fiber consisting of one point. At $r=0$ the uncut contribution is the total signed grid mass, already bounded by (7) with exponential tolerance. Multiplying the resulting ordinary projected density by $\prod y_i$ gives (13). These are formulas for each fiber with the stated cutoff convention, so there is no exceptional set of marked vectors. $\square$

Here is one explicit version of the estimate. Put $d=\beta-\gamma$ and assume $n\min(h,d)\ge4K$. With grid error $e^{-cn}$ one may bound the left side of (13) by

<p align="center"><img src="equations/026.svg" alt="n^r e^{-cn} +\sum_{j=r+1}^K\frac{j!}{(j-r)!}\, n^j(1+C)n \left(n^j e^{-h^2n/128}+n^r e^{-d^2n/128}\right)."></p>

The first term uses a single test of norm at most $n^r$ on the collected visible projection. The two losses inside parentheses are the full-density cutoff error and the invisible projected density. For the former, a discarded coordinate with $`x_i \lt  h/2`$ has a count $k_i-1$ at least $nh/4$ above its mean under $n-j$ draws. For the latter, the marked total in $n-r-1$ draws exceeds its mean by at least $nd-r$. Hoeffding's inequality gives both displayed exponents with room to spare. This version uses only the crude bounds of $n^j$ atoms and $(1+C)n$ per absolute atom mass. In particular it does not need an asymptotic for the number of grid points near the cutoff.

## 5. Uniform exponential sums on divisible integers

Put $e(t)=\exp(2\pi i t)$. We record the classical prime estimates used below. All sums over $p$ below are over primes. The Siegel–Walfisz theorem [D, §22] gives, for fixed $`L,D \gt  0`$, $T\ge 2$, positive integers $v\le(\log T)^L$ and $(b,v)=1$,

<p align="center"><img src="equations/027.svg" alt="\sum_{\substack{p\le T\\p\equiv b\bmod v}}\log p =\frac{T}{\varphi(v)}+O_{L,D}(T(\log T)^{-D}). \tag{14}"></p>

Passing from prime powers to primes costs $O(\sqrt T\log^2 T)$. Partial summation gives the analogous unweighted approximation with $dt/\log t$. We also use Vaughan's estimate [V, Theorem 3.1]. For $T\ge2$, integers $a,v$ with $v\ge1$, $(a,v)=1$ and $|\xi-a/v|\le1/v^2$,

<p align="center"><img src="equations/028.svg" alt="\left|\sum_{p\le T}(\log p)e(\xi p)\right| \ll (T/\sqrt v+T^{4/5}+\sqrt{Tv})\log^{O(1)}(2T). \tag{15}"></p>

The possible prime-power correction is absorbed. When $`v \gt  T`$ the displayed estimate follows directly by the trivial bound, so it can also be used on short prefixes. No effectiveness in the logarithmic estimates is needed.

Here is the precise transfer estimate. Let $F_j$ be symmetric functions on $\Delta_j$ bounded in modulus by a fixed constant $C$ and supported on $x_i\ge b$ for a fixed $`b \gt  0`$. They may depend on $Y$. Suppose that each function is Lipschitz with constant $\ll X^D$ on each cell cut out by a fixed number of affine hyperplanes, including each face with its own assigned values. Suppose also that for every fixed $`T \gt  0`$,

<p align="center"><img src="equations/029.svg" alt="\sup_{\sum y_i\le\gamma}|\mathcal M_r F(y)|\ll_T X^{-T} \qquad(0\le r &lt; K) \tag{16}"></p>

on positive marked vectors and the empty vector. Set $F(m)=F_j(L(m))$ on squarefree $`m \gt  1`$ of length $j\le K$ and zero elsewhere, including nonpositive integers.

**Lemma 6.** Assume the preceding hypotheses with fixed $K,b,C,D$, a uniform Lipschitz bound as stated and a uniform bound on the number of hyperplanes. For each fixed $`0 \lt  \theta \lt  \gamma \lt  1`$ and $`T \gt  0`$, uniformly for positive integers $d\le(2Y)^\theta$ and $Z=2Y/d$,

<p align="center"><img src="equations/030.svg" alt="\sup_{\xi\in\mathbb R} \left|\sum_{u\le Z} F(du)e(\xi u)\right| \ll_T Z X^{-T}. \tag{17}"></p>

The implied constant may depend on all fixed parameters and uniform bounds in the hypotheses. For $d=1$ only the empty condition in (16) is needed.

*Proof.* Discard $`du \lt  Y/X^{T+3}`$ by counting integers. On the rest $\log d/\log(du)\le\gamma$ for large $Y$, and every factor in a nonzero term is at least $Y^{b/2}$. We may assume $d$ squarefree with $`r \lt  K`$ prime factors all at least that large. Indeed a nonzero term needs $`u \gt  1`$. Mark the $r$ individual primes of $d$ in any order. Sum over the ordered free prime factors $`t_1,\ldots,t_l`$ with $1\le l\le K-r$, dividing by $l!$. Allow repeated factors and primes shared with $d$. The error is $O_{K,C}(ZY^{-b/2})$, since the number of ordered factorizations is bounded and one can sum $Z/p^2$ over large primes and $Z/p$ over $p\mid d$. In the enlarged sum evaluate the same functions on the concatenated list, normalized by $\log(d\prod t_i)$.

Choose a large fixed $L$ as specified below. Dirichlet approximation gives a reduced fraction $a/v$ with $v\le Z/X^L$ and

<p align="center"><img src="equations/031.svg" alt="|\xi-a/v|\le 2X^L/(vZ),\qquad |\xi-a/v|\le 1/v^2,"></p>

using the integer part of $Z/X^L$. We treat $v\le X^L$ first.

**Small denominators.** Write $\lambda=\xi-a/v$. For large $Y$ all free primes on the support exceed $v$ and are coprime to it. In fixed unit residue classes replace each prime variable by $dt/(\varphi(v)\log t)$. This is valid with error $O_T(ZX^{-T})$ after summing classes. To check it, fix the other variables with product $U$. The variable being replaced is between $Y^{b/2}$ and $Z/U$. On that interval all normalized logarithms travel monotonically or remain fixed. An affine comparison, after multiplication by the common positive logarithm, is linear in the variable's logarithm. Thus there are a bounded number of pieces even when a path lies in a face. The variation of the amplitude is $O(1+X^D)$, and the remaining phase $e(\lambda U t)$ has variation $O(X^L)$. For $t\ge Y^{b/2}$ we have $v\le X^L\le(\log t)^{L+1}$ for large $Y$. Thus (14) with modulus exponent $L+1$ and partial summation give replacement error $O_E((Z/U)X^{-E})$ for any fixed $E$, even after these variation losses. One-sided limits of the prime counting function give the same bound for open endpoints and isolated equality points. The reciprocal sums over the other variables and the number of residue classes cost only fixed powers of $X$. We choose the accuracy in (14) last.

In the main term the product residue is uniform on units for every $l\ge1$. Indeed each unit is the product of exactly $\varphi(v)^{l-1}$ ordered residue tuples. Averaging $e(a\prod t_i/v)$ over the residue choices thus gives the same factor for every $l$, of modulus at most one. For the continuous integral write $z=\prod t_i$, $S=\log(d\cdot z)$, let $y$ be the marked logarithms divided by $S$, and put $u_i=(\log t_i)/S$. Then $`\sum_i u_i=1-\sum_i y_i`$ and

<p align="center"><img src="equations/032.svg" alt="\prod_{i=1}^l\frac{dt_i}{\log t_i} =\frac{dz}{S}\frac{du_2\cdots du_l}{\prod_i u_i}."></p>

Indeed $`\prod_i dt_i=z\prod_i d(\log t_i)`$. Replacing the first logarithm by $z$ contributes $1/z$, and at fixed $z$ rescaling the remaining logarithms contributes $S^{l-1}$. The denominators contribute $S^{-l}/\prod_i u_i$. Together with the ordering factor $1/l!$ this gives precisely (5) after summation over $l$. Apart from the common residue factor the density of the main term is

<p align="center"><img src="equations/033.svg" alt="e(\lambda z)\frac{\mathcal M_r F(y)}{\log(d\cdot z)}\,dz."></p>

On $Y/X^{T+3}\le d z\le2Y$, the lower bounds on the prime variables do not truncate this density further, by support. Now use (16) uniformly, keeping the primes dividing $d$ fixed throughout.

**Large denominators, one free prime.** For $`v \gt  X^L`$ use (15) on every prefix up to $Z$. The bound is $\ll ZX^{O(1)-L/2}+Z^{4/5}X^{O(1)}$. Remove the logarithmic weight and insert $F$ by partial summation on the allowed range. The polynomial variation bound above applies without the small-denominator phase. Taking $L$ large suffices.

**Large denominators, several free primes.** Write $s$ for the first free prime and $\mathbf t$ for the ordered tuple of remaining primes, of product $v_{\mathbf t}$. Partition $\log s$ into $O(X/\delta)$ intervals of length at most $\delta=X^{-M}$. Within each interval split according to the signs of all affine comparisons defining the pieces, allowing equality as a separate sign. Include the support comparisons. There are a bounded number of sign patterns.

Fix an interval and a pattern. For each $\mathbf t$ the allowed integers $s$ before imposing primality form an interval $I_{\mathbf t}$. Indeed after multiplication by the common positive logarithm every comparison is affine in $\log s$, and the product window gives another interval. Empty sets, singletons and identically satisfied equalities cause no problem. On each nonempty column freeze $F$ at one allowed value. The total variation in the normalized coordinates over this interval is $O_K(\delta)$, since the normalizing logarithm is bounded below. Thus the pointwise error is $O_K(X^D\delta)$. Each product of the free primes has boundedly many ordered factorizations, and each tuple lies in just one interval and pattern (assign shared bin endpoints to one interval). Hence the total error over all intervals and patterns is $O_K(ZX^D\delta)$. Choose $M$ first to make this sufficiently small.

Let $U$ be the exponential of the upper endpoint of the current interval and $V=\exp(\delta)Z/U$. Then $s\le U$, $v_{\mathbf t}\le V$, and $UV\ll Z$. Both $U$ and $V$ are $\gg Y^{b/2}$ in a nonempty sum. Each product $v_{\mathbf t}$ occurs with multiplicity at most $K!$. For coefficients of modulus at most one we have

<p align="center"><img src="equations/034.svg" alt="\left|\sum_{s\le U}a_s \sum_{\mathbf t:\ s\in I_{\mathbf t}} b_{\mathbf t} e(\xi s v_{\mathbf t})\right|^2 \ll_K UV\big[U+(V/v+1)(U+v\log(2v))\big]. \tag{18}"></p>

Here $s$ ranges over positive integers and $a_s$ is independent of the tuple. Use $a_s$ to impose primality and absorb the frozen values into $b_{\mathbf t}$ after scaling by the fixed bound. Cauchy in $s$ removes the prime weight at cost $U$ in the square. For each pair of tuples the remaining geometric sum is over the intersection of their two intervals. Each difference of products occurs $O_K(V)$ times. The zero difference costs at most $U$ per pair. The other differences give the sum of $\min(U,1/\lVert \xi h\rVert)$ for $1\le h\le V$, up to the same multiplicity and a factor two. We take this minimum to be $U$ when $\xi h$ is an integer, which can happen even for $h\ne0$. Here $\lVert \cdot\rVert$ denotes distance to the nearest integer and $`v \gt  1`$. In consecutive blocks of length at most $\lfloor v/2\rfloor$ the points modulo one are separated by at least $1/(2v)$, by the approximation with error $1/v^2$. The closest point costs at most $U$ and the remaining points cost $O(v\log(2v))$ by summing reciprocal distances in order. This proves (18).

Now $UV\ll_K Z$, both factors have a fixed power lower bound, and $`X^L \lt  v\le Z/X^L`$. Expanding (18) gives arbitrary logarithmic savings relative to $Z$ by taking $L$ sufficiently large. For example the terms $U^2V^2/v$ and $UVv\log(2v)$ are both $\ll Z^2 X^{1-L}$. The number of intervals and patterns is bounded by a fixed power of $X$ before choosing $L$. This proves (17). $\square$

## 6. Returning to the full set of source primes

Take $n=\lceil X\rceil$ in Lemma 5 and use $F_{j,n}$ as the functions of Lemma 6. The bound in (13) is then $O(Y^{-c'})$, which implies (16) simultaneously for each fixed $T$. The Lipschitz bound on the closed core is $O(X)$. The only possible jumps occur on the fixed support faces. Put

<p align="center"><img src="equations/035.svg" alt="w_N(p)=1+F(N-p)."></p>

This assignment is admissible with a fixed upper bound $1+C$. It is chosen before the three accuracy parameters. For any $d\le(2Y)^\theta$ define the finitely supported sequence $`b_d(m)=1_{1\le m\le2Y,\ d\mid m}F(m)`$. By (17) its Fourier polynomial is uniformly $O_T(YX^{-T}/d)$ for every $T$, since the frequency on multiples is multiplied by $d$.

For a fixed source interval and progression let $a(p)$ be the indicator of its primes up to $2Y$, extended by zero. There is no need to put $`p \lt  N`$ into this sequence because $b_d$ vanishes for nonpositive arguments. Parseval and Cauchy give

<p align="center"><img src="equations/036.svg" alt="\sum_{Y\le N &lt; 2Y}|(a*b_d)(N)| \le \sqrt{Y+1}\,\|\widehat a\|_2\|\widehat b_d\|_\infty \ll_T \frac{Y^2 X^{-T}}d . \tag{19}"></p>

Here the Fourier norms use probability measure on the unit circle, and $\lVert \widehat a\rVert_2^2\le 2Y$ by Parseval. To handle all intervals, round both endpoints on a mesh of spacing $\asymp Y X^{-M}$ in $[0,2Y]$, including the ends. For fixed $N,d$, the two edge strips cost $O(YX^{-M}/d+1)$ by counting multiples of $d$. Summing these costs over $d$ gives $O(YX^{1-M}+Y^\theta)$. Take $`M \gt  A+2`$. The number of rounded tests, including $q\le(2X)^B$ and all residues, is $O(X^{2M+2B})$. For each divisor bound the rounded maximum by the sum of absolute values. Sum (19) over these tests and all divisors, paying $O(X)$ for the harmonic sum. Take $`T \gt  2M+2B+1+A+J`$. Markov's inequality gives (2). This completes the last implication of (8).

If $K=1$ the continuum condition already fails at the empty projection. The convention about the empty family handles this case. In general each implication in (8) permits comparison of the two corresponding suprema, giving equality. For a level strictly below the common supremum choose a larger continuum level, then apply (8) and monotonicity of the continuum constraints. This finishes Theorem 1. $\square$

## 7. A quantitative obstruction above the threshold

The independent windows in §2 establish necessity under the typical feasibility hypothesis. To force a cost for all but a small exceptional set of individual targets in (9), we need typical positive reference counts. We give the argument because mere existence of a prime pair would not give the normalization needed here.

### 7.1. A lower bound for the reference count

Let $R(N)$ count primes $`p \lt  N`$ for which $N-p$ is prime, in the full range. For every fixed $`J \gt  0`$ we claim

<p align="center"><img src="equations/037.svg" alt="R(N)\gg H(N) \tag{20}"></p>

apart from $O_J(Y/X^J)$ even targets in the dyadic interval, with an absolute implied lower constant. The usual almost-all binary Goldbach argument [V, §3.2] gives this from (14) and (15). We include details to specify the exceptional-set strength.

Let $W(\xi)=\sum_{p\le2Y}(\log p)e(p\xi)$ and $`I(\lambda)=\int_0^{2Y}e(\lambda t)\,dt`$. Write $Q=X^L$ for a sufficiently large fixed $L$. Use the disjoint arcs about reduced fractions $a/v\bmod 1$, $v\le Q$, of radius $2Q/Y$. On their complement Dirichlet approximation with denominator bound $\lfloor Y/Q\rfloor$ has $`Q \lt  v\le Y/Q`$ and error at most $1/v^2$. Thus (15) gives $\sup |W|\ll YX^{-D}$ on the complement, for any preassigned $D$ by choosing $L$ large. By Bessel, the sum over integer frequencies of the squared coefficients of $W^2$ restricted to this complement is at most

<p align="center"><img src="equations/038.svg" alt="\sup_{\mathrm{complement}}|W|^2\int_0^1 |W|^2\ll Y^3 X^{2-2D}."></p>

Consequently at most $O(YX^{4-2D})$ coefficients exceed $Y/X$ in absolute value. Take $`2D \gt  J+4`$.

On a chosen arc $\xi=a/v+\lambda$, (14) and partial summation yield

<p align="center"><img src="equations/039.svg" alt="W(\xi)=\frac{\mu(v)}{\varphi(v)}I(\lambda)+O_{L,F}(YX^{-F})"></p>

for arbitrary $F$. Primes dividing $v$ cost $O(\log(2v))$. For uniformity discard prefixes below $Y^{1/2}$ trivially, apply (14) above that point with modulus exponent $L+1$, and pay $O(Q)$ for variation and at most $Q$ residue classes. The sum over unit residues is $\mu(v)$. The total arc length is $O(Q^3/Y)$, so sufficiently large $F$ gives coefficient error $O(Y/X)$. The coefficient at $N$ of the main term equals

<p align="center"><img src="equations/040.svg" alt="\left(\sum_{v\le Q}\frac{\mu(v)^2 c_v(N)}{\varphi(v)^2}\right) \int_{|\lambda|\le2Q/Y} I(\lambda)^2 e(-N\lambda)\,d\lambda,"></p>

where $`c_v(N)=\sum_{a\bmod v,\ (a,v)=1} e(-aN/v)`$ is the Ramanujan sum. Fourier inversion of the interval convolution gives $N$ for the integral extended to the real line, when $`Y\le N \lt  2Y`$. Since $|I(\lambda)|\ll\min(Y,1/|\lambda|)$ the omitted integral is $O(Y/Q)$.

For fixed positive $N$, $`c_v(N)=\sum_{d\mid(v,N)}d\mu(v/d)`$ by expanding the unit condition. The infinite series converges absolutely by the Euler factors, with $c_p(N)=-1$ for $p\nmid N$ and $p-1$ otherwise. Multiplication gives exactly $\mathfrak S(N)$ for even $N$. This is bounded below by an absolute positive constant because the sum of the odd-prime product losses converges. Also

<p align="center"><img src="equations/041.svg" alt="\sum_{N\le2Y}|c_v(N)|\le2Y\tau(v),\qquad \sum_{v &gt; Q}\frac{\tau(v)}{\varphi(v)^2}\ll Q^{-1/2}."></p>

The second estimate follows from $\tau(v),v/\varphi(v)\ll_\epsilon v^\epsilon$, or by bounding the corresponding series with an extra factor $v^{1/2}$ using its Euler product. Thus at most $O(YXQ^{-1/2})$ targets have absolute tail above $1/X$. Take $`L \gt  2(J+1)`$ as well as large enough for the minor arcs. Outside the combined exceptional set the ordered log-weighted representation count, the Fourier coefficient of $W^2$ at index $N$, is

<p align="center"><img src="equations/042.svg" alt="\bigl(\mathfrak S(N)+O(1/X)\bigr) \bigl(N+O(Y/Q)\bigr)+O_J(Y/X)."></p>

The uniform positive lower bound for $\mathfrak S(N)$ makes this at least $N\mathfrak S(N)/2$ for sufficiently large $Y$ depending on $J$. No uniform upper bound for the singular series is needed. Each pair has weight at most $\log^2(2Y)$, so $R(N)\ge H(N)/8$ there. This proves (20) with the same lower constant for every $J$.

### 7.2. Shape tests relative to the actual count

Fix the same $T_j$ as in Lemma 3. On targets with $`R(N) \gt  0`$ proceed as follows. Count the squarefree $`m=N-p \gt  1`$ of length $j$ with $L(m)\in T_j$, with their empirical probability on orderings, and divide by $R(N)$. Call the resulting measures $\mu_{j,N}$. For each finite family of polynomial tests and any fixed tolerance, they approximate the integrals against $`\nu_j|_{T_j}`$ within the tolerance, apart from $O_J(Y/X^J)$ even targets for every $J$.

Indeed symmetrize each polynomial test and extend by zero off the specified layer and $T_j$. Subtract its total reference integral times the prime indicator in layer one. The resulting functions satisfy the empty equality in (16) exactly. Lemma 6 at $d=1$ and (19) with the whole source interval show that, before division, the error from the same integral times $R(N)$ is $O(Y/X^4)$ outside $O_J(Y/X^J)$ targets. Indeed take $`T \gt  J+4`$ in (19) and apply Markov's inequality, then take a finite union of the exceptional sets. After division by $R(N)$ the error is $O(X^{-2})$ by (20). This avoids any joint distribution hypothesis for the marked primes.

### 7.3. Uniform obstruction by compactness

Fix the admissible weight bound $`C \gt  0`$ and $`\Theta_K \lt  \beta \lt  \theta`$. Choose $`0 \lt  \eta \lt  1/K`$ with $`\beta+K\eta \lt  \theta`$. Work on targets satisfying (20) with its absolute constant. Use the positive measures just constructed and the signed measures obtained by multiplying each contribution by the proposed change $w_N(p)-1$. The first layer has positive mass exactly one and signed mass minus one.

There must be a finite list of polynomial tests, a positive tolerance and a number $`c \gt  0`$ such that on all sufficiently large targets passing this list and (20), every admissible assignment has $`D_\theta^0 \gt  cH(N)`$. Otherwise enumerate polynomials with rational coefficients on each $T_j$, including the constants first. For each integer $i$ choose an increasing target passing the first $i$ tests to within $1/i$, satisfying (20) and admitting error at most $H(N)/i$. The positive measures converge weakly to the reference restrictions by polynomial density and the total mass bounds. Section 2.1 gives convergence of every required signed box projection to zero after division by $R(N)$. For this application on the full interval, set aside $`m \lt  N/\log^4 N`$ first, at cost $O_{K,C}(N/\log^4 N)$. Each remaining retained product with a repeat has a prime square divisor with prime at least $(N/\log^4 N)^\eta\ge N^{\eta/2}$, so the repeat count is $O_K(N^{1-\eta/2})$. Both are negligible under (20). All divisors used remain within $N^\theta$. Lemma 3 gives $\beta\in\mathcal C_K$, a contradiction.

The fixed finite list and tolerance are independent of the desired exceptional-set exponent. Section 7.2 now proves (9). $\square$

## Appendix A. Alternative proofs by finite tests

We give a second route through the measure arguments. It uses finite tests even at the compactness step. For the quantitative obstruction, it is enough here to have (20) and the special case of §§5–6 with first layer fixed at $-1$, changes bounded below by $-1$ and functions Lipschitz on the closed core. Appendix A.4 gives an optional alternative input for (20).

### A.1. Returning from grids with a vanishing tolerance

One can dispense with the lattice Riemann sums in this direction. Use the Dirichlet mixture of §4 on grids satisfying (7) and cut it off below $b=\min(\eta/2,1/2)$. For a bounded measurable test of modulus at most one supported on $V_r(\theta-\delta)$, first remove this cutoff. The resulting change in the integral is exponentially small, uniformly in the test, by the single-coordinate tails and polynomial total absolute mass. For each ordered choice of marks the uncut integral is the expectation of the test under the projected Dirichlet law. This depends only on the marked counts in order and on $n$. If the marked counts sum to less than $n\theta$, these expectations define a single admissible test on the grid, extended by zero elsewhere. Its contribution is at most $1/n$. On the other atoms a downward deviation of size at least $\delta$ is required. To see the exponential saving, use the projected density formula in Lemma 5 with selected count sum at least $n\theta$ and evaluation sum below $\theta-\delta$. Integrating the exponentially small uniform bound over a chart of volume at most one still gives an exponentially small error for fixed $`\delta \gt  0`$. A marking using all coordinates contributes zero. In the empty projection the total mass is tested directly. Here the test stays inside the integral, so no growing pointwise density factor multiplies $1/n$.

Thus for each small $`\delta \gt  0`$ there are densities on a common truncated region with the prescribed bounds, first layer and symmetries, whose projected errors on $V_r(\theta-\delta)$ are at most $\delta$. These sets of densities are convex and nested. Minimize the sum of the squared norms in unweighted chart $L^2$ over each set, taking infima only. The infima increase to a finite limit. Choose a decreasing sequence $\delta_i\to0$ so that the infima are within $4^{-i}$ of the limit, and choose densities within $4^{-i}$ of the corresponding infima. Two successive choices have their midpoint in the earlier set. By the parallelogram identity their squared distance is $O(4^{-i})$. Finite chart volume gives summability of the successive $L^1$ distances, hence convergence almost everywhere. Take pointwise upper limits on the simplices to preserve every pointwise constraint. Dominated convergence, first on a fixed smaller visible set and then on the increasing union, gives exact cancellation at $\theta$. This argument works with a single sequence for all tests.

### A.2. Sampling before passing to the limit in §2

Suppose $\theta\in\mathcal A_K$ and fix $`0 \lt  \beta \lt  \alpha \lt  \theta`$. Choose $`0 \lt  \eta \lt  1/K`$ with $`\alpha+K\eta \lt  \theta`$. For this route fix a large denominator $n$ before sending $Y$ to infinity. Apply the multinomial probabilities of §3 to the signed measures of the independent windows and retain only counts with each $k_i/n\ge h$, where $`0 \lt  h \lt  \eta`$ is fixed and rational. Use the normalization of §2.2 so that the positive reference mass in the first layer tends to one. For each retained atom the positive reference mass has upper limit at most (6). Indeed the two-window positive limit in §2.2 integrates the multinomial probability over $T_j$, and (11) gives the upper bound by extending that integral to the entire simplex. Enlarge the common upper bound to a rational number once if necessary. The signed lower and upper bounds then hold up to an arbitrarily small multiplicative error $1+\epsilon$. The signed first layer tends to $-1$.

For projections, pull back a grid test of norm at most one at level $\beta$ by multinomial expectation before discarding. Off the larger visible region $V_r(\alpha)$ the cost is exponentially small in $n$, as is discarding small counts. Inside that region this pullback is a finite combination of monomials in the marked coordinates and their residual mass, restricted to the region. At fixed $n$ all coefficients are bounded independently of the test. Here are details for the moment estimate. The terms to integrate on $`\sum y_i \lt  \alpha`$ are fixed multiples of

<p align="center"><img src="equations/043.svg" alt="\prod_{i=1}^r y_i^{a_i}\left(1-\sum_i y_i\right)^{n-\sum_i a_i}, \qquad a_i\ge0,\quad \sum_i a_i\le n."></p>

Each factor lies in $[0,1]$, with a zero exponent denoting the constant one. Express each factor as the integral over $`0 \lt  t \lt  1`$ of the indicator that it exceeds $t$, using a separate variable for each factor. For fixed marked primes these comparisons, including the bound on $\sum y_i$, all give intervals in $\log m$ because $y_i=\log p_i/\log m$. The estimate of §2.1 holds uniformly for their intersection. Integrating it proves convergence to zero of all the required signed moments.

Choose $n$ large enough for the two tails together to cost at most $1/(4n)$, using the uniform bound on total variation from §2.2. Then take $Y$ large enough for all visible moment terms together to cost at most $1/(4n)$ per row, for the atom bounds with error factor $1+\epsilon$ to hold and for the first signed mass to be within $\epsilon$ of $-1$. Divide all signed masses by $1+\epsilon$ and restore the first layer to $-1$. The repair then costs at most $2\epsilon$ in the empty projection and nothing in the nonempty visible projections. Taking $\epsilon=1/(4n)$ gives (7) at $\beta$ for all sufficiently large $n$. Appendix A.1 now yields the continuum conclusion.

### A.3. A finite family for the quantitative obstruction

The same sampling argument above the cutoff explains why a lower bound of the form (20) is the only further arithmetic estimate needed once the construction in §§5–6 is available. We give details since the construction uses a prescribed value on the first layer.

Choose $`\Theta_K \lt  \beta \lt  \alpha \lt  \theta`$ and $`0 \lt  \eta \lt  1/K`$ with $`\alpha+K\eta \lt  \theta`$. Restrict to $`m \gt  \sqrt Y`$ and let $R_{\ast}$ count the prime partners there. By (20), $R_{\ast}\gg H(N)$ on the same good set, since at most $\lceil\sqrt Y\rceil$ pairs have been lost. Normalize all counts by $R_{\ast}$. In the positive reference counts retain only squarefree integers with all shape coordinates at least $\eta$.

At degree $n$ and length $`j \gt  1`$, let $B$ be the permutation average of the multinomial probability of an ordered count $k$ with positive entries. Its integral over the whole layer is $v_{j,n}(k)$ by (6) and the beta integral. For some $`0 \lt  b\le\eta`$ the integral $I$ over $\min x_i\ge b$ is positive, since these integrals increase to the full one. Use the profile equal to $-1$ on primes, $B/I$ on the core of layer $j$ cut out by $b$, and zero otherwise. Its empty marginal vanishes. At levels at most $b/2$ no nonempty marked projection is visible on the support. This fixed profile meets the regularity requirements of the construction, with constants allowed to depend on the test. Apply the ordinary interval row at $d=1$ to the chosen tail. Positivity and $I\le v_{j,n}(k)$ show that the normalized positive test sum on the original $\eta$ core is at most
$(1+1/(4n))v_{j,n}(k)$
on the typical set. Indeed the row estimate compares the sum of $B/I$ on the larger $b$ core with $R_{\ast}$, up to $O(Y/X^3)=o(R_{\ast})$. Symmetric averaging of $B$ implements exactly the empirical ordering convention. For $j=1$ the sum is exactly one. First apply this estimate with all counts one, one test for each length at its own degree. These polynomials are at least $\eta^K$ on their respective cores. This bounds the total positive mass independently of the later choice of $n$.

Fix a positive rational grid cutoff below $\eta$ and a rational upper bound larger than the allowed change. At $\beta$ all sufficiently large denominators fail (7) with these fixed parameters. Choose one such $n$ large enough that the two sampling tails, for the support gap and the visibility gap $\alpha-\beta$, together cost at most $1/(4n)$ using the preceding total mass bound. Now impose the preceding positive estimates for every retained atom at that fixed degree, a finite family. In each projection, use the signed moments from Appendix A.2 at level $\alpha$, including their multinomial coefficients. If their sum of absolute values is at most $1/(4n)$ in each row, sampling gives row error at most $1/(2n)$ uniformly over all bounded tests of norm at most one. Divide by $1+1/(4n)$ and restore the prime mass. The repair costs at most $1/(4n)$ since we started with exact prime mass. This produces a feasible grid, a contradiction.

By §2.1 the moment bound would follow from $D_\theta^0\le cH(N)$ for sufficiently small fixed $c$ and large $Y$. Indeed the constants in the finite summations now depend on a fixed degree, $H(N)/R_{\ast}$ is bounded, and repeats on $`m \gt  \sqrt Y`$ cost $O_{K,C}(Y^{1-\eta/2})$ before normalization by summing over prime square divisors. Choose $c$ before asking for exceptional-set exponent $J$. Only the positive tests just specified and (20) require exceptional sets. This gives (9) using upper estimates alone for the positive shape tests.

### A.4. Obtaining (20) from a rough two-factor bound

Here is a short alternative to §7.1. It suffices that for some fixed $`0 \lt  \eta \lt  1/2`$ every sufficiently large even $N$ has $\gg H(N)$ representations with prime source and partner either prime or a product of two distinct primes, both factors at least $N^\eta$. One fixed proportional window suffices. For instance, any of the positive bounds in the [companion paper on Chen representations](../002-chen-windows/Manuscript.md) implies this hypothesis.

If $\eta\ge1/4$, take $F_1=-1$ and

<p align="center"><img src="equations/044.svg" alt="F_2(x)=4x_1x_2\,1_{\min x_i\ge1/4}."></p>

The second-layer integral is $2\int_{1/4}^{3/4}dt=1$. The empty marginal therefore vanishes, and no nonempty projection is visible below $1/4$. For any fixed $`0 \lt  \eta \lt  1/2`$ the same construction works with cutoff $\eta$ and coefficient $2/(1-2\eta)$ in place of $4$. In either case the function is uniformly positive on the retained two-factor partners, since $N-p\le N$. Apply the first ordinary interval row of the construction at length two to the full interval. On the typical set, if $U$ counts those two-factor partners, then $c_\eta U\le R(N)+O(Y/X^3)$ for some $`c_\eta \gt  0`$. The assumed lower bound for $R(N)+U$ now implies (20), since $H(N)\gg Y/X^2$.

In the calibrated-test formulation it suffices to use the counts $(1,1)$ and any smaller positive cutoff for which the normalizing integral is positive. Here the lower constant in (20) can depend on the fixed rough two-factor hypothesis and remains independent of $J$. This argument always invokes the length-two transfer, including when the final obstruction concerns $K=1$. The proof in §7.1 remains independent of the companion paper.

## Appendix B. A positive proportion with weaker inputs

There is a version of the obstruction that uses the ordinary prime number theorem and an elementary upper sieve. Fix $K,C$ as in Theorem 2 and a level $`\theta \lt  1`$ above the continuum cutoff $\sup\mathcal C_K$, defined independently of Theorem 1. For some $`c,\rho \gt  0`$ and every sufficiently large $Y$, at least $\rho Y$ even targets in $[Y,2Y)$ satisfy (9) for **every** admissible assignment. This argument does not need a lower bound for the number of prime pairs at individual targets.

First, the use of the prime number theorem in Lemma 4 can be reduced to its usual asymptotic. Over the indicated power range the replacement error in one variable is $o(Y/(U\log Y))$, uniformly in the other variables. Indeed the prefix error up to any endpoint in the range is $o(t/\log t)$ there, and the test has bounded variation. The reciprocal sums over the remaining primes are $O_\eta(1)$ by partial summation over $[Y^{\eta/2},bY]$. The same bound holds for the corresponding integrals.

Let $E_\delta$ consist of the even targets in the dyadic interval where all assignments have $`D_\theta^0 \gt  \delta Y/X^2`$. For $W$ as in §2.2 put

<p align="center"><img src="equations/045.svg" alt="B_Y(N)=\#\{p,m\in W\text{ both prime}:p+m=N\},"></p>

counting ordered pairs. We claim that some fixed $`\delta \gt  0`$ satisfies

<p align="center"><img src="equations/046.svg" alt="\sum_{N\in E_\delta}B_Y(N)\ge\delta Y^2/X^2"></p>

for all large $Y$. Otherwise take $\delta\downarrow0$ and corresponding counterexamples with $Y\to\infty$. On the even targets outside $E_\delta$ choose assignments attaining error at most $\delta Y/X^2$. Apply §2 with the same two windows at an intermediate level between the continuum cutoff and $\theta$. Keep **all** positive reference pairs on every layer. On $E_\delta$ set the change to zero except on the prime layer, where it is $-1$. Thus both order bounds and the first-layer identity in Lemma 3 hold. The marked box sums on the complement of $E_\delta$ tend to zero after normalization by §2.1. Their bound is $O_{K,C}(\delta+X^2Y^{-\eta/2})$, using a fixed cutoff $\eta$ small enough for that intermediate level. On $E_\delta$ only the empty projection can be visible, and its normalized contribution is $O(\delta)$ by the counterexample assumption. Lemma 3 gives feasibility above the continuum cutoff, proving the claim.

Write $`S(N)=\prod_{p\mid N,\ p \gt  2}(1+1/(p-2))`$. We use the bounds

<p align="center"><img src="equations/047.svg" alt="B_Y(N)\ll S(N)Y/X^2,\qquad \sum_{1\le n\le 2Y} S(n)^2\ll Y."></p>

For the second, bound each squared factor by $1+9/p$, expand over squarefree divisors and count multiples. This costs at most $2Y\prod_p(1+9/p^2)$.

For the first bound, here is the elementary Selberg argument. Let $z=N^{1/20}$. For squarefree $d\le z$ put

<p align="center"><img src="equations/048.svg" alt="\begin{gathered} \omega(p)=\#\{0,N\bmod p\},\qquad g(d)=\prod_{p\mid d}\frac{\omega(p)}p,\\ h(d)=\prod_{p\mid d}\frac{\omega(p)}{p-\omega(p)},\qquad G=\sum_{d\le z}^{\mathrm{sf}}h(d). \end{gathered}"></p>

The denominators are positive for even $N$. Extend the products to all squarefree arguments. Set $\lambda_d=0$ outside these indices. Choose real $\lambda_d$ on them by the triangular equations for squarefree $r\le z$

<p align="center"><img src="equations/049.svg" alt="\sum_{\substack{d\le z\\r\mid d}}^{\mathrm{sf}}\lambda_d g(d) =\mu(r)h(r)/G."></p>

Möbius inversion gives

<p align="center"><img src="equations/050.svg" alt="\lambda_d g(d)=\frac{1}{G}\sum_{\substack{r\le z\\d\mid r}}^{\mathrm{sf}} \mu(r/d)\mu(r)h(r)."></p>

Thus $\lambda_1=1$ and $|\lambda_d|\le 1/g(d)\le d$. Each counted pair has both primes above $z$, so it contributes one to
$`\sum_{a=1}^{N-1}(\sum_{d\mid a(N-a)}\lambda_d)^2`$.
Expanding and counting residue classes gives

<p align="center"><img src="equations/051.svg" alt="B_Y(N)\le N\sum_{d,e}\lambda_d\lambda_e g([d,e])+O(z^6)=N/G+O(z^6)."></p>

Indeed $[d,e]$ denotes the least common multiple. The Chinese remainder theorem gives the displayed density and the discrepancy for one pair of divisors is at most the number of allowed classes, at most $de$. Summing with $`|\lambda_d\lambda_e|\le de`$ costs $O(z^6)$. The main quadratic form diagonalizes by
$g([d,e])=g(d)g(e)\sum_{r\mid(d,e)}1/h(r)$,
so the defining equations give exactly $1/G$.

For the denominator, define a nonnegative multiplicative function $k$ by
$k(p)=(2-\omega(p))/p$ and $k(p^a)=(a+1)/p^a$ for $a\ge2$.
Extend $h$ by zero off squarefree numbers. Prime by prime, the Dirichlet convolution $`(h*k)(m)`$ dominates $\tau(m)/m$. Hence

<p align="center"><img src="equations/052.svg" alt="\left(\sum_{u\le\sqrt z}1/u\right)^2 \le \sum_{m\le z}\tau(m)/m \le G\prod_{p\le z}\big(1+k(p)+O(p^{-2})\big) \ll G S(N)."></p>

Here the higher prime powers cost $O(p^{-2})$ uniformly. The linear term vanishes off the divisors of $N$ and the prime two costs a bounded factor. This proves the first bound.

Finally $S(N)\le S(N)^2/T$ when $`S(N) \gt  T`$, so those targets cost $O(Y^2/(TX^2))$ ordered pairs by the two bounds. Choose $T$ large enough to leave at least half the claimed pair mass. Each remaining target contributes $O(TY/X^2)$ pairs and has $H(N)\ll TY/X^2$. There must be $\gg Y$ such targets in $E_\delta$, and the defining loss on each is at least a fixed positive multiple of $H(N)$ with strict inequality after decreasing the constant. This proves the positive-proportion assertion.

## References

- [A] W. Aquila, [*Hooley's twisted cancellation below level 4/15 does not force primes*](https://hexagonmath.org/2611.00798v1), Hexagon 2611.00798v1, 2026. See [§9, Proposition 9.2](https://hexagonmath.org/pdf/2611.00798v1#page=39) for the reflected example.
- [D] H. Davenport, [*Multiplicative Number Theory*](https://link.springer.com/book/9780387950976), third edition, revised by H. L. Montgomery, Graduate Texts in Mathematics 74, Springer, 2000. See §22 for the prime number theorem in arithmetic progressions.
- [FM] K. Ford and J. Maynard, [*On the theory of prime producing sieves*](https://arxiv.org/abs/2407.14368v1), arXiv 2407.14368v1, 2024. See [§6, Theorem 6.4](https://arxiv.org/pdf/2407.14368v1#page=29).
- [V] R. C. Vaughan, [*The Hardy–Littlewood Method*](https://doi.org/10.1017/CBO9780511470929), second edition, Cambridge Tracts in Mathematics 125, Cambridge University Press, 1997. See Chapter 3 for the prime exponential sum estimate and the circle method for additive problems with primes.

## Human and AI Contributions

ZougeKanade initiated and directed the project, chose its scope and decided to release the paper. AI agents working in OpenAI Codex developed mathematical arguments, compared sources, drafted and revised the text, wrote code and carried out internal checks. Gemini Hydrogen read an earlier draft and had access to the project's own assessments. This manuscript has not undergone human peer review.

Earlier project discussions presented the [three- and four-layer cases](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8238#discussioncomment-20165160) and a [summary for general fixed layers](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8238#discussioncomment-20165622). We make no claim of priority.

The proofs use the classical inputs specified above and standard analysis and probability. The Python example checks one finite assignment. This edition contains no Lean development. For the scope of the partial formal work and the checks accompanying this revision see [Evidence and scope](Evidence.md).
