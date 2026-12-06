# A roughness exponent of 0.27 in Chen’s theorem for fixed proportional intervals

[Full PDF](Manuscript.pdf) · [LaTeX source](Manuscript.tex) · [Display equations](displays.tex) · [Paper and supporting files](README.md)

**Author**  ZougeKanade

**Project**  Zouge Mathematics (project name only, no institutional affiliation implied)

**AI research contributors**  OpenAI Codex

**External AI reading of an earlier draft**  Gemini Hydrogen

Preprint · Revision 1 · 6 December 2026

Codex assisted with the mathematics, writing, computation and partial formalization. This manuscript has not undergone human peer review. There is no complete Lean proof. See the [evidence and verification record](Evidence.md).

## Abstract

Let $`0\lt A\lt B\lt 1`$ be fixed. For every sufficiently large even $N$ we count primes $`p\lt N`$ for which $`AN\lt N-p\le BN`$ and the complement is a prime or a product of two distinct primes, with every prime factor larger than $N^{0.27}$. We obtain a lower bound of $0.00064(B-A)\mathfrak S(N)N/\log^2 N$, with the full Goldbach singular series. At exponents $0.2695$ and $0.267$ the respective coefficients are $0.0092$ and $0.052$. The argument combines a three-step lower estimate at the fourth root with an upper estimate on product boxes obtained by switching the sieve and marking up to two primes. The distribution estimates correspond to Propositions 3.2 and 5.2 of Lichtman [L]. The appendices also derive the instances used here from classical and spectral estimates. The numerical comparisons use rational enclosures.

## 1. Statement and reduction

Put $X=\log N$ and

<p align="center"><img src="equations/001.svg" alt="C_2=\prod_{r&gt;2}\left(1-\frac1{(r-1)^2}\right),\qquad H=2C_2\prod_{\substack{r\mid N\\r&gt;2}}\frac{r-1}{r-2}\,\frac N{X^2}, \qquad W=(B-A)H ."></p>

Products indexed by $r$ here run over primes. The Euler product converges to a positive number by comparison with the inverse squares. Write $\mathfrak S(N)=HX^2/N$.

**Theorem 1.** Fix $`0\lt A\lt B\lt 1`$. For each row of the table, every sufficiently large even integer $N$ admits at least $cW$ primes $`p\lt N`$ with $m=N-p\in(AN,BN]$, where $m$ is either prime or the product of two distinct primes and in both cases every prime divisor of $m$ exceeds $N^\beta$.

| $\beta$ | $c$ |
|---:|---:|
| $0.267$ | $0.052$ |
| $0.2695$ | $0.0092$ |
| $0.27$ | $0.00064$ |

All terminating decimals denote exact rational numbers. The threshold for $N$ may depend on the window. We make no assertion for shrinking windows. The two-prime alternative could account for the entire lower bound.

Chen's theorem [C] supplies the original prime plus almost-prime setting. Ratliff [R] studies a lower cutoff on the prime factors, obtaining an exponent near $0.26653256$ in the unrestricted problem. Daniel [D, Theorem 1.1 and Remark 6.1] treats the central window, uses product boxes and discusses improving the cost of the three-prime region. In that window $A=1/4,B=1/2$, Daniel's normalization is asymptotic to $W$. Our first row can therefore be compared with the coefficient $0.008$ there. We use the larger cutoff based on $N$.

Our starting point is the variable distribution level in [L] and its use in [R]. Multiple marked primes in switching estimates also occur in Wang, Zhu and Song [W]. Here we stop the direct sieve at the fourth root. We arrange its moduli by a short initial segment of their ordered prime factors. On the switched side the product box determines the source variable, and the next one or two marked sieve primes can change the assignment of the modulus factors. We give the assignments explicitly. This avoids invoking [L, Proposition 6.1] or the numerical upper bound of [W, Proposition 4.1].

Let $S$ count the source primes in the window for which $`P^-(m)\gt N^{1/4}`$, with $P^-(1)=\infty$. Let $T_3$ count those with three distinct prime factors and $T_2(\beta)$ those with two distinct factors and smaller factor at most $N^\beta$. In both definitions impose the fourth-root cutoff. Since four such factors would have product greater than $N$, the required count is at least

<p align="center"><img src="equations/002.svg" alt="S-T_3-T_2(\beta)-O(1+N^{3/4}). \tag{1}"></p>

Indeed, the number of possible complements divisible by a square $r^2$ with $`r\gt N^{1/4}`$ is bounded by $`N\sum_{n\gt N^{1/4}}n^{-2}`$. For large $N$, every prime complement in the window exceeds $N^\beta$.

We prove

<p align="center"><img src="equations/003.svg" alt="\liminf S/W\ge 0.85213539 \quad\text{and}\quad \limsup (T_3+T_2(\beta))/W\le U_\beta, \tag{2}"></p>

along **all** even integers, where $U_\beta$, in table order, is
$0.79974512529639,\ 0.84289091701413,\ 0.85148692955823$.
Subtracting these three upper bounds from the displayed lower bound gives respectively $0.05239026470361$, $0.00924447298587$ and $0.00064846044177$. Since $N^{3/4}=o(W)$ for a fixed window, the strict gaps give Theorem 1. Sections 2–4 establish the sieve rules used below. Sections 5–6 give the direct and switched estimates. Section 7 certifies the constants.

## 2. Distribution estimates and conventions

Use $x\asymp N$, $n\sim U$ for a dyadic interval, $\tau=7/32$ for the spectral parameter, and $z_0=x^{1/(\log\log x)^3}$. In sums over positive integers the unit is allowed as a singleton dyadic block. For $(q,N)=1$ write

<p align="center"><img src="equations/004.svg" alt="E_q(n)={\bf1}_{n\equiv N\bmod q}-{\bf1}_{(n,q)=1}/\varphi(q)."></p>

All savings described as arbitrary logarithmic savings mean $O_J(x/(\log x)^J)$ for every fixed $J$, with constants allowed to depend on fixed parameters. We specify the two distribution estimates because both the shift and the placement of absolute values matter.

**Convolutions.** The [dispersion appendix](MovingShift.md) derives the form of [L, Proposition 5.2] used here from [L, Theorem 1.8] and the classical large sieve. Here $N\asymp x$, so the [comparable-shift appendix](ComparableShift.md) also gives a route from the ordinary spectral large sieve and good Hecke operators. For the general distribution lemma we allow $`0\lt N\lt x^{1+\epsilon}`$. For $UV\asymp x$, write

<p align="center"><img src="equations/005.svg" alt="\Delta(q)=\sum_{n\sim U,\ m\sim V}\alpha_n\beta_m E_q(nm)."></p>

The coefficients have modulus at most one. The first sequence is supported on $`P^-(n)\gt z_0`$ and satisfies the Siegel–Walfisz condition of [L, (2.2)], including the additional coprimality restriction. Explicitly, uniformly in positive $d,q$ and reduced residues $a\bmod q$, we require

<p align="center"><img src="equations/006.svg" alt="\left|\sum_{\substack{n\sim U\\(n,d)=1}}\alpha_n \left({\bf1}_{n\equiv a\bmod q} -\frac{{\bf1}_{(n,q)=1}}{\varphi(q)}\right)\right| \ll_J \frac{U\,\tau_0(d)^{C}}{(\log U)^J}"></p>

for each $`J\gt 1`$, with $\tau_0$ the divisor count and a fixed exponent $C$. We use uniform constants for the family of sequences at hand. If

<p align="center"><img src="equations/007.svg" alt="Q_1&lt;Ux^{-\epsilon},\quad U^2Q_2Q_3^2&lt;x^{1-8\epsilon},"></p>

<p align="center"><img src="equations/008.svg" alt="N^\tau UQ_1Q_2^5Q_3^2&lt;x^{2-15\epsilon},\qquad (UQ_3/Q_2)^{2\tau}UQ_1Q_2^5Q_3^2&lt;x^{2-15\epsilon}, \tag{3}"></p>

then $`\sum_{q_i\sim Q_i}\gamma_1(q_1)\gamma_2(q_2)\gamma_3(q_3)\Delta(q_1q_2q_3)`$ has arbitrary logarithmic savings for independent coefficients of modulus at most one supported on $(q_i,N)=1$.

**Two long free variables.** We also use [L, Proposition 3.2]. The [two-variable appendix](FreeVariables.md) derives the required instance directly from the complete Weil bound. For $`U_1,U_2\gt x^{3\epsilon}`$, $`U_1U_2V\asymp x`$, take two unweighted dyadic variables $n_i\sim U_i$ with $`P^-(n_i)\gt z_0`$, and a third $m\sim V$ with a fixed divisor-power bound on its coefficient. Restrict $`mn_1n_2`$ to an interval in $[x,2x]$. Sum the weighted $`E_q(mn_1n_2)`$ over these variables. The sum of the **absolute values** over $q\sim Q$, $(q,N)=1$, has arbitrary logarithmic savings for $Q\le (x/V)^{2/3-3\epsilon}$. One may insert $\log n_1$.

We take the exponent $7/32$ in the convention of [L]. If the admissible spectral parameter is smaller, this substitution is immediate for $`UQ_3/Q_2\ge1`$. Otherwise the constraint involving that ratio follows from the shift constraint, since $N\ge1$ and the spectral parameter is nonnegative. In (3) let $s,a,b,c$ be the exponents of $`U,Q_1,Q_2,Q_3`$, respectively. The limiting constraints are

<p align="center"><img src="equations/009.svg" alt="a\le s,\quad 2s+b+2c\le1,\quad \tau+s+a+5b+2c\le2,\quad (1+2\tau)s+a+(5-2\tau)b+(2+2\tau)c\le2 . \tag{4}"></p>

We always leave a fixed margin before invoking (3), and then take $\epsilon$ sufficiently small. Since the coefficients of $a,b,c$ in the last three expressions are positive wherever present, dyadic subdivision below assigned upper bounds is harmless. Replacing $\log_x$ by $\log_N$ costs $O(1/X)$ in bounded exponent ranges.

### 2.1. Reduction of prime discrepancy to (3)

We detail the reduction needed for the direct sieve. Suppose the moduli are at most $x^{0.60}$, coprime to $N$, with bounded total coefficient at each modulus. For every $U\in[x^{2\delta},x^{1/3+\delta/4}]$, suppose the modulus coefficients admit the separation described in Section 3.3 into three columns satisfying (3), allowing a fixed power of $\log x$ in the sum of coefficient norms. Here and below $`\delta\gt 0`$ is sufficiently small. Then the weighted sum over moduli of

<p align="center"><img src="equations/010.svg" alt="\sum_{p\in I} E_q(p)"></p>

has arbitrary logarithmic savings on every subinterval $I$ of the source window inside $[x,2x]$. A bounded number of dyadic intervals covers the window.

To prove this reduction, first work with the von Mangoldt weight. Restrict the argument to integers free of prime divisors up to $z_0$. This leaves the primes unchanged. Prime powers of exponent at least two cost $x^{1/2+o(1)}$ in total, since a nonzero difference from $N$ has $x^{o(1)}$ divisors and $\sum_{q\le x}1/\varphi(q)\ll\log x$. The window stays strictly below $N$. Partial summation will remove the logarithmic weight.

Use the order-three Heath–Brown identity with the Möbius variables cut off at $(2x)^{1/3}$. More explicitly, for $n\le2x$ sum over $1\le j\le3$ with coefficient $(-1)^{j-1}\binom3j$ the convolutions of $j$ truncated Möbius factors, one logarithm and $j-1$ constant-one factors. This identity follows by expanding the third convolution power of the difference between the unit mass at 1 and the convolution of the truncated Möbius function with the constant-one function. The cube vanishes up to $2x$. Convolve with $\Lambda$ and use $`1*\Lambda=\log`$, where $1$ denotes the constant sequence. Impose roughness on every variable. Split the variables into dyadic intervals.

If a variable has length $U$ in the indicated intermediate range, take it as the first variable of (3). The product of the others gives the second variable, which we also split into dyadic intervals. The required first coefficients, restricted to any subinterval and divided by a logarithm if needed, are bounded and have the required Siegel–Walfisz property. We include some details to account for the roughness and extra coprimality restrictions.

The [small-modulus appendix](SmallModuli.md) proves the stated condition from the classical von Mangoldt Siegel–Walfisz theorem, uniformly for *every* real roughness threshold. It incorporates roughness and the auxiliary coprimality condition in the character before applying the logarithmic derivative. This handles the constant and Möbius coefficients simultaneously. Partial summation inserts the logarithm. A further dyadic test on the zero extension either misses the support or meets it at a comparable scale.

The combined second coefficient is bounded by a logarithm times the sixfold divisor function $\tau_6$. Discard values with $`\tau_6\gt X^C`$, for $C$ sufficiently large, before separating the modulus. To verify the error, sum first over the product $n$ of all variables. The congruence cost per representation is bounded by the divisor count of $N-n$, and the average term costs $O(X)$. Since the offending divisor count is at most $\tau_6(n)$, insert $\tau_6(n)/X^C$ and use Cauchy–Schwarz with the standard fixed divisor moments. This gives arbitrary savings. Divide the retained coefficients by the requisite powers of $X$.

Subdivide the two variable ranges into multiplicative intervals of ratio $1+X^{-D}$ to enforce the product interval. Discard rectangles meeting its boundary, estimating the loss on the original restricted sum before separating moduli. Their products lie in strips of total length $O(xX^{-D})$. The same divisor moments, with Cauchy–Schwarz against the strip indicator, suffice for large $D$. There are only a fixed power of $X$ rectangles. Apply (3) to each separated sum, choosing its saving after these losses are fixed.

If no intermediate variable exists, all Möbius variables are short. At most two free variables can exceed $x^{1/3+\delta/4}$, and at least one does. With only one, its length $L\gg x^{1-10\delta}$ permits elementary sieving in each unit class. Indeed the other variables either make both terms zero or select a single unit class. Use the tagged truncation in the [appendix](FreeVariables.md) on this one variable, omitting primes dividing $q$. Each selected divisor $d$ is coprime to $q$. In an interval of real length $H\le L$, the count of its multiples in a specified unit class is $H/(qd)+O(1)$. Thus the truncated main term is independent of the class and cancels against the average. The total rounding error is $x^{o(1)}$. By the same factorial bound, the omitted terms cost $O_D(L/(q\log^D x))+x^{o(1)}$ per class for any fixed $D$. This is uniform in $H$. Partial summation handles a logarithm. Sum over the short variables and moduli. With two long variables, the remaining product has scale $V\ll x^{8\delta}$, so the second estimate above applies even at $Q=x^{0.60}$. This proves the reduction.

## 3. A sieve rule with a bounded number of large prime variables

Sieve only by primes $r\nmid N$, using the density $g(r)=1/(r-1)$, extended multiplicatively to squarefree integers. In the direct count a prime dividing both $m$ and $N$ would equal $p$, which is beyond the sieve limits for large $N$. In switched upper bounds omission of primes dividing $N$ is harmless. Mertens' theorem gives, uniformly on compact positive exponent intervals,

<p align="center"><img src="equations/011.svg" alt="V(y):=\prod_{\substack{r&lt;N^y\\r\nmid N}}(1-g(r)) =(1+o(1))\frac{e^{-\gamma}\mathfrak S(N)}{yX}. \tag{5}"></p>

Here the omitted factor at 2 gives the factor 2 in the series. The correction for primes dividing $N$ above the cutoff is $1+o(1)$, since there are $O(1/y)$ of them. A strict or weak endpoint in (5) has the same limit.

A *mark* is a specified prime divisor of the integer being sifted. We always sum over marks. They occur in strictly decreasing order, and subsequent sifting is by smaller primes. Equal prime divisors do not generate repeated marks. Write $`S_{r_1\ldots r_j}(y)`$ for the resulting count with no sieve prime below $N^y$. In a Buchstab difference we partition by the **least** prime newly excluded. Thus a mark selected from a half-open interval is followed by a strict cutoff at that very prime. At a fixed outer cutoff include its endpoint when required by (1). This convention gives exact identities also for nonsquarefree integers.

### 3.1. Main terms

Use the dimension-one sieve functions of the linear sieve (see [FI]) $F,f$, normalized by

<p align="center"><img src="equations/012.svg" alt="sF(s)=2e^\gamma\quad(1\le s\le3),\qquad sf(s)=0\quad(1\le s\le2)."></p>

Above the respective initial intervals the derivatives of these products are $f(s-1)$ and $F(s-1)$. We use the classical inequalities $f\le1\le F$, with $f$ nondecreasing and $F$ nonincreasing.

For completeness put $U=e^{-\gamma}F$, $V=e^{-\gamma}f$.
Successive unit intervals determine both functions by integration.
In this paragraph write $d=U-V$ and $g(s)=sd(s)$. We have $g=2$ on $[1,2]$ and
$g'(s)=-d(s-1)$ for $`s\gt 2`$. Hence

<p align="center"><img src="equations/013.svg" alt="(s-1)g(s)=\int_{s-1}^s g(t)\,dt\qquad(s\ge2),"></p>

by differentiation and the initial value. This excludes a first zero,
so $`0\lt d(s)\le2/s`$. Write $A=U(s)-V(s-1)$, $B=U(s-1)-V(s)$.
Both start positive at 2, and $sU'=-A$, $sV'=B$ beyond 2.
At a putative first zero, monotonicity up to that point gives
$`|A-B|\le d(s-1)-d(s)\lt d(s-1)+d(s)=A+B`$, a contradiction.
It follows that $U$ decreases and $V$ increases to a common limit $c$,
allowing constant initial pieces.

Put $\omega=(U+V)/2$ on $[1,\infty)$ and zero below 1. Then
$(s\omega(s))'=\omega(s-1)$ off the breakpoints and $\omega(1)=1$.
For $`x\gt 0`$, integrate by parts in
$`L(x)=\int_1^\infty e^{-xs}\omega(s)\,ds`$. Boundedness justifies
differentiation, giving $-xL'(x)=e^{-x}(1+L(x))$. As $L$ vanishes
at infinity,
$`\log(1+L(x))=\int_x^\infty e^{-t}\,dt/t`$.
Adding $\log x$ and integrating by parts shows that the right side
with this addition tends to $\Gamma'(1)=-\gamma$ at zero. Finally
$xL(x)\to c$ by dominated convergence after $t=xs$.
Thus $c=e^{-\gamma}$, giving the stated bounds.

For remaining level exponent $D$ and cutoff exponent $y$, put

<p align="center"><img src="equations/014.svg" alt="B_+(D,y)=e^{-\gamma}F(D/y)/y,\quad B_-(D,y)=e^{-\gamma}f(D/y)/y."></p>

The derivative used throughout is

<p align="center"><img src="equations/015.svg" alt="\frac{\partial}{\partial y}B_\pm(D,y) =-B_\mp(D-y,y)/y, \tag{6}"></p>

valid for $D/y\ge3$ on the upper side and $D/y\ge2$ on the lower side, with one-sided interpretation at the endpoints.

Here is the rule. If the unsieved mass is $M$, the expected density for each squarefree imposed divisor is $g$, and the weighted remainders are negligible, the upper or lower main bound is

<p align="center"><img src="equations/016.svg" alt="\frac{M\mathfrak S(N)}X \int B_\pm(T-\textstyle\sum t_i,y) \prod_i\frac{dt_i}{t_i}. \tag{7}"></p>

Here $t_i=\log r_i/X$, $T$ is the total level exponent available in that part of the sum, and the integral is over the allowed marked exponents. With no marks it denotes evaluation. Use the upper rule for $D=T-\sum t_i\ge y$ and the lower for $D\ge2y$, first with slack. At a lower boundary one can use zero. The actual uses of a positive upper term have room above $D=y$, or follow by a limit from the interior as specified below. The meaning of (7) is an asymptotic one-sided bound, with any prescribed positive additive error in the coefficient. We prove the rule and describe exactly which remainders have to be estimated.

### 3.2. Separating the small primes

Partition the exponent domain into sufficiently fine fixed cells. Take the least level in each cell and the largest sum of marked exponents there. Reserve $100\delta$ in the difference for all small losses. All cell widths can be taken much smaller than $\delta$. Equivalently, one may use the actual piecewise affine level less the actual sum and the same fixed margin, provided the allocation inequalities hold throughout each retained box. Cut first at changes of formula. On a sufficiently narrow box the variation is smaller than the reserved slack. Fixed rational slopes allow denominators to be cleared in the separation argument below, increasing the fixed coding exponent there as needed. Where a linear boundary is cut, subdivide along it or use the more conservative admissible rule. The domains are piecewise linear with bounded integrands away from zero. Their boundaries of measure zero contribute arbitrarily little to the limiting main terms.

Choose $`0\lt \kappa\ll\delta^2`$. For primes up to $N^\nu$ we need lower and upper divisor sums at level $N^\kappa$.

Here are explicit preliminary weights. Split the primes into blocks
$`N^{z_j/2}\lt r\le N^{z_j}`$, where $z_j=2^{-j}\nu$, omitting divisors of $N$.
The block products $\prod(1-g(r))$ are bounded below by an absolute $`v\gt 0`$.
Indeed $g(r)\le1/2$ and $g(r)\le 2/r$. The reciprocal sums on
$(b,b^2]$ are bounded by Mertens' theorem for $b\ge2$, and trivially for
$`1\lt b\lt 2`$. Only finitely many blocks are nonempty.

In block $j$ let $`U_j,L_j`$ be the Bonferroni sums through orders
$2(k+j)$ and $2(k+j)+1$, respectively. Set

<p align="center"><img src="equations/017.svg" alt="S^+=\prod_j U_j,\qquad S^-=S^+-\sum_j (U_j-L_j)\prod_{i\ne j}U_i."></p>

These bracket the desired indicator by telescoping, since each upper
sum dominates a nonnegative indicator. They also bracket its model
mean, by expectation for independent Bernoulli divisibility tests.
In each subtracted product the distinguished block contributes its extra, odd order with an overall minus sign. The other blocks retain their alternating coefficients. Thus each nonzero coefficient is the Möbius coefficient
and every modulus has exponent at most
$`\sum_j(2k+2j+1)z_j=(4k+6)\nu`$.

The model mean of $`U_j-L_j`$ is at most
$2^{-2(k+j)-1}\prod_r(1+2g(r))$ over this block, by expanding the
product. The product is at most $v^{-2}$, since
$(1+2g)(1-g)^2\le1$. Divide by the mean of $U_j$, at least $v$.
Adding over $j$ bounds the combined gap relative to the upper mean by
$(4/3)2^{-2k-1}v^{-3}$. Hence both means approximate the product to
any prescribed relative accuracy. Choose $k$ first and then take
$`(4k+6)\nu\lt \kappa`$.

For primes above $N^\nu$ use the ordinary Rosser divisor sums $R^+,R^-$. At remaining level $N^D$, take the Möbius coefficient on decreasing strings $`p_1\gt \cdots\gt p_j`$ satisfying

<p align="center"><img src="equations/018.svg" alt="p_1\cdots p_{i-1}p_i^3&lt;N^D"></p>

at odd positions $i$ for the upper weight and even positions for the lower. The empty string contributes 1. For the lower weight use this only when $D\ge2y$. The pointwise bounds follow by grouping nonempty strings by their first prime. The upper recurrence subtracts lower bounds only for eligible first primes, and the lower recurrence subtracts all the upper bounds. Compare with the exact least-prime recursion. The combined upper and lower sums are respectively

<p align="center"><img src="equations/019.svg" alt="R^+ S^+,\qquad R^- S^+ + R^+ S^- - R^+ S^+."></p>

These inequalities follow by expanding the product of the two nonnegative upper errors. In particular we need the support of the upper large-prime weight even in lower estimates.

For clarity, the large-prime model means have the requisite bounds even with the initial primes removed. Replace every divisor coefficient's divisibility test by its density. Call the resulting means $M_\pm(D,y)$. Uniformly on the indicated compact ranges,

<p align="center"><img src="equations/020.svg" alt="M_+\le \nu F(D/y)/y+o(1),\qquad M_-\ge \nu f(D/y)/y-o(1)."></p>

At $y=\nu$ both means are 1. The upper mean and its comparison function are constant above $D/3$.

In the remaining ranges the exact first-prime recursion is

<p align="center"><img src="equations/021.svg" alt="M_\pm(D,y)=1-\sum_{N^\nu&lt;r&lt;N^y,\ r\nmid N} g(r) M_\mp(D-t,t),\qquad t=\log_N r ."></p>

Each recursive call is in the required range for the opposite sign. Induct on $\lfloor D/\nu\rfloor$. Mertens' theorem replaces the reciprocal-prime sum of the comparison function by its integral against $dt/t$, uniformly by continuity on compact sets. Equation (6) integrates it precisely, with the initial inequalities at $\nu$. The induction has bounded depth for fixed $\nu$. This proves the bounds.

The product over the large primes is $(1+o(1))\nu/y$. In the lower vector inequality first bound the term with $R^-$ below using positivity of the mean of $S^+$. The coefficient of the mean of $R^+$ in the two remaining terms is nonpositive, with magnitude arbitrarily small relative to the small-prime product. For the outer cutoffs $y$ bounded below, the comparison for the large-prime upper mean is $O(\nu)+o(1)$. Its factor $\nu$ cancels $1/\nu$ in (5) for the small primes. Thus one can choose the relative accuracy before fixing $\nu$, and then take $N$ sufficiently large. Multiply by (5). Each mark supplies $dt/t$ by another application of Mertens' theorem. Finally let the fixed margins and cell widths tend to zero. This proves the main-term assertion in (7).

### 3.3. Separating coefficients in the remainders

We explain two features of the reduction to (3). We only need a factor assignment **for each admissible string**, with fixed slack in the scale inequalities. And the assignment may depend on the source scale $U$.

The string of large prime factors, including marks, has length bounded in terms of $\nu$. Attach the small-prime divisor as one additional variable, always in a prescribed column. Partition by length, coefficient type and individual dyadic ranges. In a nonempty box choose one admissible representative and use its assignment for the whole box. The factor by which column products can grow is bounded in terms of $\nu$. Subdivide the three column products dyadically too. Remove tests coupling different columns by the following finite separation argument.

Ordering, Rosser support and marked cutoffs consist of a bounded number of comparisons of integer products. Use cells given by coordinate intervals and the specific sum cutoffs below. Round single-product endpoints with the required strictness. A mixed test $A/B\le C$ for integer products $A,B$ and real $C$ can also be made integral. Replace $C$ by the largest candidate ratio satisfying the test and cross-multiply. If there is no such ratio the term vanishes. This works for a strict test too, using the largest admissible ratio and then an inclusive comparison. In each comparison replace $\log n$ for an individual integer variable by $\lfloor N^{10}\log n\rfloor$ in the scaled inequality, including the constant integer factors obtained by cross-multiplication. The accumulated rounding error is bounded in terms of the length and the fixed exponents. Allow this much error on the inclusive side, and use complements for strict comparisons. Before cross-multiplying, the products in our dyadic boxes are $O(N^4)$. Afterwards they are $O(N^8)$, so distinct ones have log separation $\gg N^{-8}$. Thus this procedure is exact. More generally one may increase 10 by a fixed amount for larger fixed powers.

Choose a cyclic group of sufficiently large order $O_\nu(N^{10}X)$ to avoid wraparound. An interval indicator has a normalized Fourier expansion with coefficient absolute sum $O_\nu(X)$, by the geometric sum bound. Each character separates over the variables. After expansion of all tests the sum of coefficient norms costs at most a fixed logarithmic power. The number of Fourier terms need not be small.

Within one column a fixed product has only boundedly many representations, even allowing equality of large prime factors after separation. Before separation the total absolute coefficient at a fixed modulus is also bounded in each sieve sum, since the strictly ordered factors and the bounded number of possible mark placements determine the term. Its small-prime part is unique and the number of orderings of the large factors is bounded by a factorial depending only on $\nu$. Normalize each column coefficient accordingly. Coprimality with $N$ is a columnwise condition. The number of dyadic boxes is polylogarithmic. This verifies the separation required by Section 2.1 whenever the assignments below hold. In particular the error estimate is applied **after** grouping the marks. We never replace the signed estimate of (3) by an absolute sum of individual progression discrepancies.

## 4. Assigning a direct modulus

We prove the assignment needed for the direct terms in Section 5. All sizes in this section are exponents. Write $t_1\ge t_2\ge\cdots$ for the large primes, including the marks in front. The combined string satisfies

<p align="center"><img src="equations/022.svg" alt="t_1+\cdots+t_{i-1}+2t_i\le T-40\delta . \tag{8}"></p>

For the unmarked tail this follows from the cubic checks at alternate positions. Each checked position covers the following one by monotonicity. A first unchecked position of a lower weight is covered by the condition on the residual level. The checks for the marks themselves will be given separately. The slack comes from the $100\delta$ deduction. We may use the actual limiting $T$ at a representative in the cell, since the difference from the cell minimum is much smaller than $\delta$.

Put

<p align="center"><img src="equations/023.svg" alt="a_0=\log_x U-\delta,\quad D_*=T-30\delta,\quad v_T=2T-1,\quad u_T=\min\left\{\frac{1-(1+\tau)T}{3/2-2\tau}, \frac{2-2T-\tau}{3}\right\}."></p>

In particular $\delta\le a_0\le1/3$. Suppose we can put a block of mass $`b\in[v_T,u_T]`$ in column two. It suffices to fit the rest into columns one and three with nonnegative capacities $`a_0,D_*-a_0-b`$. Indeed, before restoring the source slack and the small-prime block, the last three left sides of (4), evaluated at source exponent $a_0$, are at most

<p align="center"><img src="equations/024.svg" alt="2D_*-b,\quad \tau+2D_*+3b,\quad 2(1+\tau)D_*+(3-4\tau)b."></p>

These estimates have room for replacing $a_0$ by $a_0+\delta$ in the source, adding $\kappa$ to column three, and paying all changes of base, box and dyadic losses. Column one still has margin $\delta$ up to $o(\delta)$. Thus (3) follows with $\epsilon\ll\delta^2$. We can also use a larger fictitious mass $b$ when column two is underfilled, provided the actual other columns fit. In every application of this device the remaining terms have already been placed.

Once an initial segment is assigned within the capacities, append the suffix in order to the roomier of columns one and three. By (8) the two free capacities sum to at least twice the next term at each step. We now verify the required initial assignments.

### 4.1. A single leading mark

Let $`u_*/2\le t\le1/4`$, where $`u_*=0.21308333\ldots`$ is defined exactly below. Use

<p align="center"><img src="equations/025.svg" alt="T=L(t)=\min\{(1+t)/2,\ 57/64-3t/2\}."></p>

Substitution gives $v_T\le t\le u_T$, and $`2t\lt T`$ with uniform slack. Start by putting this mark into column two. If $`a_0+t\le D_*`$, the preceding argument applies.

Otherwise we need a different assignment, because a negative capacity cannot accommodate even the unit. In our uses of this exceptional case there is just one mark followed by an upper weight. The inequality $`a_0+t\gt D_*`$ forces $`t\gt 0.2228`$ for sufficiently small $\delta$. Put the mark into column one, where it fits since $`a_0\gt D_*-t\gt t`$. Write $R=T-t$. The remaining string has first exponent at most $R/3$ and third exponent at most $R/5$, by the upper cubic conditions. Put its shortest prefix reaching $v_T$ into column two. If there are at most two terms in this prefix, its mass is at most $2R/3$. Otherwise it is at most $v_T+R/5$. Both bounds are strictly smaller than $t$ and $T-1/3$, as is seen at both endpoints of $[0.2228,1/4]$ on the decreasing branch. Hence the free capacities are valid and the suffix fits. If the remaining string never reaches $v_T$, place it all in column two and use the fictitious mass $v_T$.

### 4.2. The common level

Set

<p align="center"><img src="equations/026.svg" alt="T_*=571/1000,\quad z=v_{T_*}=0.142,\quad u_*=u_{T_*}=(2-\tau-2T_*)/3,\qquad d=u_*-z ."></p>

Thus $`2d\gt z`$. Assume (8) at $`T_*`$. We use the following two assignments.

* If all exponents are at most $z$ and at most two exceed $d$, reserve the first term, if any. In the rest take the shortest prefix reaching $z$ for column two. Its first term is at most $z$ and all subsequent terms are at most $d$. Its mass is therefore at most $`u_*`$. If it never reaches $z$, take the whole rest with fictitious mass $z$.
* If the first three exponents $t\ge p\ge q$ are in $[d,z]$ and $`p+q\le u_*`$, reserve the first and put the next two in column two. Their sum is at least $`2d\gt z`$.

In either case both remaining capacities are nonnegative. The larger is at least $`(D_*-u_*)/2\gt 0.178`$, so it accepts the reserved term. The suffix fits by (8). The empty string causes no difficulty.

## 5. Direct lower bound

Take the source primes in the given interval. Their number is $(B-A+o(1))N/X$. Every prime divisor of a direct sieve modulus is at most $N^{1/4}$, including the marks. Each source prime exceeds $(1-B)N$ or equals that endpoint, hence exceeds $N^{1/4}$ for large $N$. The coprime count in each main term is therefore exactly the full source count. This proves the density assertion needed in (7). The discrepancies have arbitrary logarithmic savings by Sections 2–4.

Use $S(y)$ for the unmarked count sifted to exponent $y$, with endpoints as in Section 3. First apply three exact Buchstab steps between $d$ and $z$. In the following sums we denote prime marks by their exponents, with a cutoff at a mark understood to be strict.

<p align="center"><img src="equations/027.svg" alt="S(z)=S(d)-\sum_t S_t(d)+\sum_{t&gt;p}S_{tp}(d) -\sum_{t&gt;p&gt;q}S_{tpq}(q). \tag{9}"></p>

All marks lie between $d$ and $z$. Use lower, upper, lower and upper estimates respectively. The first three terms use $`T_*`$ by Section 4.2.

For the last term use $`T_*`$ when $`p+q\le u_*`$, and $L(t)=(1+t)/2$ otherwise. In the latter case $`t\ge u_*/2`$, so Section 4.1 applies with no exceptional shift of the leading mark. The marked prefixes obey (8). The largest left side for three marks is at most $4t$, strictly below both $`T_*`$ and $(1+t)/2$ on this range. For the lower weight after two marks we also have $`t+p+2d\lt T_*`$. The first unchecked position at the base is covered by $`2d\lt T_*`$. All inequalities have fixed room. Finally subtract the marks from $z$ to $1/4$, each with an upper weight up to the mark and total level $L(t)$. Section 4.1 applies here as well.

To compute the resulting main term, temporarily use $`T_*`$ throughout (9). Equation (6) collapses its three successive integrals to $`B_-(T_*,z)`$. The smallest ratios for differentiating are $`T_*/z\gt 2,\ (T_*-z)/z\gt 3,\ (T_*-2z)/z\gt 2`$. In the actual estimate the last negative term costs an additional

<p align="center"><img src="equations/028.svg" alt="E=\iiint_{\substack{d&lt;q&lt;p&lt;t&lt;z\\p+q&gt;u_*}} \big[B_+(L(t)-a,q)-B_+(T_*-a,q)\big]\, \frac{dt\,dp\,dq}{tpq},\qquad a=t+p+q . \tag{10}"></p>

Here and below names of marked exponents are integration variables, unrelated to the prime counted in Theorem 1. By (7),

<p align="center"><img src="equations/029.svg" alt="\liminf S/W\ \ge\ B_-(T_*,z)-\int_z^{1/4}B_+(L(t)-t,t)\,\frac{dt}{t}-E . \tag{11}"></p>

## 6. Switching to products

The two costs in (1) have nonnegative summands. Cover each region by disjoint complete multiplicative boxes in its ordered prime variables $`r_1,\ldots,r_j`$, $j=2,3$, enlarging at the boundary.

Use intervals of ratio $1+X^{-2}$, retaining every box meeting the region. The number is polylogarithmic. Inside one box let $M$ be its number of prime tuples. Sieve $N-r_1\cdots r_j$ up to $N^{1/5}$. The actual source prime exceeds this bound for large $N$. Every sieving prime and every mark is smaller than all the $r_i$. Consequently the expected count for each squarefree $q$ coprime to $N$ formed from these sieve primes and marks is precisely $M/\varphi(q)$, up to the discrepancy in (3). In applying (3), choose one prime variable for the first source column. Its indicator has the strengthened Siegel–Walfisz property by the usual prime theorem in progressions. For a modulus $t\le(\log U)^{2J+4}$ take differences of the prime estimates at the box endpoints with arbitrarily large logarithmic saving. For larger $t$ use $U/t+1$ in one class and $O(U/\varphi(t))$ in the average, with $\varphi(t)\gg\sqrt t$. Excluding divisors of the auxiliary integer $d$ costs at most $O(\omega(d))=O(\tau_0(d))$. Its support is automatically rough. Combine the other one or two variables in the second source column, splitting products dyadically. Its multiplicity is at most two. Thus (3) applies as soon as we can allocate the modulus.

We describe exponents on the limiting face $\sum_i t_i=1$ in increasing order, with $u=t_1\ge1/4$. Actual box exponents differ by $o(1)$ from a point on that face. All choices below are made with fixed slack before taking the limit.

### 6.1. Two free columns

Write

<p align="center"><img src="equations/030.svg" alt="D(s)=\min(1-s,57/160+3s/5),\qquad \eta(k)=\min((1+k)/2,57/64-3k/2)."></p>

The letter $D$ with an argument now denotes this function. For a source prime of exponent $s$, two possible limiting assignments in (4) are

<p align="center"><img src="equations/031.svg" alt="\begin{array}{c|ccc|c} &amp;a&amp;b&amp;c&amp;\text{total level } T\\ \hline 1&amp;s&amp;T-s-k&amp;k&amp;T\le D(s+k)\\ 2&amp;s&amp;k&amp;T-s-k&amp;T\le\eta(k). \end{array} \tag{12}"></p>

In each row the column of size $k$ consists entirely of prescribed marks, possibly none.

Both inequalities for $T$ follow by substitution. The last condition of (4) gives respectively $T\le(32+34(s+k))/73$ and $T\le(32-34k)/39$, redundant by comparing each pair of affine pieces at its crossing. We use these rows only when $`T\gt s+k`$. Further marks of total mass $`i\lt s`$ may go in column one. For any intermediate level $`i+k\lt P\le T`$, shrink the two free capacities $s-i,T-s-k$ proportionately so their sum becomes $P-i-k$. Then shrink both slightly for (3). This step also covers the case $P\le s+k$, since the first column can shrink. The small-prime block can be added within the slack. The remaining Rosser string fits in the two free capacities by the greedy proof following (8), using the same squared-prefix property. This property holds even for an upper weight with residual level less than twice the sieve exponent, as its first position is checked.

### 6.2. First mark

For triples take $`D_0=\max_i D(t_i)`$, choosing the maximizing source variable. For pairs take $D_0=D(u)$. In our domains

<p align="center"><img src="equations/032.svg" alt="81/160\le D_0\le153/256."></p>

The lower bound follows already from $1/4\le u\le1/3$, and the upper one is the maximum of $D$. Start with an upper sieve at $h=0.06$, using row 1 of (12) with $k=0$. Subtract each least new prime, of exponent $l$ from $h$ to $c_0=0.20$, with a lower sieve to that mark. Use total level

<p align="center"><img src="equations/033.svg" alt="R(l)=\max\{D_0,\eta(l),D(u+l)\}."></p>

When $R(l)\le3l$, just use the zero lower bound. Otherwise $`R(l)-l\gt 2l`$. For $D_0$ put the mark in column one of the starting assignment. For $\eta(l)$ or $D(u+l)$ take source $s=u$ and use row 2 or 1 with $k=l$.

For row 2 the room follows from $`u\le1/3\lt 2R(l)/3`$ and $`l\lt R(l)/3`$. For row 1, whenever $D(t)\ge81/160$, we have $t\le79/160$, leaving room as well.

Write $\bar f=e^{-\gamma}f$, with $\bar f=0$ also below its usual domain. By (7) the current upper coefficient relative to $M\mathfrak S(N)/X$ is

<p align="center"><img src="equations/034.svg" alt="K_1=\frac{2}{D_0}+ \int_h^{c_0} \left[\bar f(D_0/l-1)-\bar f(R(l)/l-1)\right]\frac{dl}{l^2}. \tag{13}"></p>

Indeed the initial upper term is $`B_+(D_0,h)`$. Integrate (6) to $`D_0/3\lt c_0`$, above which the upper expression is constant $2/D_0$.

### 6.3. Second mark

Select any union of cells of first marks with $`l\ge0.10,\ R=R(l)\gt D_0,\ R\gt 3l`$. On such a row, replace the lower estimate at $l$ by a lower estimate at $h$ minus upper estimates with a second mark $k\in[h,l)$, sifted strictly below that mark. This is again an exact Buchstab partition before the bounds are applied. Level $R$ works in all these terms. Indeed the first mark already has an assignment with source $u$ and full first-column budget $u$, so insert $k$ in column one. For the lower term with only the first mark keep the original assignment.

For fixed $l$, (6) gives

<p align="center"><img src="equations/035.svg" alt="B_-(R-l,l)=B_-(R-l,h) -\int_h^l B_+(R-l-k,k)\frac{dk}{k}."></p>

Thus using $R$ throughout exactly recovers (13). The derivative is valid since $`(R-l)/l\gt 2`$. The double-mark terms have **positive** sign in the final upper estimate. We can lower their cost by increasing the available level.

The following table gives the additional choices in (12), all with $s=u$. Its last column lists the marks assigned to the fixed column.

| Available level | Row | Mark in column one | Fixed column |
|---|---:|---|---|
| $\eta(k)$ | 2 | $l$ | $k$ |
| $D(u+k)$ | 1 | $l$ | $k$ |
| $D(u+l+k)$ | 1 | none | $l,k$ |
| $\eta(l+k)$ | 2 | none | $l,k$ |

Use the last line only when $`\eta(l+k)\gt u+l+k`$. For the other lines that beat $R$, positivity of the free capacities follows as in Section 6.2. On selected subcells take an intermediate level $P$ at most the available level of the chosen line and satisfying
$`R\lt P\le l+4k`$.
Then $`1\lt (R-l-k)/k\lt (P-l-k)/k\le3`$. Both upper expressions are in their initial range. The improvement to subtract from (13) is exactly

<p align="center"><img src="equations/036.svg" alt="G=\iint_{\rm selected} \frac{2(P-R)}{lk(R-l-k)(P-l-k)}\,dl\,dk . \tag{14}"></p>

On the rest of an expanded row retain level $R$. The gain compares main terms in a single valid upper estimate. No difference of separate upper bounds on actual counts is used as a bound on a difference.

Every choice can first be made with fixed strict margins on a finite subdivision. In (13), where $R=3l$, the lower contribution vanishes continuously. Near this boundary one may use zero without expanding the row. Elsewhere uniform continuity on closed subcells gives (13)–(14) on passing to the limit. The certificate below uses only full subrectangles for gains. The selected rules may depend on the product box. In all cases the number of marked variables is bounded, so Section 3.3 applies.

### 6.4. Integrating over the product boxes

For each box the upper term is $M\mathfrak S(N)(K_1-G)/X$, up to an arbitrarily small additive error in its coefficient and arbitrary logarithmic savings in the discrepancy. Sum the former by box mass and the latter over the polylogarithmically many boxes.

By the prime number theorem with a logarithmic saving of arbitrary fixed order, one may replace the prime counts in these short multiplicative intervals by the integrals of $dr/\log r$ with uniform relative error $o(1)$. Change variables to the product $m$ and the first $j-1$ fractions $t_i=\log r_i/\log m$. The product measure becomes

<p align="center"><img src="equations/037.svg" alt="\frac{dm}{\log m}\frac{dt_1\cdots dt_{j-1}}{t_1\cdots t_j}, \qquad t_j=1-\sum_{i&lt;j}t_i ."></p>

This follows by first taking logarithms, where the Jacobian for total log and fractions is $(\log m)^{j-1}$. Both ends of the product window move outwards by relative $O(X^{-2})$. The other boundaries, including the ordering cuts, have zero measure on the limiting face. The fixed window gives $\log m/X=1+O(1/X)$ uniformly. Integrating $m$ therefore supplies $(B-A)N/X$ to leading order. This is a positive outer cover of the window, so no subtraction of two upper estimates at its endpoints is needed.

Consequently the desired upper coefficient is bounded by the sum

<p align="center"><img src="equations/038.svg" alt="\int_{1/4}^{\beta}\frac{K_1-G}{u(1-u)}\,du+ \int_{\substack{1/4\le u\le v\le w\\w=1-u-v}} \frac{K_1-G}{uvw}\,du\,dv . \tag{15}"></p>

The functions in the two integrals use their respective choices of $D_0$. Ordered exponents already account for the multiplicity. In particular there is no further factorial. When a cell touches a choice boundary we can work with the closed cell bounds in the certificate and take the vanishing enlargement of the box into account by an arbitrarily small relaxation. There are finitely many certificate cells and all tests for positive gains have strict slack in the required direction.

## 7. Rational certificates

The accompanying scripts use only Python integers and rational arithmetic for the bounds. Floating-point values printed for convenience do not enter a decision. We give the details of the enclosures so that the numerical part can be checked separately from the sieve.

### 7.1. Lower coefficient

Write $`T=T_*, u=u_*, c=25/128,\ b=57/64`$ for this subsection. Put $F_0(s)=s e^{-\gamma}F(s)/2$. For $1\le s\le4$,

<p align="center"><img src="equations/039.svg" alt="1\le F_0(s)\le C(s):=1+\max(s-3,0)^2/4."></p>

Indeed above 3 its derivative is $\log(s-2)/(s-1)\le(s-3)/2$. Also $B_-(T,z)\ge 2\log(T/z-1)/T$ by integrating the lower differential equation with $F_0\ge1$.

For the single integral in (11), the two branches of $L$ meet at $c$. The part with $F_0$ replaced by 1 equals

<p align="center"><img src="equations/040.svg" alt="4\log\frac{c(1-z)}{z(1-c)}+ \frac2b\log\frac{(b-5c/2)/4}{c(b-5/8)}."></p>

The excess occurs only from $z$ to $1/7$, hence is at most

<p align="center"><img src="equations/041.svg" alt="4\log\frac{1-z}{6z}\,[C((1-z)/(2z))-1]."></p>

In (10), $a=t+p+q$ and $L(t)=(1+t)/2$ on this region. In particular $L(t)-a-q\ge(1-7z)/2=0.003$. Also $`t+p+2q\gt 2u`$ gives $`(T-a)/q\le1+(T-2u)/d\lt 4`$. By monotonicity of $F_0$ the square bracket in (10) is bounded above by

<p align="center"><img src="equations/042.svg" alt="\frac{2C(1+(T-2u)/d)(T-L(t))} {(L(t)-a)(T-a)}."></p>

The remaining triple integral admits a four-vertex bound. Put
$h=z-u/2,\ K=T-3z,\ G=C(1+(T-2u)/d)$ and write

<p align="center"><img src="equations/043.svg" alt="t=z-hx,\qquad p=t-hy,\qquad q=p-2hw ."></p>

Up to boundaries, the region becomes $x,y,w\ge0,\ x+y+w\le1$.
Indeed $p+q\ge u$ gives the last constraint, and $q\ge u-p\ge u-z=d$.
The absolute Jacobian is $2h^3$. Since $T=(1+z)/2$,

<p align="center"><img src="equations/044.svg" alt="E\le 2Gh^4\int\frac{x\,dx\,dy\,dw}{D},\qquad D=tpq\,[K+h(5x/2+2y+2w)] [K+h(3x+2y+2w)] ."></p>

All five affine factors are positive at all four vertices. Hence $1/D$ is log-convex and therefore convex throughout. At the three unit vectors in the order $x,y,w$, followed by the origin, direct substitution bounds $Gh^4/(12D)$ from above by

<p align="center"><img src="equations/045.svg" alt="10^{-6}(1856,\ 1754,\ 1973,\ 2190)"></p>

respectively. Interpolate these bounds affinely. Under the probability density $24x$ on this simplex the four barycentric coordinates have means $(2,1,1,1)/5$, by elementary integration. Consequently $E\le9629/5000000$.

For all logarithms in these bounds, $w=(x-1)/(x+1)$ lies in $[0,3/5]$. Sum $2w^j/j$ over positive odd $j\le119$. The tail is at most $`2w^{121}/(121(1-w^2))\lt 10^{-24}`$. The base term exceeds $3.8726089$, the single integral costs less than $3.018478$, and the unrounded rational comparison in [lower.py](certificates/lower.py) gives a lower coefficient greater than $0.8522053$. We retain the weaker constant in (2). The earlier [grid calculation](certificates/lower_grid.py) provides a separate check of that weaker bound. It integrates in $q$ by the trapezoid upper bound for a convex reciprocal product after enclosing $t,p$ on a rectangular mesh.

### 7.2. The one-mark integral

For a box in exponent space compute lower and upper bounds on each minimum of affine functions by endpoint bounds on its arguments. Apply the maximum defining $D_0$ to these bounds. In (13) use the lower bound on $D_0$ and lower bounds on all three choices of $R(l)$. This increases the estimated cost. To see the direction for the first term and the positive integral **together**, recall that their sum is $`B_+(D_0,h)`$. The negative integral uses monotonicity of $\bar f$. If $`u\in[u_-,u_+]`$, the lower version of $D(u+l)$ uses $1-u_+-l$ and $57/160+3(u_-+l)/5$. Split at all affine crossings.

Define $`J_f(s)=\int_1^s\bar f(v)\,dv`$, zero also for $s\le1$, and define $J_F$ analogously with $\bar F=e^{-\gamma}F$.

For a branch $a+bl$ the integral over $`[l_1,l_2]`$ is

<p align="center"><img src="equations/046.svg" alt="[J_f(a/l_1+b-1)-J_f(a/l_2+b-1)]/a."></p>

All branches used have $`a\gt 0`$. The primitives can be enclosed using

<p align="center"><img src="equations/047.svg" alt="\bar f(s)=J_F(s-1)/s,\qquad \bar F(s)=(2+J_f(s-1))/s,\qquad s\ge1."></p>

Both functions lie between 0 and 2 by induction on unit intervals. For either function $v$ and inside any such interval,
$v'(s)=(g(s)-v(s))/s$ with $g$ equal to zero or the other function delayed by one. Thus $|v'|\le2$. Both $g$ and $v$ are 2-Lipschitz on the panel by continuity from within. Subtracting the equations for $s v'(s)$ at two interior points shows that $v'$ is 6-Lipschitz there.

Extend the primitives by zero to the left of 1 when evaluating the delay. With step $b_0=10^{-4}$ starting at 1, every integer is a mesh point. Update both primitives by the trapezoid rule, adding or subtracting $b_0^3/2$ per step and rounding outwards in units of $10^{-18}$. Indeed on $[l,r]$ with midpoint $m$, the trapezoid excess is the integral of $(s-m)(v'(s)-v'(m))$ by parts. Its absolute value is at most $`6\int_l^r(s-m)^2\,ds=(r-l)^3/2`$. Endpoint derivatives are unnecessary. Keep $J_f=0$ through 2. The delayed values already have enclosures and their multipliers are nonnegative. Linear interpolation of $J_f$ costs at most $b_0^2/4$ by the first derivative bound for $\bar f$. More explicitly, subtract the tangent at the query point $s$. At either endpoint $t$, the residual is bounded by $(s-t)^2$. Interpolating these two bounds gives $(s-l)(r-s)$. Both $D$ and $\eta$ are bounded above by $153/256$, and every lower envelope used for the cost has the same upper bound. With $l\ge0.06$ the largest query is at most $(153/256)/0.06-1=8.9609375$. Thus the largest grid index required is at most 89610, within the table. In differences use opposite ends of the two enclosures.

### 7.3. Lower enclosure for the gain

Use a mesh of $1/4000$ in $l,k$, starting the first variable at $0.10$, the second at $0.06$. Round the source range outwards on a mesh of $1/1000$ for triples and $1/4000$ for pairs. For each first interval $[l,L]$ enclose $\max(\eta(l'),D(u+l'))$ for all $l'$ in the interval by $[a,b]$. Require $`a\gt 3L`$ and $a$ strictly above the box upper bound for $D_0$. This certifies the entire row.

For each $[k,K]$ with $K\le l$, let $p$ be the largest lower bound supplied by the four choices, capped at $l+4k$. For the last choice require its uncapped lower bound to exceed $u_++L+K$. Round level bounds outwards on the grid of denominator $1600000$. Skip cells with $p\le b$. Else one can take the level $p$ in the limit, and the gain density on this cell is at least

<p align="center"><img src="equations/048.svg" alt="\frac{2(p-b)}{LK(b-l-k)(p-l-k)}."></p>

Indeed $b$ bounds $R$ above and $l,k$ are lower endpoints in the two difference denominators. Multiply by the cell area and round down in units of $10^{-18}$. The script may omit further cells, which only weakens this lower bound. Grouping by the row threshold $a$ permits reuse across boxes with different $D_0$.

### 7.4. Outer integrals and verification

Use 200 equal intervals for each pair integral. The reciprocal density $1/[u(1-u)]$ takes its maximum at the left endpoint. For triples map the standard triangle $i,j\ge0,\ i+j\le n$ by

<p align="center"><img src="equations/049.svg" alt="u=1/4+i/(12n),\qquad v=u+j/(8n),\qquad w=1-u-v, \qquad n=100 ."></p>

Each unit half-square triangle maps to area $1/(192n^2)$. On a triangle, bound $K_1-G$ by the positive cell upper bound just described. The function $1/(uvw)$ is log-convex there, hence its average is bounded by the mean of its three vertex values. Round the cost of each piece upwards to a multiple of $10^{-14}$. Summing gives the following upper bounds.

| $\beta$ | Three factors | Two factors | Total |
|---:|---:|---:|---:|
| .267 | .49928642676051 | .30045869853588 | .79974512529639 |
| .2695 | .49928642676051 | .34360449025362 | .84289091701413 |
| .27 | .49928642676051 | .35220050279772 | .85148692955823 |

This proves (2) and completes the paper proof of Theorem 1.

Run the following commands from the manuscript directory, with Python 3.12 and assertions enabled.

```sh
python -B certificates/lower.py
python -B certificates/upper.py
```

The first script tests the lower endpoint. The second checks both contributions, their totals and the three strict comparisons. Both scripts implement rational bounds for integrals.

## 8. Scope of verification

The [free-variable appendix](FreeVariables.md) reduces the instance of [L, Proposition 3.2] to complete Kloosterman bounds. The [moving-shift appendix](MovingShift.md) gives the dispersion deduction for the required positive shifts while keeping the reciprocity phase. One route takes [L, Theorem 1.8, version 1] as an external estimate. For the comparable shifts of this theorem, the [alternative spectral argument](ComparableShift.md) uses a localized coefficient bound, the Kuznetsov formula, ordinary spectral large sieves and the good-prime Hecke bound. These automorphic results remain external inputs. The rational computations certify the numerical steps once the displayed real estimates are in place. Run `python -B certificates/check.py` from this directory to reproduce both lower estimates and the switched upper estimates. The [evidence record](Evidence.md) describes the checks, dependencies and limits of verification.

## References

* [C] J. R. Chen, [On the representation of a large even integer as the sum of a prime and the product of at most two primes](https://doi.org/10.1360/YA1973-16-2-157), *Scientia Sinica* 16 (1973), 157–176.
* [D] Daniel, [Goldbach Representations with Large Prime Factors Beyond the Square-Root Barrier](https://zenodo.org/records/24457310), Theorem 1.1 and Remark 6.1.
* [FI] J. Friedlander and H. Iwaniec, *Opera de Cribro*, American Mathematical Society Colloquium Publications 57, 2010. Background on the fundamental lemma and the classical linear sieve functions.
* [L] J. D. Lichtman, [Primes in arithmetic progressions to large moduli, and Goldbach beyond the square-root barrier](https://arxiv.org/abs/2309.08522v1). See [(2.2)](https://arxiv.org/pdf/2309.08522v1#page=9), [Proposition 3.2](https://arxiv.org/pdf/2309.08522v1#page=9), [Proposition 5.2](https://arxiv.org/pdf/2309.08522v1#page=20) and the allocation argument in Section 6. [TeX source](https://arxiv.org/src/2309.08522v1).
* [R] M. Ratliff, [A Roughness-Explicit Chen Theorem for Goldbach Representations](https://zenodo.org/records/20377091), version 2, especially Sections 3–4.
* [W] J. Wang, T. Zhu and X. Song, [The (1 + 1.745928) Bound in Goldbach's Problem via a Quadratic Refinement of Chen's Weight](https://arxiv.org/abs/2612.04863v1), Sections 3–4. The parameter in the title concerns a different restriction on the two factors.
