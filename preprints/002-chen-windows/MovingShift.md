# A dispersion deduction with the reciprocity phase retained

[Full PDF](Manuscript.pdf) · [LaTeX source](Manuscript.tex) · [Display equations](displays.tex) · [Paper and supporting files](README.md)

This appendix derives the convolution estimate used in the manuscript from [Lichtman, version 1, Theorem 1.8](https://arxiv.org/html/2309.08522v1#S1) and the classical multiplicative large sieve. The conclusion is the positive-shift case of [Proposition 5.2](https://arxiv.org/html/2309.08522v1#S5). The proof follows the dispersion method of [Maynard](https://arxiv.org/abs/2006.06572) and the spectral reduction of Lichtman, especially Lemma 5.1. We include the centering, the treatment of large shifts and the coefficient norm estimate. The spectral theorem remains an external input. For the range $a\asymp x$ of the manuscript there is also a [deduction from the ordinary spectral large sieve and good Hecke operators](ComparableShift.md).

## Statement

Write $UV\asymp x$, $z_0=x^{1/(\log\log x)^3}$, $\vartheta=7/32$, $`0\lt \epsilon\lt 1/100`$ and $`0\lt a\lt x^{1+\epsilon}`$ integral. A dyadic variable at scale $W$ runs over $(W,2W]$, possibly the singleton at $W=1/2$. Put $Q=Q_1$ and assume

<p align="center"><img src="equations/050.svg" alt="Q&lt;Ux^{-\epsilon},\qquad U^2Q_2Q_3^2&lt;x^{1-8\epsilon},\qquad \max\{a^\vartheta,(UQ_3/Q_2)^{2\vartheta}\} UQQ_2^5Q_3^2&lt;x^{2-15\epsilon}. \tag{D1}"></p>

Let $`\alpha_n,\beta_m`$ be 1-bounded complex coefficients at $U,V$ respectively. Every prime factor on the support of $\alpha$ exceeds $z_0$. For each reduced class $b\bmod t$ and each positive $d$ assume

<p align="center"><img src="equations/051.svg" alt="\left|\sum_{\substack{n\sim U\\(n,d)=1}}\alpha_n \left({\bf1}_{n\equiv b\bmod t} -\frac{{\bf1}_{(n,t)=1}}{\varphi(t)}\right)\right| \ll_A U\tau(d)^{O(1)}(\log U)^{-A}"></p>

for every fixed $`A\gt 0`$, with uniform constants and a fixed divisor exponent. Let

<p align="center"><img src="equations/052.svg" alt="\Delta(v)=\sum_{n\sim U,m\sim V}\alpha_n\beta_m \left({\bf1}_{nm\equiv a\bmod v} -\frac{{\bf1}_{(nm,v)=1}}{\varphi(v)}\right)."></p>

For any three 1-bounded weights $g_i$ we claim

<p align="center"><img src="equations/053.svg" alt="\left|\sum_{\substack{q_i\sim Q_i\\(q_1q_2q_3,a)=1}} g_1(q_1)g_2(q_2)g_3(q_3)\Delta(q_1q_2q_3)\right| \ll_A x(\log x)^{-A}. \tag{D2}"></p>

Constants may depend on $\epsilon$, the scale comparison and the uniform bounds on $\alpha$. We keep $a$ fixed throughout the proof and obtain constants uniform over its allowed range. In the description of reciprocity below the scale of the two remaining modulus factors is provisionally denoted by $R$.

The reciprocity phase in Lichtman’s Lemma 4.6 has size parameter $`ah/(qr_1r_2 n_1)`$, with $|h|$ as large as $QR^2(\log x)^5/V$. The pointwise exponential error obtained by replacing the phase by one is bounded by $O(|a|(\log x)^5/x)$. Direct multiplication by the number of frequencies costs a factor of order $QR^2/V$ up to logarithms. For $a\asymp x$ we do not obtain the additional inverse power of $x$ in the absolute error estimate displayed there. We retain the exponential exactly.

## Smooth parts of the moduli

Write $Q=Q_1$. In the second and third modulus separate the parts composed of primes at most $z_0=x^{1/(\log\log x)^3}$. We can discard terms where either smooth part exceeds $y_0=x^{1/\log\log x}$, with an arbitrary logarithmic saving.

Here are details for this standard removal. The whole modulus $v$ is at most $x^{1-\kappa}$ for some fixed $`\kappa\gt 0`$, by $`Q\lt Ux^{-\epsilon}`$ and $`U^2Q_2Q_3^2\lt x^{1-8\epsilon}`$ (scales are at least $1/2$). Its multiplicity and the absolute convolution coefficient at an integer $t\ll x$ are bounded by fixed divisor powers. For each reduced class, the mass of $\tau(t)^B$ in that class is

<p align="center"><img src="equations/054.svg" alt="\ll_B (x/v)(\log x)^{O_{B,\kappa}(1)}"></p>

with constants also depending on $\kappa$. Indeed

<p align="center"><img src="equations/055.svg" alt="\tau(t)^B\ll_{B,\kappa} \sum_{\substack{e\mid t\\e\le x^{\kappa/2}}}\tau(e)^{C(B,\kappa)}."></p>

Set aside prime factors larger than $x^{\kappa/4}$, of bounded total multiplicity. Pack the others greedily up to $x^{\kappa/2}$. Each completed group exceeds $x^{\kappa/4}$ so there are a bounded number of groups. Use submultiplicativity and the largest divisor count of any group. For the progression, only $(e,v)=1$ contributes, at cost $O(x/(ev))$ per divisor. The coprime average obeys the same bound by averaging reduced classes.

Writing $v_s$ for the smooth part, bound the exceptional indicator by
$`(v_s/y_0)^{1/\log z_0}`$. In the sum with weight $\tau(v)^{O(1)}/v$, the Euler product with the numerator twist costs only a power of $\log x$. For large $x$ the twisted exponent on small primes is at most $-3/4$, the terms from prime squares and higher are summable, and $p^{1/\log z_0}\le e$ for those primes. The denominator saves $\exp(-(\log\log x)^2)$.

## Preliminaries for dispersion

We use fixed divisor powers freely in logarithmic losses. For each fixed $B$,

<p align="center"><img src="equations/056.svg" alt="\sum_{n\asymp U,m\asymp V,\ nm\ne a} \tau(|nm-a|)^B \ll x(\log x)^{O_B(1)}. \tag{D3}"></p>

Indeed $t=nm$ has at most $\tau(t)$ representations. Apply Cauchy in $t$. Split at the shift, so each positive distance occurs at most twice. Every fixed divisor moment on an interval of length $O(x)$ in $[1,O(x^2)]$ costs $O(x)$ times a logarithmic power. The preceding small-divisor argument applies equally to integers of size $O(x^2)$, for instance with divisors at most $x^{1/2}$. The estimate for $t$ also bounds the corresponding moment away from the shift.

We may set $\alpha_n=0$ for $n\mid a$. There are $x^{o(1)}$ such $n$, and $U\gg x^\epsilon$, so the progression condition survives. For $nm\ne a$ the modulus divisors of $|nm-a|$ with their multiplicities cost $x^{o(1)}$ per pair. The equality case costs $`x^{o(1)}QQ_2Q_3`$ in total. The coprime averages cost $Vx^{o(1)}$ by summing reciprocal totients with fixed divisor weights. Both costs save a power.

Separate the smooth and rough parts of the last two moduli into dyadic blocks. Write $d$ for the product of their smooth parts and $t$ for the product of their rough parts. Put them also in blocks $d\sim D$, $t\sim T$ and let

<p align="center"><img src="equations/057.svg" alt="D=x^{o(1)},\quad L=QD,\quad R\asymp\text{scale of the rough part of }q_3,\quad S\asymp\text{scale of the rough part of }q_2,\quad T\asymp RS,\quad DT\asymp Q_2Q_3 ."></p>

We use $q=q_1$, $\ell=qd$. There are only logarithmically many block choices in each variable. For fixed $d$ collect the last two weights in $\lambda_{d,t}$, bounded in modulus by a fixed divisor power of $dt$, independently of $q$. Restrict $(dqt,a)=1$ everywhere. When expanded, $\lambda_{d,t}$ sums over factorizations of $d$ and $t=rs$ with $r\sim R,s\sim S$. For fixed smooth factors the weights and the original block restrictions split between $r$ and $s$.

A useful consequence of the first two inequalities of (D1) is

<p align="center"><img src="equations/058.svg" alt="L\ll Ux^{-\epsilon+o(1)},\qquad U L T\ll U Q Q_2 Q_3 \ll x^{1-9\epsilon}. \tag{D4}"></p>

For the latter use $Q_3\ge1/2$. Thus $V/(\ell t)$ is large by a fixed power, even at the greatest original modulus.

## Mean square on the short modulus

Let $A_\ell(b)$ be the sum of $\alpha_n$ in class $b\bmod\ell$, and $A_\ell$ its sum on integers coprime to $\ell$. Write

<p align="center"><img src="equations/059.svg" alt="V_\ell=\sum_{b\bmod\ell}^{*} |A_\ell(b)-A_\ell/\varphi(\ell)|^2 ."></p>

For any fixed $B,J$,

<p align="center"><img src="equations/060.svg" alt="\sum_{\ell\asymp L}\tau(\ell)^B V_\ell \ll_{B,J} U^2(\log x)^{-J}. \tag{D5}"></p>

To see this, use $V_\ell\ll U^2/\ell$ and the fixed divisor moments to discard $`\tau(\ell)\gt (\log x)^C`$, choosing $C$ sufficiently large. On the rest apply character orthogonality. The variance is $1/\varphi(\ell)$ times the sum of squares over nonprincipal characters. A conductor $f\le(\log x)^P$ costs arbitrarily little for fixed $P$. Indeed the sum twisted by one such character is a sum over the reduced classes modulo $f$ with the additional condition $(n,\ell)=1$. The main term cancels by nonprincipality and the assumed progression bound applies with $d=\ell$. There are at most $(\log x)^{2P}$ such characters per modulus.

For the remaining conductors induce from a primitive character $\chi$. Remove $(n,\ell)=1$ by inclusion-exclusion over $k\mid\ell$ and use Cauchy with cost $\tau(\ell)$. Only $(k,f)=1$ survives, so $\ell$ has at most $O(L/(kf))$ choices. Replace $1/\varphi(\ell)$ by $O((\log x)^{O(C)}/L)$. In a dyadic range $f\asymp F$ the primitive multiplicative large sieve bounds

<p align="center"><img src="equations/061.svg" alt="\sum_{f\asymp F}\sum_{\chi\bmod f}^{\rm prim} \left|\sum_j\alpha_{kj}\chi(j)\right|^2 \ll (U/k+F^2)U/k ,"></p>

where $\alpha$ is extended by zero. This standard form follows by expanding a primitive character in additive characters using its Gauss sum of modulus $\sqrt f$, applying orthogonality over the full character group, then using the additive large sieve on the reduced fractions separated by $\gg F^{-2}$. Even the elementary version with an extra logarithm suffices, obtained by duality and summing the geometric kernel by distance in each row.

Thus, up to fixed logarithmic powers depending on $C,B$, the cost is bounded by

<p align="center"><img src="equations/062.svg" alt="\sum_{k\ll L}\frac1k\sum_{\substack{F\gg(\log x)^P\\ F\ll L/k}}^{\rm dyadic} \frac{(U/k+F^2)U}{Fk} \ll \frac{U^2}{(\log x)^P}+LU ."></p>

Take $P$ sufficiently large after $C$, and the precision in the small-conductor estimate last. Now use (D4).

## Centering and Cauchy

In the main term of $\Delta(\ell t)$ replace the kernel by

<p align="center"><img src="equations/063.svg" alt="\frac{{\bf1}_{(nm,\ell)=1}}{\varphi(\ell)t}."></p>

Indeed $\varphi(\ell t)/(\varphi(\ell)t)=1+O((\log x)/z_0)$ even with shared factors. The proportion of pairs lost to a prime dividing $t$ is $O(1/p)$ for each such prime, by counting positive multiples up to the two upper endpoints. Summing the errors with the divisor weights saves arbitrary logarithms.

Define

<p align="center"><img src="equations/064.svg" alt="P_{\ell,t}(m)=\sum_{n\sim U}\alpha_n{\bf1}_{mn\equiv a\bmod\ell t},\qquad P(m)=\sum_{t\sim T}\lambda_{d,t}P_{\ell,t}(m),\qquad Z_d=\sum_{t\sim T}\lambda_{d,t}/t,\qquad C(m)={\bf1}_{(m,\ell)=1}A_\ell Z_d/\varphi(\ell)."></p>

The dependence on $q,d$ is implicit. Choose a fixed nonnegative smooth function $w$ supported inside $(1/2,3)$ and at least one on $[1,2]$. Write $\widehat w$ for the Fourier transform with negative sign and $W_0=\widehat w(0)$. Cauchy over $q,d,m$ removes $g_1,\beta$ at squared cost $O(LV)$. It remains to bound

<p align="center"><img src="equations/065.svg" alt="\sum_{q,d}\sum_m w(m/V)|P(m)-C(m)|^2 \ll_J \frac{U^2 V}{L(\log x)^J} \tag{D6}"></p>

for every $J$.

By (D4), Poisson summation for each single reduced class modulo $\ell t$ gives $VW_0/(\ell t)$ with error $O(x^{-100})$. In $P\overline C$ this leaves the restriction $(n,\ell t)=1$. Dropping $(n,t)=1$ while keeping $(n,\ell)=1$ changes the numerator sum by $O(U(\log x)/z_0)$. In $|C|^2$ the smooth count on $(m,\ell)=1$ is $VW_0\varphi(\ell)/\ell$ with the same negligible error after increasing the decay order. Thus both terms give, per $q,d$,

<p align="center"><img src="equations/066.svg" alt="\frac{VW_0}{\ell}\frac{|A_\ell|^2}{\varphi(\ell)} |Z_d|^2"></p>

up to errors within (D6). Here $`\sum_t|\lambda_{d,t}|/t\ll\tau(d)^{O(1)}(\log x)^{O(1)}`$, whose fixed powers cost only logarithms after averaging.

## The pair term

In $|P|^2$ use subscripts 1 and 2 for the two copies. Retain only

<p align="center"><img src="equations/067.svg" alt="(t_1,t_2)=(t_2,\ell)=(n_1,n_2)=1,\qquad |n_1-n_2|\ge U/(\log x)^E , \tag{D7}"></p>

with $E$ large in terms of $J$. The initial congruences already force
$n_1\equiv n_2\bmod\ell$ and $(n_i,\ell t_i)=1$.

Here is a counting justification before applying Poisson. Put $`D_i=|mn_i-a|\gt 0`$. In the unweighted space $`(m,n_1,\ell,n_2)`$ keep $n_i$ in the rough support with $n_i\nmid a$, $m/V\in\mathrm{supp}\thinspace w$ and $(\ell,a)=1$. Require $\ell\asymp L$, $\ell\mid D_1$ and $n_2\equiv n_1\bmod\ell$. There are
$\ll x(U/L)(\log x)^{O(1)}$ points by (D3). Reinserting $`q,d,t_1,t_2`$ with absolute weights costs at most $`(\tau(D_1)\tau(D_2))^{O(1)}`$ per point. Every fixed moment of this bound has the same estimate for its sum, with a changed logarithmic power. Indeed the space is symmetric in the two $n_i$, and (D3) applies after the other variable is counted. It therefore suffices by Cauchy to exhibit an arbitrarily large logarithmic saving in the unweighted exceptional count.

For fixed $m,n_1,\ell$, near equality leaves $O(U/(L(\log x)^E)+1)$ choices for $n_2$. A common prime of $`n_1,n_2`$ exceeds $z_0$ and is coprime to $\ell$. A common prime $p$ of $`t_1,t_2`$ exceeds $z_0$, divides $D_1$, and forces $\ell p\mid D_2$. A common prime of $t_2,\ell$ also forces $\ell p\mid D_2$. Each case requires checking only $O(\log x)$ primes. Each possible prime gives at most one class modulo $\ell p$, since $a$ is coprime to this modulus in the congruence cases. This gives the required saving by (D4).

On (D7) the two congruences specify one reduced class modulo $`\ell t_1t_2`$. Poisson summation contributes the zero frequency $`VW_0/(\ell t_1t_2)`$. In this term restore all tuples with $n_1\equiv n_2\bmod\ell$ and $`(n_1n_2,\ell)=1`$, still retaining the original individual block and coefficient supports. The same precision holds. For clarity, use uniform counting over $`q,d,t_1,t_2,n_1,n_2`$ with that congruence and charge the weights by Cauchy. Before weighting there are $O(U^2 T^2)$ tuples, also a bound up to logarithms for any fixed divisor moment of the modulus weights. The near diagonal and common factors of the $n_i$ cost the proportions above since $n_i$ remain rough. For any forbidden common factor involving $t_i$, fix the other integer first. Each of its $O(\log x)$ prime factors above $z_0$ divides at most $2T/z_0$ choices of $t_i$. This includes the restoration of $`(n_i,t_i)\gt 1`$. Multiplication by $O(V/(LT^2))$ gives the error allowed in (D6).

The resulting contribution, after combining with the center terms, is

<p align="center"><img src="equations/068.svg" alt="VW_0\sum_{q,d}\frac{|Z_d|^2}{\ell} V_\ell ."></p>

This is admissible by (D5), since a given $\ell$ has at most $\tau(\ell)$ decompositions and $\tau(d)\le\tau(\ell)$.

## Separation at nonzero frequencies

Take $\delta=\epsilon/100$. Set

<p align="center"><img src="equations/069.svg" alt="H=x^\delta LT^2/V,\qquad F=U/Q,\qquad B=UR,\qquad C=URS ."></p>

By smooth decay, frequencies $`|h|\gt H`$ cost $O(x^{-100})$ in total, taking sufficiently many derivatives depending on $\epsilon$. If $`H\lt 1`$ we are done. Otherwise

<p align="center"><img src="equations/070.svg" alt="H=x^{\delta+o(1)}QR^2S^2/V,\qquad H/S\ll x^{-9\epsilon+\delta+o(1)} \tag{D8}"></p>

by (D1). In particular $S$ grows by a fixed power.

Fix $d$ and expand the two $\lambda$ factors. Their smooth decompositions have at most $\tau(d)^2=x^{o(1)}$ choices, which may differ in the two copies. Put $`t_i=r_i s_i`$ with scales $R,S$. Write $`n_1-n_2=fqd`$, where $`0\lt |f|\ll F`$. Given $`n_1,n_2,f,d`$, the variable $q$ is determined. Put

<p align="center"><img src="equations/071.svg" alt="b=n_2r_1,\qquad c=n_1t_2 ."></p>

Then $(b,c)=1$. The Fourier factor is $`\widehat w(hV/(\ell t_1t_2))`$. The corresponding exponential has exactly the form

<p align="center"><img src="equations/072.svg" alt="e\left(\frac{ahf\,\overline{bs_1}}{c}\right) e\left(\frac{ah}{\ell t_1t_2 n_1}\right). \tag{D9}"></p>

Indeed CRT gives inverses of $`n_1t_2`$ modulo $\ell t_1$ and $n_2\ell t_1$ modulo $t_2$. Apply reciprocity to the first fraction. In the term with denominator $c$, combine
$`-\overline{\ell t_1}+n_1\overline{n_2\ell t_1}`$ and use $`n_1-n_2=f\ell`$. All inverses used here exist, including modulo $c$, by the retained conditions. As usual modulus one gives the trivial phase.

Keep $s_1,h$ as the inner variables. Apart from $(s_1,ac)=1$, the weights in $s_1$ alone, and the interval constraint on $`r_1s_1`$, all support conditions are now external to this pair. The constraints on $q$ and the sign of $f$ can stay outside. The factor $`V/(\ell t_1t_2)`$ is $O(V/(LT^2))$ and separates multiplicatively.

First separate the interval on $s_1$ depending on $r_1$. Embed $1\le s_1\le2S$ in a cyclic group of order $`P\gt 2S`$, $P\asymp S$. The Fourier coefficient of any interval at $j$ is bounded by $O(1/(1+\min(j,P-j)))$ for $`0\le j\lt P`$. The sum of these majorants costs $O(\log x)$. For each common frequency its character is now part of the inner weight and the normalized coefficient can go outside.

On $[1,2]\times[-1,1]$ scale the two inner variables by $S,H$. The argument of the Fourier transform is $O(x^\delta)$, the remaining phase argument is $O(x^{\varepsilon+\delta})$, and the bounds persist for one derivative in either or both coordinates. The product therefore has mixed derivative and lower face norms $O(x^{2\varepsilon+2\delta})$. The two applications of the fundamental theorem of calculus represent it by common rectangular cutoffs with outer coefficients bounded by this same integrable majorant. Take the triangle inequality outside the whole sum after integration. This retains the reciprocal error as a weight.

Count $q$ first, then $`n_1,n_2`$ equal modulo $qd$ (here $U\gg qd$), then $`r_1,r_2,s_2`$. This gives $O(U^2R^2S)$ outer tuples. Each $b,c,f$ has only $x^{o(1)}$ preimages by divisor bounds. Cauchy and a nonnegative smooth majorant $g$ therefore bound the nonzero frequencies by

<p align="center"><img src="equations/073.svg" alt="x^{2\epsilon+2\delta+o(1)} \frac V{LT^2}\,UR\sqrt{S}\sqrt W,\qquad W=\sum_{0&lt;|f|\ll F}\sum_{\substack{b\ {\rm odd},c\\(b,c)=1}}g(b,c) \left|\sum_{\substack{s\sim S\ {\rm odd}\\(s,ac)=1}} \lambda_s\sum_{0&lt;|h|\le H}\nu_h e(afh\,\overline{bs}/c)\right|^2 . \tag{D10}"></p>

Fix the smooth factorization in each copy and the common Fourier and rectangle cutoffs before taking this square. The two bounded sequences incorporate the common cutoffs and are independent of $f,b,c$. Oddness follows from rough support. Use a bounded number of overlapping smooth bumps on $b\asymp B,c\asymp C$ supported strictly inside intervals of ratio two, with bounded derivatives in scaled coordinates. It suffices to prove $`W\ll x^{-6\epsilon}D_*`$, where $`D_*=U^2R^2S^3`$.

### Coefficients after squaring

Call the two copies $s,h$ and $t,j$. Write $k=ht-js,\ z=st$. The diagonal $k=0$ costs at most $x^{o(1)}BCFHS$ since $ht$ determines $j,s$ up to divisor multiplicity. Dividing by $`D_*`$ gives
$x^{\delta+o(1)}U^2R^2S/x\ll x^{-8\epsilon+\delta+o(1)}$.
For $k\ne0$ the phase is $`e(afk\,\overline{bz}/c)`$. Choose a common upper bound $Y\asymp FHS$ for $y=|fk|$ and put $Z=S^2$. Separate the signs (conjugate the negative sum) and split $z$ on scales comparable to $Z$. Collect a coefficient $b_{y,z}$ from these tuples, retaining $(z,a)=1$ in it and imposing $(bz,c)=1$ in the outer sum.

For every positive integer $v\le2Y$,

<p align="center"><img src="equations/074.svg" alt="\sum_{y,z}|b_{vy,z}|^2\ll x^{o(1)} (HS)^2 F/v . \tag{D11}"></p>

Indeed the choices of $s,t$ for $z$ and $f,k$ for $vy$ cost only divisor multiplicities by Cauchy. It remains to count two pairs of frequencies giving the same $k$ with the same $s,t$.

Fix $k\ne0$. Group by $d=(s,t)\mid k$. There are $O(HS/d)$ choices for $h,t$, then at most $x^{o(1)}$ choices for $j,s$ since $js=ht-k$ must be nonzero. For a fixed solution there are $O(1+Hd/S)$ choices for the second pair by the primitive step of the equation. Since $H\le S$, summing over $d\mid k$ gives at most $HSx^{o(1)}$ solutions. There are at most $x^{o(1)}FHS/v$ available $f,k$. Indeed $e=v/(v,k)$ divides $f$ and $v/e$ divides $k$. Both integers being counted are nonzero. This proves (D11) without a coprimality assumption on the two inner divisors.

### Applying the spectral estimate

We use [Lichtman, Theorem 1.8](https://arxiv.org/html/2309.08522v1#S1) as an external input. The five scales $(C,D,N,R,S)$ there are now comparable to $(C,B,Y,Z,1)$ respectively. Take congruence modulus one. For the final spectral variable use the single integer $2$ on $(1,2]$ and take the shift $2a$. Since $z$ is odd and $b$ is restricted to be odd, the new condition $(bz,2c)=1$ accounts precisely for this parity restriction together with $(bz,c)=1$. Reducing the inverse modulo $c$ shows that the phase is unchanged, including for even $c$.

Keep the cutoff in $c,b$ as above. In the three remaining variables insert smooth cutoffs equal to one on the integer support, with order $j$ derivatives $O_j(t^{-j})$ at argument $t$ (cut off below one and above the full range on the corresponding scales). These meet the derivative assumptions. All scales are polynomial, so the two small parameters of the cited estimate can be chosen to charge at most $x^{\epsilon/4}$ in the absolute bound. We use the Kim–Sarnak bound in the normalization of [Lichtman, §1], including the Ramanujan–Petersson bound at finite places required there. With spectral exponent $0\le\sigma\le\theta=\vartheta$ this bounds the off-diagonal contribution by $x^{\epsilon/4+o(1)}J$, where, writing $`b(v)=(b_{vy,z})_{y,z}`$, we may take

<p align="center"><img src="equations/075.svg" alt="\begin{aligned} J^2={}&amp;\sum_{\substack{v\mid(2a)^\infty\\v\le2Y}} (2av)^\sigma [C(Y/v+Z)(C+BZ)+aYZ]\|b(v)\|_2^2\\ &amp;+\left[C(CB\sqrt Z)^{2\sigma}(Y+Z)^{1-\sigma} (C+BZ)^{1-2\sigma}+B^2YZ\right]\|b(1)\|_2^2 . \end{aligned}"></p>

Absolute factors from changes of comparable scales are absorbed in the bound.

The Euler product gives $\sum_{v\mid(2a)^\infty}v^{\sigma-1}=x^{o(1)}$ since each factor is bounded and $2a$ has $o(\log x)$ distinct prime factors. We have

<p align="center"><img src="equations/076.svg" alt="Y/Z\ll x^{-8\epsilon+\delta+o(1)},\qquad C\le BZ\ \text{up to constants},\qquad xY=x^{\delta+o(1)}CBZ,\qquad B^2Y\ll CBZ."></p>

Thus (D11) gives

<p align="center"><img src="equations/077.svg" alt="J^2\ll x^{o(1)} [a^\sigma(CBZ+aY)+(C/Z)^{2\sigma}CBZ+B^2Y] Z(HS)^2F."></p>

Let $`M=\max(a^\theta,(UQ_3/Q_2)^{2\theta})`$. We have $`C/Z=UR/S\le x^{o(1)}UQ_3/Q_2`$. Use $M\ge1$ also when this last ratio is small. Hence the bracket is at most $x^{\epsilon+\delta+o(1)} MCBZ$. Finally

<p align="center"><img src="equations/078.svg" alt="\frac{(CBZ) Z(HS)^2 F}{D_*^2} = x^{2\delta+o(1)}\frac{U Q R^2 S^5}{x^2}."></p>

By (D1), $`J^2/D_*^2\ll x^{-14\epsilon+3\delta+o(1)}`$. Thus $`W\ll x^{-6\epsilon}D_*`$. Substituting into (D10) gives $x^{-\epsilon+2\delta+o(1)}U^2V/L$, as required in (D6). The spectral theorem itself and the standard large sieve used above remain external analytic inputs.

## A second spectral reduction with unrestricted dual weights

As a separate route to (D2) under (D1), consider the general sequence estimate in [Lichtman v1, Theorem 10.1, (10.1)–(10.3)](https://arxiv.org/html/2309.08522v1#S10) directly. This avoids the interval refinement of Theorem 10.2. We state the precise restriction we need, since the subscript in (10.2) as displayed does not by itself ensure the inverse exists. Set $q_0=1$, $t=0$, use the singleton $s=1$ at scale $1/2$, and take $r=z$. Sum over $(c,z)=1$, as in the change to $\gamma=cs\sqrt r$ in the proof there. We require the bound for this sum with both signs, uniform in the positive integer shift, with the polynomial losses displayed below. This formulation can equally be taken as a separate sufficient spectral hypothesis.

Enlarge the nonnegative square in (D10) by dropping the parity restriction on $b$ before expansion. The diagonal estimate and (D11) still hold. For a fixed sign the sum off the diagonal now has the form

<p align="center"><img src="equations/079.svg" alt="\sum_{y,z} b_{y,z}\sum_{(c,z)=1} \sum_{(b,c)=1}g(b,c)e(\pm ay\,\overline{bz}/c)."></p>

Take $g(b,c)=G(b/B,c/C)$ smooth and compactly supported on the indicated scales. With the Fourier transform in the first argument using the negative sign, Poisson summation on the reduced residue classes in $b$ gives the inner sum as

<p align="center"><img src="equations/080.svg" alt="\frac Bc\sum_{m\in\mathbb Z} \widehat G(mB/c,c/C) S(m\bar z,\pm ay;c)."></p>

Indeed changing the residue $b$ to $bz$ modulo $c$ gives precisely these arguments. This step allows even $c$.

At $m=0$ the Ramanujan sum costs at most $(ay,c)$. Summing first over $c\asymp C$ costs $O(C\tau(ay))$ by counting multiples of divisors. Hence this contribution is at most
$`x^{o(1)} B\sqrt{YZ}\|b(1)\|_2`$, already covered by the last term of $J^2$ above after squaring. Truncate at $|m|\le x^\delta C/B$ with arbitrarily small power error by rapid decay and the trivial estimate for complete sums. Split by sign and into dyadic pieces $|m|\sim D$, $y\sim E$, $z\asymp Z$. A negative $m$ is handled by reversing both signs in the Kloosterman sum. Partial end blocks are allowed by restriction of the sequences. After extracting $B/C$, the weight

<p align="center"><img src="equations/081.svg" alt="\frac Cc\widehat G(\pm mB/c,c/C)"></p>

has uniformly bounded derivatives of every fixed order in scaled coordinates on the block. Indeed repeated logarithmic derivatives in $c,m$ produce derivatives of the transform multiplied by powers of its first argument, which remain bounded by rapid decay. Split the $c$ support smoothly inside dyadic intervals if needed. The coefficients of the positive frequencies in each block may even be replaced, after completion, by any sequence of squared norm at most $2D$. This assertion concerns the truncated nonzero frequencies.

Write $P=aDE/C^2$ and $\mathcal B=(HS)^2F$. The precise special case of the cited estimate bounds the squared modulus of each such block, including the factor $B/C$, by a constant times

<p align="center"><img src="equations/082.svg" alt="\begin{aligned} \frac{x^{\epsilon/2} B^2D}{1+P/Z} \bigg[&amp; \sum_{\substack{v\mid a^\infty\\v\ll E}} (av)^\sigma(E/v+Z+P)(D+Z+P)\|b(v)\|_2^2\\ &amp;+(C\sqrt Z)^{2\sigma}(E+Z)^{1-\sigma} (D^{1-\sigma}+Z^{1-2\sigma})\|b(1)\|_2^2\bigg]. \tag{D12} \end{aligned}"></p>

Here we bounded the restricted coefficient norms by the full ones in (D11). The spectral prefactor in the squared bound is comparable to $C^4Z/(aDE+C^2Z)$. Multiplying by $(B/C)^2$ and by the squared frequency norm gives the prefactor in (D12) before the small power loss. All scales are polynomial, so choose the loss parameter accordingly.

We may suppose $H\ge1$. Then $S\gg x^{9\epsilon-\delta+o(1)}$ and $D\le x^\delta S$. For $0\le\sigma\le7/32$ we have

<p align="center"><img src="equations/083.svg" alt="D^{1-\sigma}/Z^{1-2\sigma} \le x^{\delta(1-\sigma)} S^{-1+3\sigma}\ll1 ."></p>

Also $E\ll Y\ll Z$, $D\ll Z$ and

<p align="center"><img src="equations/084.svg" alt="P\ll \frac{x^{1+\epsilon+\delta}Y}{BC} \ll x^{\epsilon+2\delta+o(1)}Z."></p>

Divide the bracket in (D12) by $1+P/Z$. The first term is then
$\ll x^{o(1)}a^\sigma Z(Z+P)\mathcal B$
by (D11) and the same Euler product bound as before. The second term is
$\ll x^{o(1)} (C/Z)^{2\sigma} Z^2\mathcal B$.
Since $B^2D\le x^\delta BC$, (D12) is at most

<p align="center"><img src="equations/085.svg" alt="x^{3\epsilon/2+3\delta+o(1)}M BC Z^2\mathcal B ."></p>

Dividing by $`D_*^2`$ as above gives
$x^{-27\epsilon/2+5\delta+o(1)}$. This allows the logarithmic number of blocks and proves the required estimate in (D10).

Thus the general spectral bound with the inverse convention specified above suffices on its own at the spectral step. The first proof uses the statement of Theorem 1.8 in version 1 directly. Both deductions still require a deep input on Kloosterman sums.
