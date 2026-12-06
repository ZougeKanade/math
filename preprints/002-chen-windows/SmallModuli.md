# Uniform small-modulus estimates after a prime cutoff

[Full PDF](Manuscript.pdf) · [LaTeX source](Manuscript.tex) · [Display equations](displays.tex) · [Paper and supporting files](README.md)

The proof below makes the constants in the first-column condition independent of the roughness threshold, even outside the scale used in the manuscript. It applies the logarithmic derivative after imposing both restrictions. The initial suggestion to deduce the Möbius estimate by splitting the von Mangoldt variable came from an internal reading by a second Codex reviewer.

## Character estimate

Write $\chi$ for a nonprincipal Dirichlet character modulo $q$. The starting input is the classical Siegel–Walfisz theorem for the von Mangoldt function with primitive characters. In particular, for every integer $A\ge0$,

<p align="center"><img src="equations/130.svg" alt="|V_\chi(t)|\le D_A q\,t/(\log t)^A,\qquad V_\chi(t)=\sum_{n\le t}\chi(n)\Lambda(n),\quad t\ge2. \tag{S1}"></p>

All sums start at one. For any arithmetic function $h$ use $`V_h(t)=\sum_{1\le n\le t}h(n)\Lambda(n)`$ at every real endpoint, with an empty sum equal to zero. To see the stated uniformity, use the trivial bound $t\log t$ for $`q\gt (\log t)^{A+1}`$ and for a bounded initial range, increasing the constant there. Otherwise the primitive character inducing $\chi$ is nonprincipal and its conductor is at most $q$. Apply Siegel–Walfisz with exponents $A+1$. Restoring the excluded prime powers costs at most $(\log t)(\log q)/\log 2$, absorbed by (S1).

Let $z\ge0$, $d\ge1$ and

<p align="center"><img src="equations/131.svg" alt="g(n)=\chi(n){\bf1}_{P^-(n)&gt;z,\ (n,d)=1},"></p>

where the roughness condition at one is vacuous. This is completely multiplicative and 1-bounded. Then

<p align="center"><img src="equations/132.svg" alt="|V_g(t)-(V_\chi(t)-V_\chi(\min(z,t)))| \le (\tau(d)+\sqrt t)\log t. \tag{S2}"></p>

Indeed the removed powers above the cutoff have base dividing $d$ or base at most $z$ with exponent at least two. In the latter case the base is at most $\sqrt t$. Each base contributes at most $\log t$.

Use (S1) at the second endpoint when it exceeds $2\sqrt t$ and the trivial estimate $2\sqrt t\log t$ otherwise. Since $(\log t)^{A+1}\ll_A\sqrt t$, (S2) gives

<p align="center"><img src="equations/133.svg" alt="|V_g(t)|\le D W\,t/(\log t)^A,\qquad W=q\tau(d), \tag{S3}"></p>

for some $D$ depending only on $A$ and (S1).

## Logarithmic derivative

Take $f=g$ or $f=g\mu$, and $s=1$ or $-1$ respectively. The corresponding identities $`\log=1*\Lambda`$ and $`\mu\log=-\mu*\Lambda`$ give

<p align="center"><img src="equations/134.svg" alt="f(n)\log n=s\sum_{md=n} f(m)g(d)\Lambda(d)."></p>

The letter $d$ within convolution sums is a dummy variable. Write $M(t)=\sum_{n\le t} f(n)$. We prove the following uniform implication for any such identity with $|s|=1$, $|g|,|f|\le1$ and any $W\ge1$ fixed as the endpoint varies. Under (S3) there is $C=C(A,D)$ such that

<p align="center"><img src="equations/135.svg" alt="|M(x)|\le C W x/(\log x)^A\qquad(x\ge2). \tag{S4}"></p>

Fix $\delta=1/(16\cdot4^A)$ and take $C\ge\max(1,32(2/\delta)^A D)$. Increase $C$ to handle a bounded initial range by $|M(x)|\le x$. We use strong induction on $N=\lfloor x\rfloor$, simultaneously for all $x$ with that integer part. Write $L=\log x$, $\ell=\log N$, $y=N^\delta$ and $U=CW/L^A$. We may require

<p align="center"><img src="equations/136.svg" alt="2\le y\le\sqrt N,\quad L/2\le\ell,\quad 8(1+4^A)\le L,\quad L^A\le\sqrt x."></p>

For $`\sqrt N\le t\lt N`$ the induction hypothesis gives $|M(t)|\le Ht$ with $H=4^A U$. For $t\ge y$, (S3) gives $|V_g(t)|\le Ft$ with $F=U/32$. The second inequality uses $\log t\ge\delta L/2$. Splitting the logarithmic derivative at $d=y$ and summing to $N$ gives $s$ times

<p align="center"><img src="equations/137.svg" alt="\sum_{d\le y}g(d)\Lambda(d)M(N/d) +\sum_{m\le N/y} f(m)\{V_g(N/m)-V_g(y)\}."></p>

The first sum costs at most $2HN\log y$. Its $d=1$ term vanishes, and
$\sum_{d\le y}\Lambda(d)/d\le2\log y$ follows by summing $\log n$ to $y$ and using $\lfloor y/d\rfloor\ge y/(2d)$. The second sum costs at most $2FN(1+\ell)$ by the harmonic bound.

Finally $\ell M(N)$ equals the logarithmically weighted sum plus
$`\sum_{1\le m\lt N}M(m)\log(1+1/m)`$. Each summand costs at most one up to $\sqrt N$, then at most $H$. Consequently

<p align="center"><img src="equations/138.svg" alt="\ell |M(x)|\le 2HN\log y+2FN(1+\ell)+\sqrt N+HN."></p>

The first two terms are each at most $UN\ell/8$. Also $\sqrt N\le Ux$ and $(1+4^A)Ux\le Ux\ell/4$. This closes (S4), with room to spare.

## Residue classes

On a dyadic block $(U,2U]$, $U\ge2$, restrict to any further interval. Compare two reduced classes modulo $q$. For $q\le(\log U)^j$ use orthogonality and (S4) at precision $2j$. The principal character cancels. Dividing by $\varphi(q)$ pays for all characters and the factor $q$ costs at most $(\log U)^j$. At the two prefix endpoints one may clip to the block and take integer parts, whose logarithms are at least $\tfrac12\log U$. For larger $q$ each class contains $O(1+U/q)$ integers. Averaging the second class now gives, for either $a_n=1$ or $a_n=\mu(n)$,

<p align="center"><img src="equations/139.svg" alt="\left|\sum_{\substack{n\in I,\ P^-(n)&gt;z\\(n,d)=1}} a_n\left({\bf1}_{n\equiv b\bmod q}- \frac{{\bf1}_{(n,q)=1}}{\varphi(q)}\right)\right| \ll_j \frac{U\,\tau(d)}{(\log U)^j}"></p>

for every reduced $b$, with constant independent of $z,q,d,I,U$. Partial summation permits the logarithmic variable on the same block at cost $O(\log(2U))$.
