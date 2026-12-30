[Zouge Mathematics 004](../README.md) · [← Section 6](06-channels.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md)

<a name="sec-gap"></a>

# 7. An application to gaps below one

The modulus $`B^{s-1}`$ in [(4.4)](04-fibres.md#fi-pencil) has an arithmetic
counterpart. We give the direct argument since it also explains why
the signs of the coefficients matter after polynomial interpolation.

Choose distinct integers $`t_1,\ldots,t_s`$, $`s\ge2`$, and put

```math
\gamma_i=\prod_{j\ne i}(t_i-t_j),\qquad
 \Gamma=\mathrm{lcm}_i|\gamma_i| .
```

For integers $`A,B`$ with $`B\gt 0`$ and $`n_i=A-t_iB\ge2`$,
put $`Q=\prod_i n_i`$. We look for nonnegative integer $`k_i`$
with $`\sum_i k_i/n_i\lt 1`$. The positive numerator
$`h=Q(1-\sum_i k_i/n_i)`$ is an integer.

<a name="gap-transfer"></a>

**Proposition 7.1.** Replace $`A`$ by $`\widetilde A=A+\Delta B^{s-1}`$, where
$`\Gamma\mid\Delta`$, and suppose all $`\widetilde n_i\ge2`$.
For every $`0\lt h\le\min_i\{n_i,\widetilde n_i\}`$ there is a bijection
between the two sets of representations of numerator $`h`$.
In particular, if the smaller of the two minimum positive numerators
is in this range, the minima agree.

*Proof.* Since $`Q/n_i\equiv\gamma_i B^{s-1}\pmod{n_i}`$, each number

```math
M_i=\frac{h+\gamma_i B^{s-1}k_i}{n_i}
```

is an integer. Partial fractions, or evaluation of the Lagrange
formula for the constant polynomial one, give
$`\sum_i1/(\gamma_i n_i)=B^{s-1}/Q`$.
Thus the sum condition is equivalent to $`\sum_i M_i/\gamma_i=B^{s-1}`$.
Keeping the $`M_i`$ fixed replaces $`k_i`$ by
$`\widetilde k_i=k_i+(\Delta/\gamma_i)M_i`$, still integral.
When $`\gamma_i\gt 0`$, nonnegativity on either side means $`M_i\ge1`$.
When $`\gamma_i\lt 0`$, it means $`M_i\le0`$.
Indeed a smallest denominator in either row occurs at the largest
$`t_i`$, where $`\gamma_i\gt 0`$. For $`\gamma_i\lt 0`$ the two
denominators are therefore strictly greater than $`h`$.
The sum is below one,
so the upper bounds $`k_i\lt n_i`$ follow. The inverse uses $`-\Delta`$.

 □

**Example 7.2.** With $`t_i=0,1,2`$, $`A=7`$, $`B=1`$, the vector $`(3,1,2)`$
has numerator one for denominators $`(7,6,5)`$. Its vector of
$`M_i`$ is $`(1,0,1)`$. Taking $`\Delta=2`$ gives $`(4,1,3)`$
for denominators $`(9,8,7)`$. The gaps are $`1/210`$ and $`1/504`$.

Suppose now that $`A,B\in\mathbb Z[T]`$ and the same inequalities
hold for all large integers $`T`$. Define

```math
n_i(T)=A(T)-t_iB(T),\qquad Q(T)=\prod_i n_i(T),\qquad
 \mathcal R=(Q/n_1,\ldots,Q/n_s,1).
```

The integer solutions of

```math
\mathcal R(k_1,\ldots,k_s,z)^t=Q-1,\qquad k_i,z\ge0
```

are precisely the representations with $`h=z+1`$.
The row has positive entries for large parameters, so
[(5.1)](05-period.md#pr-bounded) holds. Theorem [5.1](05-period.md#thm-period) with
$`E=\deg Q`$ supplies a period $`L_{\mathcal R}(E)`$ for the
vertex list. Minimizing $`z`$ over that list gives the minimum
positive numerator after adding one. On each residue class a finite
list of polynomials has an eventual ordering. Hence the minimum has
an eventual polynomial description on those classes, possibly with
a shorter period. This argument concerns the strict inequality throughout.

## Contributions and scope of review

ZougeKanade initiated the project, selected its direction and directed
the research. Zouge Mathematics is the project name. AI agents working
in OpenAI Codex developed the mathematical arguments, explored examples,
prepared the text and carried out internal checks. Kimi K3.2 Flash,
via OpenCode Go, gave two successive readings of an earlier draft.
The first used an unsigned copy. The second used the same text with
additional context and computational examples. We evaluated the
comments and revised the proofs. The reports concern the earlier
draft only. The work grew out of
research on reciprocal subsums. Earlier discussions of that problem
and the cited literature provide context. The statements here are
limited to their explicit hypotheses. No claim of priority, solution
of Erdős problem #312, independent human peer review or formal
verification is made.

<a name="refs"></a>

## References

<a name="ref-Shorted"></a>

**[1]** W. N. Anderson, Jr. and G. E. Trapp.
[Shorted operators. II](https://doi.org/10.1137/0128007).
*SIAM J. Appl. Math.* **28** (1975), 60–71.

<a name="ref-BallicoCossidente"></a>

**[2]** E. Ballico and A. Cossidente.
[On the homogeneous ideal of unreduced projective schemes](https://mathematica-pannonica.ttk.pte.hu/articles/mp07-1/mp07-1-131-146.pdf).
*Mathematica Pannonica* **7** (1996), 131–146.

<a name="ref-BTV"></a>

**[3]** A. Barg, I. Tamo and S. Vlăduţ.
*Locally recoverable codes on algebraic curves*.
[arXiv:1603.08876](https://arxiv.org/abs/1603.08876).

<a name="ref-Bober"></a>

**[4]** J. Bober, D. Fretwell, G. Martin and T. D. Wooley.
*Smooth values of polynomials*.
[arXiv:1710.01970](https://arxiv.org/abs/1710.01970).

<a name="ref-BGW"></a>

**[5]** T. Bogart, J. Goodrick and K. Woods.
*Parametric Presburger arithmetic: logic, combinatorics, and quasi-polynomial behavior*.
[arXiv:1608.08520](https://arxiv.org/abs/1608.08520).

<a name="ref-AH"></a>

**[6]** M. C. Brambilla and G. Ottaviani.
*On the Alexander–Hirschowitz theorem*.
[arXiv:math/0701409](https://arxiv.org/abs/math/0701409).

<a name="ref-DuursmaPark"></a>

**[7]** I. M. Duursma and S. Park.
*Coset bounds for algebraic geometric codes*.
[arXiv:0810.2789](https://arxiv.org/abs/0810.2789).

<a name="ref-Friedland"></a>

**[8]** S. Friedland.
*The Collatz–Wielandt quotient for pairs of nonnegative operators*.
[arXiv:1710.07402](https://arxiv.org/abs/1710.07402).

<a name="ref-Hu"></a>

**[9]** Y. Hu.
*Stable configurations of linear subspaces and quotient coherent sheaves*.
[arXiv:math/0401260](https://arxiv.org/abs/math/0401260).

<a name="ref-Mumford"></a>

**[10]** D. Mumford. *Abelian Varieties*.
Tata Institute of Fundamental Research Studies in Mathematics, vol. 5.
Oxford University Press, 1970.

<a name="ref-NagelTrok"></a>

**[11]** U. Nagel and B. Trok.
*Segre's regularity bound for fat point schemes*.
[arXiv:1611.06279](https://arxiv.org/abs/1611.06279).

<a name="ref-Shen"></a>

**[12]** B. Shen.
*Parametrizing an integer linear program by an integer*.
[arXiv:1510.01343](https://arxiv.org/abs/1510.01343).

<a name="ref-SilvermanAEC"></a>

**[13]** J. H. Silverman.
[*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6).
Second edition, Graduate Texts in Mathematics 106. Springer, 2009.

<a name="ref-Streng"></a>

**[14]** M. Streng.
[Divisibility sequences for elliptic curves with complex multiplication](https://msp.org/ant/2008/2-2/ant-v2-n2-p04-p.pdf).
*Algebra Number Theory* **2** (2008), 183–208.

---

[← Section 6](06-channels.md) · [Contents](../Manuscript.md#contents) · [PDF](../Manuscript.pdf) · [LaTeX](../Manuscript.tex) · [中文导读](../中文导读.md)
