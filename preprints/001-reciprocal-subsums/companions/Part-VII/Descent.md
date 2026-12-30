# Supplementary scalar schedules

This supplement specifies the comparisons implemented in [descent.py](descent.py). The argument in Section 6 takes the small-rank estimate Z as an input. The supports and offsets are stated in Section 6 and built into [verify.py](verify.py). The main check runs independently of this supplement. The additional comparisons here test a proposed choice of parameters upstream of that estimate. **No implication from the schedules to the arithmetic bound is proved.**

## Format

In each block of [descent.json](descent.json), divide the four integers in `x` by $`10^8`$ to obtain the left and right endpoints, offset $`c`$ and relaxed exponent $`a_0=1.81538`$. Divide the two entries of `p` by $`10^6`$ to obtain $`S,B_0`$. The fields `N` and `k` give the largest degree and final pure test degree. Read `y` in order. All fractions in the replay are exact.

| Interval | Offset | Updates | Final degree |
|---|---:|---:|---:|
| .044 to .051 | .0800 | 198 | 36 |
| .051 to .056 | .0785 | 1,014 | 36 |
| .054 to .056 | .0778 | 884 | 34 |
| .056 to .064 | .0790 | 1,445 | 27 |
| .064 to .071 | .0800 | 718 | 27 |

Write $`T_0=7p/2+c`$, $`r=1-p`$ and $`P_j=1+\lfloor j(1-p_{\min})/a_0\rfloor`$. The parent indices are fixed over the interval. Use real units in the following description. Initialize $`d_1=-1,d_2=0`$, then $`d_j=d_{P_j}+1`$ through degree 48. Each record has the form $`(m,g,J,t,\ldots)`$ where $`g`$ is in millionths. Before lowering $`d_m`$ to $`g`$, compute shortest path costs $`h_0=0`$ and

```math
 h_i=\min_{1\le z\le \min(i,48-m)}
       (h_{i-z}+d_{m+z}-g).
```

## Two comparisons

For a pure test of degree $`k`$ and vector $`e`$, put $`u_1=0,\ u_2=(1-S)T_0-p`$. For $`3\le j\le k`$ require $`pe_j\lt T_0`$ and set

```math
 u_j=T_0-p-pe_j+(1-S)u_{j-1}+S u_{j-2}.
```

Test $`u_k\gt 2r`$. When $`J=0`$, use $`k=t`$ and $`e_j=\min(d_j,g+h_j)`$ for $`j\ge3`$. After all records use the block's final degree with $`e=d`$.

When $`J\gt 0`$, read $`t`$ and the next integer as $`s,\alpha`$ in millionths, followed by $`M`$ degrees $`k_i`$. Set $`q=P_m-1`$, $`\lambda=p(d_{m+1}-g)`$ and $`R=T_0-p-pd_{q+1}-M\lambda`$. Start with $`u_0=0,\ u_1=R/(1+s)-ph_1`$, then put

```math
 u_j=R-ph_j+(1-s)u_{j-1}+s u_{j-2}\quad(2\le j\le J).
```

For each $`1\le i\le M`$ use $`L_i=R-p+(M-i)\lambda`$, $`v_1=0,\ v_2=(1-s)L_i`$, and $`v_j=L_i-pd_j+(1-s)v_{j-1}+s v_{j-2}`$ through $`k_i`$. Check that $`u_J+\sum_i(L_i+v_{k_i})\gt 2(mr-qa_0)`$. The code also checks feasibility of the parameters. For positive $`\alpha`$ the auxiliary iteration consumes $`(1-p-T_0)/p`$ in chunks of size at most $`B_0`$, adding $`w(s+\alpha\psi)`$ to a running value $`\psi`$ initially zero for each chunk $`w`$. This iteration is monotone in the amount consumed, whose minimum is at the right endpoint.

After either comparison, set $`d_m=g`$, sweep upward taking minima with $`1+d_{P_j}`$, then downward taking minima with $`d_{j+1}`$ for $`j\ge3`$. The check does not infer any new rank bound from this assignment.

## Widths and scope

The arithmetic width would be $`mr-qA`$, where $`A=118/65`$. On the part where it is nonnegative it is at most $`mr-qa_0`$. The scalar comparisons extend affinely over each full interval. The program checks both endpoints and the clamped cut $`1-qA/m`$. Negative values in this extension have no interpretation as physical widths. Any argument on the negative side needs its own rank estimate. There are 406 strictly interior zeros of the relaxed width and 350 of the actual width, counted with multiplicity over the mixed records.

The smallest mixed difference, multiplied by $`10^{14}`$ and rounded down once at the end, is 11,487,920. Rounding down inside the computations can give a smaller certified lower bound. Neither count measures a gain in the final exponent.
