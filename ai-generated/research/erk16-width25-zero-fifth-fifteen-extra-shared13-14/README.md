# A shared earlier seed excludes extra stages thirteen and fourteen

Consider the original strictly explicit width-25 ordinary order-sixteen
tableau with pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\) in rooted
grade (size minus one), actual zero fifth fit, and fifteen reflected
seed labels on fifteen singleton physical seed sites.
Let \(e\) be the unique nonseed/nonblind/nonterminal row, and
assume it is **nonorigin**. Work over a field with \(16!\ne0\)
and the nonzero upper primitive from the
[nonorigin lower chronology theorem](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md)
(in particular characteristic zero or \(103\)).
If an **earlier physical singleton seed shares the numerical
clock of the extra row**, then \(e\) is neither **13 nor 14**.
The unshared stage-14 case is outside this proof.

## 1. The missing-model identity determines the constant blind read

By the pinned lower chronology all eight blind rows precede \(e\).
If \(e=13\) or \(14\), the original origin and exactly \(k=3\)
or \(4\) other original singleton seed rows thus exhaust the
remaining prefix. Let \(r_1,\ldots,r_k\) be their forward
clocks divided by \(u=c_e\ne0\). These are distinct and nonzero.
Exactly one of them is \(1\), say \(r_j=1\), because the
sharing assumption concerns an earlier physical singleton,
not a second seed having the same seed label as another seed.

The
[original singleton seed profile](../erk16-width25-zero-fifth-fifteen-singleton-extra/README.md)
gives the actual \(F_7\) seed line \(w\) with \(w=Q(y)\) on
the seeds, \(w_e=w_t=0\), and \(Q(\xi)\ne0\) at the
extra's reflected label \(\xi=1-u\). Put
\(q(X)=Q(1-uX)\), \(q_j=q(r_j)\), and write \(h\) for
the restriction of \(Q(y)-w\) to the literal blind carrier
\(\mathcal H\), extended by zero outside. Then
\[
               Q(y)-w-h=Q(\xi)e_e+Q(0)e_t                 \tag{1}
\]
as a statement on actual physical coordinates.
On the blind carrier the row of \(e\) is \(\tau_e\ell\),
with \(\tau_e\ne0\), and the earlier provider row on a blind
axis \(e_g\) reads \(\tau_e\ell(e_g)P_j(c_g/u)\), where
\(P_j=a_j+b_jX+z_jX^2\).
This uses the actual \(F_5\) common kernel of
\(\ell,\ell C,\ell C^2\) and \(A F_5\subset F_6\).
The dual moments in \(F_6\) and \(F_7\cap\mathcal H\), with
advances in \(F_7\) and \(F_8\), give
\(z_j=z q_j\) and \(b_j=(b_0+b_1r_j)q_j\), respectively,
because the
[true \(F_8\) seed span](../erk16-width25-single-step-zero-fit-seven-seeds/README.md)
is \(\operatorname{span}(w,Cw)\).

Apply \(A\) in (1) at each earlier seed row. The right side
is zero because \(e,t\) are both strictly later. With
\(I_a\) denoting the coefficientwise integral from 0 to \(a\),
the true primitive for \(Q(y)=q(c/u)\) then gives
\[
                    (Ah)_{s_j}/u
                         = I_{r_j}(q)+q_j L(r_j)             \tag{2}
\]
for a common affine polynomial \(L\): input exponents zero
through five have vanishing defects there, exponent six
has the genuine \(F_7\) line, exponent seven the genuine
\(F_8\) two-mark line, and \(Aw\) also lies in \(F_8\).
At \(e\) the true stage order eight and strictness in (1)
give \((Ah)_e/u=I_1(q)\ne0\), the nonorigin upper primitive.
Using the blind row formula to compute the left side of
(2), its \(a_j\) coefficient is
\(\tau_e\ell(h)/u=(Ah)_e/u=I_1(q)\); the other two
coefficients are affine in \(r_j\) times \(q_j\).
Consequently
\[
                    a_j=\frac{I_{r_j}(q)}{I_1(q)}
                                 +q_j L_1(r_j)               \tag{3}
\]
for another common affine \(L_1\). This comes from the
actual two-axis gap (1); a hypothetical equal-clock
ordinary copy is not substituted for the earlier provider.

## 2. The shared numerical row reduces the moment rank to two

Put \(W=X\prod_{j=1}^k(X-r_j)\), and test \(f=Wg\)
for \(\deg g\le6-k\), so the test has degree at most seven.
Every earlier physical seed input gives zero in \(f\)
and \(P_jf\). The extra row's true primitive determines
the blind moments through degree seven; in \(P_j f\)
its unknown degree-eight and degree-nine errors use only
\(b_j[X^7]f+z_j[X^6]f\) and \(z_j[X^7]f\).
The earlier seed primitive errors at input exponents six
and seven are in the actual \(F_7\) and \(F_8\) seed
lines, so all these additions are affine in \(r_j\)
times \(q_j\). Thus the genuine comparison gives
\(I_{r_j}(Wg)=a_j I_1(Wg)+q_j(B_0(g)+r_j B_1(g))\).
Substitute (3) to obtain
\[
 I_{r_j}(Wg)
   =\frac{I_{r_j}(q)}{I_1(q)}I_1(Wg)
                            +q_j\bigl(C_0(g)+r_j C_1(g)\bigr).
                                                               \tag{4}
\]
At the earlier *physical* provider sharing numerical ratio \(1\),
\(I_{r_j}(Wg)=I_1(Wg)\) and \(q_j=Q(\xi)\ne0\).
Hence \(C_0(g)+C_1(g)=0\) for every \(g\).
Equation (4) now bounds the rank of the map
\(g\mapsto (I_{r_j}(Wg))_{j=1}^k\) by **two**:
its values are combinations of the two columns
\((I_{r_j}(q))_j\) and \((q_j(r_j-1))_j\).

The actual rank is at least three in both cases. Any kernel
element gives \(T(X)=I_X(Wg)\) of degree at most eight with
double roots at \(0\) and every distinct \(r_j\). For
\(k=3\) the domain has dimension four and these eight root
multiplicities force \(T\) to be a scalar multiple of \(W^2\);
thus the kernel has dimension at most one (the map
\(g\mapsto T\) is injective by differentiation). For
\(k=4\) the domain has dimension three and the ten root
multiplicities force \(T=0\), hence \(g=0\).
Both contradict the rank-two upper bound without any
numerical sorting, extra arithmetic, or positivity.

Together with separate proofs for lower positions, this
exclusion may be used for a uniform lower cutoff only
in their common domain. The unshared \(e=14\) case
remains distinct.
