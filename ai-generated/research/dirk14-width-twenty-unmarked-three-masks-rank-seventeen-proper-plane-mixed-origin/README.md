# Two proper local lines force the rank-seventeen origin after the fifth

**Exclusion.** Take the actual real ordinary width-20 order-14 repeated-exterior-terminal, cleared non-\(C(2)\), \(f_4=4\), nonzero-moving cell with invariant rank three, no irregular poles and \((e_6,e_7,e_8,e_9,e_{11})=(13,14,15,17,20)\). Assume \(K=M_4\cap U\) consists of **two genuine proper local lines**. After full causal local-class projection the weighted origin cannot precede the fifth distinct proper projected witness. Prior cuts cover origin before fourth, so the new exclusion is the full open interval between projected fourth and fifth, including the previously nonzero mixed cubic. Origin after fifth and the rank-seventeen non-proper-plane cases are not excluded.

## 1. A partial projection keeps the actual first origin to calibrate its head

The local geometry is exactly two proper pair differences spanning \(K\), and one exterior terminal pair with difference \(\eta_t\), so \(U=K+\mathbb R\eta_t\). The full causal projection sums each onto its last physical reflected representative. In the [true fifth-kernel theorem](../dirk14-width-twenty-unmarked-three-masks-rank-seventeen-fifth-kernel/README.md), \(Q_2(xV_3)=0\) because \(xV_3\) is anchored and its removed weight lies in \(K\). Thus the actual fourth and fifth projected diagonals are zero; the weighted origin cannot precede the fourth. Suppose it is strictly between fourth and fifth. Use
\[
 u=z_4,\quad r=z_5,\quad U_3=V_3,\quad V=V_4=(x-u)U_3,\quad
 H=x-r,\quad \ell(x)=a+b x .
\]
The [mixed paired-root normal form](../dirk14-width-twenty-unmarked-three-masks-rank-seventeen-paired-root-pencil/README.md) gives \(w_i=z_i V'(z_i)H(z_i)/\ell(z_i)\) for \(1\le i\le4\), no split proper head on the entire strict fifth prefix, \(\ell(r)\ne0\), and a nonzero cubic coefficient \(\kappa\).

Now project only \(K\), not \(\eta_t\), using the same causal sum on each proper pair, zero reinsertion, and the actual principal reflected operator. This leaves the first original reflected row \(s\) unchanged, including its original zero operator row, clock zero, nonzero scalar weight \(b_s\), and actual nonzero head \(w_s\). The other actual terminal row \(p\) is the retained weighted origin of the full projection; it is after the fourth here. On all proper rows the two projections have identical representatives, weights and heads. Their actual diagonal on the fourth proper witness is the same: for that proper column, both reinsert a unit vector at the same retained raw row, and both evaluate the same proper class sum. Thus the partial fourth is explicit too. All earlier zero-weight masks remain headless, and the strict fourth prefix of the partial projection sees only \(s\) and the first three distinct proper weighted labels, with no differing-head split.

On the partial projection the genuine scalar marked read on inputs of degree at most five and affine marks lies in \(h\mathcal P_2\) **at proper reads**, since the original error is in \(M_6=U+\alpha\mathcal P_2\), the only undeleted local line \(\eta_t\) is origin-supported, and the correction \(NK\subset M_5\) fits the same bound. For the partial strict-fourth cut choose unanchored \(\deg P\le5\), mark \(h q\), \(\deg q\le1\). Impose \(P(0)=w_s q(0)\) and \(P(z_i)=w_i q(z_i)\) at the first three proper labels. These are four constraints on eight parameters and make the input literally zero on every strict prefix row. Output vanishes through fourth by the explicit diagonal. The four proper primitive values have rank at most three. Projection of feasible pairs to \(P\) is injective, since all proper amplitudes are nonzero and \(q\) cannot vanish at three distinct points unless zero. Thus some nonzero \(P\) has primitive \(JP=x V g\), \(g\ne0,\deg g\le1\).

Put \(z_0=0,w_0=w_s\). At the four prefix knots \(z_0,z_1,z_2,z_3\), differentiation and division by \((xU_3)'(z_i)\) give
\[
                  \frac{q(z_i)}{(xU_3)'(z_i)}
                    =\frac{(z_i-u)g(z_i)}{w_i},\qquad 0\le i\le3 .
\]
At the original origin this is the exact \(P(0)=V(0)g(0)\) identity; no division by \(z_0\) is taken. The two barycentric sums for affine \(q\) imply the matrix with moments
\(n_j=\sum_{i=0}^3 (z_i-u)z_i^j/w_i\), \(j=0,1,2\), is singular. The full fifth kernel, on the other hand, gives moments \(S_j=\sum_{i=1}^4 z_i^{j+1}/w_i\) with \(S_1=r S_0,\ S_2=r S_1\). If \(S_0=0\), all three moments vanish and the barycentric nullspace on the four simple roots gives \(w_i\propto z_i V'(z_i)\), precisely \(\ell\) proportional to \(H\), already excluded by the mixed pencil. Thus \(n_1=(r-u)S_0\ne0,\ n_2=r n_1\). Singularity gives \(r n_0=n_1\), equivalently \(\sum_{i=0}^4(z_i-r)/w_i=0\). Comparing with the affine barycentric weights of \(xV\) now yields the **literal original terminal amplitude**
\[
                           -\frac r{w_s}=\frac{\ell(0)}{V(0)} .
 \tag{1}
\]
Here \(r,w_s,V(0)\ne0\), so \(\ell(0)\ne0\). No origin weight or choice of projection is being replaced.

## 2. An exact marked degree-three fourth read supplies the missing equation

Let \(R\) be the unique polynomial of degree at most three interpolating the four actual amplitudes \(w_i\) at \(i=0,1,2,3\). The unanchored partial input \(vR-h\) is literally zero on that strict prefix, by the four equalities including \(s\). The actual partial fourth is explicit. Its projected primitive error at proper coordinates is affine times the actual head: the scalar degree-three original error is in \(M_4\), the mark \(\alpha\) is in \(M_4\) so its image is in \(M_5\), and the partial \(NK\) correction is in \(M_5\). The extra \(\eta_t\)-component is invisible at proper reads, not presumed zero at an origin. Therefore with \(L_j x^i=x^i/(i+j)\),
\[
               \ell L_1 R=H D V'+F V,\qquad D,F\text{ affine},\quad F'=-4D'.
 \tag{2}
\]
The last slope is the leading \(x^5\) comparison since the left side has degree at most four. Separately, the interpolation including (1) gives
\[
           \ell R=H(xV)'+(d-5x)x U_3
 \tag{3}
\]
for some \(d\in\mathbb R\): both sides agree on the four roots of \(xU_3\), and the quotient of the difference has slope \(-5\) from the degree-five term.

In the prior mixed pencil the two anchored scalar reads give
\[
             \ell x L_2 U_3=H C V'+G V,\quad
             \ell L_2 V=H A V'+E V.
 \tag{4}
\]
The functions \(A,C,E,G\) are affine, \(G'=b/5-4C'\), and \(A(0)\ne0,\ C\not\equiv0\) were already earned. Apply \(x\partial+1\) to (2) and the first relation in (4), subtracting \(xb/\ell\) times each represented expression to account for differentiating \(\ell\). At an actual root \(z_i\) of \(U_3\), their respective weighted sources are \(\ell R=H x V'\) and \(\ell xU_3=0\), by (3). Multiply the first equation by \(C\) and the second by \(D\) and eliminate the \(V''\) term. The resulting identity is
\[
                   H(CD'-DC')+CF-DG-CH=0 .
 \tag{5}
\]
Indeed it is a polynomial of degree at most two, after factoring the nonzero \(xV'\) at those three actual simple proper roots. No \(C(z_i)\) or \(D(z_i)\) is divided out. Its leading \(x^2\) coefficient is \(-bD'/5-C'\), hence \(C'=-bD'/5\). If \(b=0\) this contradicts the prior genuine \(\kappa=b(A'/5-C'/6)-A'C'\ne0\). Therefore \(b\ne0\).

Put \(\beta=b/5,\ \Lambda=C+\beta D,\ \Gamma=G+\beta(F-H)\). The last two are constants by the paid slopes. Equation (5) becomes
\(\Lambda((D'-1)H+F)-\Gamma D=0\).
If \(\Lambda=0\), then \(D\not\equiv0\) because \(C\not\equiv0\) and \(\beta\ne0\); hence \(\Gamma=0\). Adding the two appropriate read combinations from (2) and (4) would then give \(\ell\mid\beta H V\). This is impossible: the actual linear \(\ell\) is nonzero at \(r\) and at every root of \(V\). Thus \(\Lambda\ne0\).

## 3. A quadratic would have three distinct roots and a nonzero origin value

Take \(S=xU_3+\beta R\), so \(L_1 S=x L_2 U_3+\beta L_1R\). The combinations just used read exactly
\[
 \ell L_1 S=H\Lambda V'+(\Gamma+\beta H)V,\qquad
 \ell S=(a+\beta d)x U_3+\beta H(xV'+V).
\]
At a proper root of \(U_3\), apply \(x\partial+1\) to the first identity and subtract \(xb/\ell\) times it. Its source is \(\ell S=\beta H x V'\). Compare with \(x\partial+2\) applied to \(\ell L_2 V=H A V'+E V\), with the same differentiation correction and source \(\ell V=0\) there. Multiply by \(A\) and \(\Lambda\) respectively and eliminate \(V''\). The result after dividing only by the nonzero \(V'\) is
\[
                    x\bigl(\Gamma A-\Lambda(HA'+E)\bigr)-\Lambda HA=0
\]
at each of the three actual proper roots of \(U_3\). The left side is a polynomial of degree at most two, hence identically zero. But its value at zero is \(\Lambda r A(0)\ne0\). This contradiction excludes the full mixed origin window in the true proper-plane subfamily. The earlier-origin cut cited in §1 therefore forces the only remaining placement after the fifth.

## Replay

Both modes check the actual partial Hankel calibration and the two polynomial eliminations using distinct exact implementations. The proper-plane geometry, causal/head budgets, and prior nonzero-cubic guards are pinned. The result neither folds an ordinary tableau nor claims a new global stage bound.
