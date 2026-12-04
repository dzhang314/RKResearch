# Eleven live suffix rows: the squarefree nonzero-alias common-factor cell

This continues the distinct fourteen-clock eight-row Cash–Karp inlet obstruction. There are eleven live suffix rows and no suffix helpers. Here the first adjoint is zero, the terminal clock is one, and the second-adjoint alias
\[
 uU_E-pW=\lambda L_{10}
\tag{1}
\]
is nonzero. Use the same true order profiles as in the relatively-prime packet. The active interpolation numerator \(u\) is squarefree, has no root at the old origin, midpoint, or endpoint, and shares a factor with \(W\). No exclusion of zero aliases, repeated roots, old-clock roots, or repeated physical clocks is intended.

## From aliases to at most four scalar moment slots

Let \(g=\gcd(u,W)\) be monic and write \(u=g u_0\), \(W=g W_0\). By (1) every root of \(g\) is one of the ten nonterminal live clocks. At such a root \(z\), the actual \(E(z)=0\) by the elementary weight equation \(b_iE_i=u/N_{11}'\). Hence \(g\) divides \(U_E\); write \(U_E=g Q\). After canceling \(g\) from (1), evaluation at \(z\) shows \(p(z)W_0(z)\ne0\) because \(L_{10}/g\) has no zero there. The terminal, midpoint and old endpoint are not roots of \(g\). The nonzero alias makes the two old selectors nonzero: a zero of \(p\) at one of those off-grid clocks would also be a zero of \(U_E\), violating (1).

Set \(m=s/2\). Since \(E(0)=E(s)=0\), \(Q(0)=Q(s)=0\). Write \(R=Q/[X(X-s)]\). The second-adjoint coefficients on the ten retained active clocks have denominators \(X(X-m)(X-s)L_{10}'(X)\), and numerator \(p(X)\). For every actual size-six branch difference \(\Delta\) with numerator \(v\) of degree at most four, the adjoint readings at the regular nonterminal live clocks (outside \(g\)) are
\[
 \ell_{1,i}\Delta_i
 =\frac{v(c_i)R(c_i)}
 {(c_i-m)u_0(c_i)L_{10}'(c_i)}.
\tag{2}
\]
Indeed \(\Delta_i=v(c_i)W(c_i)/u(c_i)^2\) there, and \(pW=uU_E\) on the nonterminal live nodes. The correction at each shared live clock \(z\), comparing its actual reading with the expression (2), is a fixed coefficient times \(v(z)\); this coefficient is zero precisely if
\[
 b_z Q(z)=\frac{p(z)u_0(z)}{N_{11}'(z)}.
\tag{3}
\]
There is no \(u_0\) pole at a shared clock, by squarefreeness.

For an off-grid root \(w\) of \(u_0\), call its coefficient absent if \(Q(w)=0\). For a shared live root \(z\) of \(g\), call its coefficient absent when (3) holds. In both cases the terminology refers to its coefficient in the exact partial-fraction adjoint formula, not to a zero output weight.

## The degree bound and old endpoint control

If \(\deg u\le2\), then \(\deg U_E=7\) is necessary. Otherwise use the allowed degree-at-most-three mark polynomial \(u(X)(X-m)\) against \(\boldsymbol\ell_1^\top\Delta\), for arbitrary \(\Delta\). This kills the active corrections, the old midpoint and the analytic denominators in (2). The remaining nonterminal sum is the barycentric sum of \(v Rg\), of degree at most eight if \(\deg U_E\le6\), so it is zero. The old origin contributes zero and the old endpoint contributes a nonzero multiple of \(\Delta(s)\), impossible for the extended bush. For \(\deg u=3\) no degree-seven hypothesis is needed.

For any actual \(\Delta\) with \(\Delta(s)=0\), the interpolation identity \(uU_\Delta=vU_E\) holds: both sides have degree at most eleven and agree at the ten live nonterminal clocks, origin and old endpoint. Hence \(\deg v\le \deg u+8-\deg U_E\) unless \(v=0\).

In the four allowed second-adjoint marks of such a \(\Delta\), replace (2) by the sum over all ten retained active clocks plus the corrections at \(g\). For each \(j=0,\ldots,3\), the rational function \(X^j vR/[(X-m)u_0]\) has polynomial part of degree at most \(j+5\le8\), by the preceding bound on \(v\). Thus its barycentric sum is exactly the partial-fraction contribution at \(m\) and at the roots of \(u_0\). Add the corrections at the shared live roots and the actual midpoint coordinate. There is no endpoint contribution for this \(\Delta\). The four marked equations therefore separate the at most four distinct positions \(m\) and the roots of \(u\) by Vandermonde, over the complex numbers if some off-grid roots are nonreal. It follows that \(v(w)=0\) at each root of \(u\) whose coefficient is not absent.

## The mixed tree pays a missing root, and two cannot be missing

The original mixed size-twelve condition is the regular active sum of \(vW_0/u_0\) against the barycentric weights \(1/N_{11}'(c_i)\), excluding the roots of \(g\), because the actual \(E\) is zero there. Its polynomial part has degree at most nine. For cubic \(u\), this uses \(\deg v\le4\) and \(\deg W\le8\); for degree at most two, it uses \(\deg U_E=7\) and the bound \(\deg v\le\deg u+1\), just established. Thus it is only a sum of residues at off-grid roots and corrections at shared live roots. Each coefficient multiplying \(v\) is nonzero: at off-grid roots \(W_0\ne0\) by relative primality with \(u_0\); at a shared live root \(W_0(z)\ne0\) follows from (1). With at most one absent root in the previous equations, this mixed equation forces \(u\mid v\).

It remains to rule out two or more absent roots. Let \(d\) be the product of the off-grid roots whose coefficients are absent, and put \(S=Q/d\). At the regular live nonterminal clocks, and at the shared live clocks whose coefficients are absent by (3), we have
\[
 b_i S(c_i)=\frac{p(c_i)(u_0/d)(c_i)}{N_{11}'(c_i)}.
\tag{4}
\]
The exceptional differences from this formula are a nonzero terminal correction (by (1), since \(u(1)g(1)d(1)\ne0\)) and possibly the shared live roots whose coefficients are not absent. Put \(k=\deg g+\deg d\), so \(\deg S\le7-k\) and the numerator in (4) has degree at most \(2+\deg u-k\).

If there are no shared live exceptions in (4), at least two absent roots imply \(k\ge2\). Testing (4) against \(P_6\), the barycentric numerator has degree at most nine, while \(S P_6\) has degree at most eleven and zero integral by orthogonality. Only the nonzero terminal correction remains, a contradiction. If there is a shared live exception, there can only be one (at least two other roots are absent and \(\deg u\le3\)). Then \(k=3\), \(\deg S\le4\) and the numerator degree is at most two. Test against \((X-z_*)P_6\) for the surviving shared clock \(z_*\). Again the full barycentric sum and the integral vanish, but the terminal correction is nonzero. This rules out two absent roots.

For every actual endpoint-zero \(\Delta\), we now have \(u\mid v\). The ratio \(v/u\) is affine: for cubic \(u\) use \(\deg v\le4\), for degree at most two use \(\deg U_E=7\). Equations (2) and the interpolation identity make the same affine relation with \(E\) hold at the old midpoint. The two exact endpoint-zero combinations from the ten-output packet therefore have affine ratios, both at midpoint and at the first two active rows. Midpoint and first active row have no suffix taps. The first ratio calibrates to \(X\), forcing the second active row's only suffix tap to be zero; the second ratio then agrees with the genuine quadratic \(X(2X+1)/3\) at three distinct clocks. The contradiction closes this squarefree nonzero-alias cell.
