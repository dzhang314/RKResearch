# The fourth high mark cannot vanish in the fully live cubic-adjoint F12 chart

This is a restriction on an actual cardinal actuator on distinct, off-old raw clocks. It is **not** an order-twelve exclusion. In the F12 chart the high primitive enters first at size eight, and its fourth marked read by the first adjoint has total order thirteen. The restriction does not rule out a coincident clock, an unused raw output site, a missing donor direction, or a different scalar adjoint.

Let \(T=1-X\), \(I(P)=\int_0^1P\), and \(J_j\) be the monic orthogonal polynomials for the positive weight \(XT\). Let \(P_2\) be the monic quadratic of any two distinct roots of \(J_5\), \(Q_3=J_5/P_2\), and \(K_6\) the actual old six-site monic nodal polynomial. Use seven distinct raw clocks, the final clock \(1\) and six other clocks \(c_0,\ldots,c_5\), none an old label. Assume every raw ordinary mass \(\lambda_i\) is nonzero. Put \(R_6=\prod_{i<6}(X-c_i)\). The actual first adjoint is \(\eta_i=\chi\lambda_i T(c_i)Q_3(c_i)\), \(\chi\ne0\). These hypotheses include a true \(\eta\) obtained from the strict raw block; the argument requires only its resulting entries.

For the true seven raw cardinals \(\kappa_i\), assume the two actual lower primitive polynomials \(L_x,L_y\), and the high \(L_h\), span \(XP_2\mathbb R[X]_{\le2}\). Their **original** actuators are \(V_i(L)=I(\kappa_i L)/\lambda_i\). Assume the fourth lower reads \(\eta C^3 V(L_x),\eta C^3 V(L_y)\) and all four actual bush reads \(\eta C^jK_6(c)=0,\ j=0,1,2,3,\) vanish. There are no positivity assumptions on any masses, or on \(c_i\).

If the fourth high read also vanished, all three primitive fourth reads would vanish. The corresponding cardinal-integrand polynomial is the remainder of \(X^3 TQ_3\) on the seven raw clocks, namely \(T(X^3Q_3-R_6)\). Modulo \(Q_3\), put \(U=\operatorname{rem}_{Q_3}(X^3Q_3-R_6)\) of degree at most two. The omitted \(Q_3\)-multiple has cofactor of degree at most two, because \(X^3Q_3-R_6\) has degree at most five; its integrals with all three primitive polynomials vanish by \(XT\) Jacobi orthogonality. Thus simultaneous vanishing gives
\[
 I(XT\,P_2 U F)=0\qquad(F\in\mathbb R[X]_{\le2}).
\]
This forces \(U=0\): \(P_2 U\) is a combination of \(J_3,J_4\) by orthogonality and its degree bound. At the two distinct roots \(x,y\) of \(P_2\), the monic three-term recurrence
\(J_5=(X-\tfrac12)J_4-\tfrac{2}{33}J_3\) gives distinct ratios \(J_3/J_4\). The denominators \(J_4(x),J_4(y)\) are nonzero: consecutive monic orthogonal polynomials cannot share a root, as the three-term recurrence with strictly positive backward coefficients iterates any common root down to \(J_0=1\). Thus a nonzero combination cannot vanish at both \(x,y\). For the symmetric pair \(P_2=X^2-X+p\) the direct determinant has the additional exact check
\[
 \det\big[I(XT P_2 X^{i+j})\big]_{0\le i,j\le2}
  =\frac{(7p-1)(42p^2-14p+1)}{444528000}
  \equiv\frac{42p-17}{80681832000}\pmod{66p^2-18p+1}.
\]

From \(U=0\), \(Q_3\mid R_6\). Thus at most three nonterminal entries of \(\eta\) can be nonzero. All four original bush reads impose a weighted Vandermonde system on those entries after multiplying by \(K_6(c_i)\). The raw clocks are distinct and off-old, so \(K_6(c_i)\) is nonzero; the Vandermonde kills every potentially live \(\eta_i\). But the three remaining raw clocks are outside \(Q_3\) and different from \(1\), so their ordinary raw weights must be zero, contrary to the true cardinal actuator guards. Therefore the fourth high read cannot vanish on the asserted all-live chart. No assertion is made about an alternate normalization that can cross the zero-weight boundary.

## Replay

With Python 3 and SymPy:

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B replay.py | cmp - replay.log
