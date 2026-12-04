# Singular Jacobi pencil is impossible in the anchored five-clock quintic

Let \(J\) be the monic quintic and \(H\) the hull of the five distinct original living offseed clocks, including the actual unit terminal. Assume the original hull has the zero anchor and
\[
              G=JH/[X(X-1)]
\]
is monic of degree eight, orthogonal to degrees through five for the positive weight \(X(1-X)\) on \([0,1]\). Let \(p_k\) be the monic orthogonal polynomial of degree \(k\) for that weight. In either of the following two original cases, \(G\) cannot be divisible by \(p_7\).

* Literal live zero origin: \(H\) has the physical clock order \(0,a,c,b,1\), and the actual stopped moments are \(\int_0^a XJ=0\) and \(\int_b^1(1-X)J=0\).
* Literal seed origin: \(J=XQ_4\), none of the live offseed clocks is zero, \(a\) is the first of them and \(b\) is the last nonunit. The available stopped moments are \(\int_0^a XQ_4=0,\ \int_0^a X^2Q_4=0\) and \(\int_b^1 X(1-X)Q_4=0\).

These are all valid in the [invisible seventeen-site quintic](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-quintic-invisible-profile/README.md) by the true degree-five and degree-six ports established in the [masked-port note](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-invisible-masked-ports/README.md); no degree-seven error is assumed zero. The live-origin case also transfers to the separate [lower-capacity seed-only eighteen-site quintic](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-quintic-endpoints/README.md), using only its already established ordinary stopped pair.

## Fixed-root calculation

If \(p_7\mid G\), write \(G=(X-z)p_7\). Its seven fixed roots are distinct, by positive-weight orthogonality. In the literal live-origin case,
\[
                    G=J(X-a)(X-c)(X-b).
\]
If the moving factor belongs to the physical cubic, \(J\) is a selection of five fixed roots and at least one of \(a,b\) is fixed. All 42 possible left and 42 possible right fixed-root tests are nonzero. If the moving factor belongs to \(J\), write \(J=(X-z)Q_4\). All of \(a,c,b\) are fixed roots and the other four form \(Q_4\). The two scalar stops require a common \(z\), so their \(2\times2\) determinant on the constant and \(z\) coefficients must be zero. All 210 ordered triples have nonzero determinant.

In the seed-origin case,
\[
                    G=Q_4\,H/(X-1).
\]
If the moving factor belongs to the physical quartic, \(Q_4\) is a selection of four fixed roots and at least one of \(a,b\) is fixed. All 105 possible left and 105 possible right tests are nonzero. If the moving factor belongs to \(Q_4\), write \(Q_4=(X-z)Q_3\). At the fixed first live clock \(a\), the two left equations require \(L_2-zL_1=L_3-zL_2=0\), where \(L_j=\int_0^a X^jQ_3\). All 140 choices have \(L_2^2-L_1L_3\ne0\). Selecting root positions rather than distinct values allows coincidence of the moving factor with another root inside a single factor throughout.

All checks are exact. The replay verifies the rational moments defining \(p_7\), and at the prime 1033 it splits into seven distinct roots \(207,235,353,517,681,799,827\). All integral and fixed-polynomial coefficient denominators are units at that prime. In the characteristic-zero splitting field, at any prime above 1033 the seven monic roots are integral and reduce to the seven distinct displayed residues. Every characteristic-zero test would reduce to its corresponding residue test. Thus nonvanishing of the complete finite tests proves nonvanishing in characteristic zero; this is not a floating-point claim.

## The payable pivot in the remaining nonsingular case

The hull has the form \(G=(X-\alpha)p_7+\beta p_6\) by orthogonality and the monic three-term recurrence. The fixed-root proof implies \(\beta\ne0\). Neighboring monic orthogonal polynomials are relatively prime (by the recurrence with nonzero subdiagonal coefficients). No root \(x\) of \(G\) can therefore satisfy \(p_7(x)=0\). Writing \(\rho=p_6/p_7\), for two distinct physical root clocks \(a,b\) one has
\[
              \rho(a)\ne\rho(b),\qquad
              \beta=\frac{b-a}{\rho(a)-\rho(b)},\qquad
              \alpha=a+\beta\rho(a).
\]
Thus both denominators in this two-clock parametrization really are nonzero on any remaining physical tableau. In the live-origin case the third physical root \(c\) is a root of the explicit monic sextic \(G/[(X-a)(X-b)]\), and \(J\) is its monic synthetic quotient by \(X-c\). The nonsingular branch is not excluded by this packet.