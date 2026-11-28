# Mixed-count disjoint \((2,1)\): the two forward D reads have nonzero scale coefficient

Use the [mixed-count disjoint setting](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-equal-scale/README.md) over an arbitrary characteristic-zero field. The actual forward prefix is S,D,D; the actual other end has one later D and one later S. Its D label is different from the two forward D labels. The earlier packet permits \(\lambda\ne1\); \(\lambda\ne0\) is automatic for the genuine reverse residual scale. This packet excludes loss of the forward two-D scale coefficient, and supplies the paid equations for the regular continuation.

## Actual clocks and exact cubic graph

Keep diagonal-one axis \(y=x-1\) with literal endpoints \(0,H\) and \(m=1+H/2\ne0\). Let \(u\) be the actual forward second offset, \(p=u\). The arithmetic (A) forward phase has \(q=2u\), paid \(f_p=k(u)/2,\ f_q=N(u)/(2D(u))\); the star (S) phase has \(q=2-u,\ f_p=f_q=k(u)/2\). Both literal star orders use their own actual second offset. Let \(r\) be the third D, observed in the genuine opposite orientation. With \(v=H-r\), the later S is \(t=H-\tau(v)\), \(\tau(v)=2v,v/2,2-v\) for reverse A2,A3,star. Write \(\rho_r,\rho_t\) for their own-axis paid defects. The actual tap guards are those in the [first-three formulas](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-share-rank/README.md#physical-coordinates-and-all-nine-types), not numerical regularity assumptions.

Fit the true affine \(F_*\) through \(L_3/L_4\) at \(p,q\), which are distinct with \(L_4(p)L_4(q)\ne0\). Form the exactly divided cubic
\[
 M(y)=\frac{D_{\rm ax}(L_3(y)-F_*(y)L_4(y))}{(y-p)(y-q)},\qquad
 D_{\rm ax}=(q-p)L_4(p)L_4(q).
\]
Its leading coefficient is nonzero by the genuine quadratic graph. Its constant \(m_0=M(0)\) and terminal value \(M_H=M(H)\) are nonzero because the actual factorization is
\[
 M(y)=2m_0(1-y/r)\,R(y),\quad
 R(0)=1/2,\quad R(H)=\lambda/2 .
\]
Here \(r\ne0,H\) by distinct literal clocks. Thus the exact necessary graph rows are
\[
 M(r)=0,\qquad
 \lambda m_0(r-H)=M_H r,\qquad
 (r-H)M(t)-2(r-t)M_H\rho_t=0 .
\]
The latter is just the true later reverse S equation \(R(t)=\lambda\rho_t\), with no evaluation at an unidentified mate. No splitting of the graph quadratic is assumed.

## Exact two-D scale coefficient and all its ranks

Let \(P(y)=y(y-H)\), \(T=\lambda A_2\), \(\beta=B\lambda\), and write
\[
 R_{\rm lin}(y)=\tfrac12+(\lambda-1)y/(2H),\qquad
 C_{\rm lin}(y)=2L_4(0)((1-y/H)\lambda+y/H).
\]
The endpoints determine the affine part of \(T\) as \(C_{\rm lin}-\beta R_{\rm lin}\). At a known forward D \(x=p,q\) with measured \(f_x\), its deviation from this line is
\[
 A_x-\beta K_x,\quad
 A_x=\lambda L_4(x)/f_x-C_{\rm lin}(x),\quad K_x=f_x-R_{\rm lin}(x).
\]
At either reverse read \(x=r,t\), use its known \(\rho_x\), with \(A_x=L_4(x)/\rho_x-C_{\rm lin}(x)\), \(K_x=\lambda\rho_x-R_{\rm lin}(x)\). All of these are paid \(T\) equations. Any quadratic with the given endpoints has deviation a common scalar times \(P(y)\). Consequently, with
\[
 J_x=P(p)A_x-P(x)A_p,\qquad \Delta_x=P(p)K_x-P(x)K_p,
\]
we have \(J_x=\beta\Delta_x\) at \(q,r,t\).

The forward two-D coefficient \(\Delta=\Delta_q\) is affine in \(\lambda\) with leading coefficient \(pq(q-p)/(2H)\ne0\), regardless of the curvature of \(R\). If \(\Delta=0\), it fixes the exact scale
\[
 \lambda_0=1-\frac{2H[P(p)(f_q-1/2)-P(q)(f_p-1/2)]}{pq(q-p)} .
\]
For star this is \(1+H(2-H)\). Now \((\lambda_0m_0-M_H)r=\lambda_0m_0H\ne0\) recovers \(r\) rationally in \(H,u\) without a missing slope branch. The independently necessary remaining rows are
\[
 M(r)=0,\quad J_q=0,\quad
 (r-H)M(t)-2(r-t)M_H\rho_t=0,\quad
 J_r\Delta_t-J_t\Delta_r=0 .
\]
The last holds also if both remaining \(\Delta\)'s lose rank. Thus no \(\beta\)-pivot is assumed on the zero-\(\Delta\) side. On \(\Delta\ne0\), the regular equations instead are \(\Delta J_r-J_q\Delta_r=\Delta J_t-J_q\Delta_t=0\), before any division.

## Exact zero-rank classification

Clear only actual denominators and true guards at their first use. Project \(J_q\) in \(u\) against \(M(r)\) and the two rear rows, retaining nonzero projections; take their gcd in the *single* remaining coordinate \(H\). The primary guarded degrees are \(197\) for arithmetic forward and \(48\) for star forward.

| Actual front/rear phase | Extra projected degrees used | Common \(H\) support and exact lift |
|---|---|---|
| A/A2 | 602 | Unit gcd |
| A/A3 | 299 | Unit gcd |
| A/star | 299,266 | Only \((H-2)^2\); the exact linear \(u\)-gcd lies on forbidden \(3u-2=0\) |
| S/A2 | 144,200 | Quartic to power 12; exact \(u\)-gcd unit |
| S/A3 | 72,200 | Same quartic; exact \(u\)-gcd unit |
| S/star | 72,56 | Same quartic; exact \(u\)-gcd unit |

The quartic is proportional to \(H^4-12H^3+64H^2-128H-64\). The exact field gcd checks cover every extension of these fields. The proof uses no modular heuristic or real sign.

Run `SYMPY_GROUND_TYPES=flint python check_rank_loss.py` with SymPy 1.14/python-flint 0.8. The [Lean scalar gates](../../lean/RKCert/Research/SDIRKEightDirtySevenBothSingletonMixedDisjointRank.lean) verify the curvature cancellation and third-D recovery identities, not the full tableau ingress or projection. The six regular nonzero-\(\Delta\) phases still remain outside this exclusion; there is no numeric stage interval change.
