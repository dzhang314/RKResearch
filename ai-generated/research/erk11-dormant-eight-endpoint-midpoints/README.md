# Neither calibrated midpoint is an opposite scalar endpoint

**Scope.** Use the fully guarded ordered-field, all-live ordinary ERK11 equality chart at seventeen stages, with two half-clock carriers, both true seventh boundaries, unequal nonendpoint widths \(a,b\), \(d=1-b\), \(q=10,n=12\), and both full active plateau pairs. Dormant physical **8** shares \(s\) with active 9; row 10 is at distinct interior nonendpoint \(z\). Both endpoint and plateau \(Q\) values, geometric slopes/ports, derivative cross, both temporal contents, the actual \(\eta\), and the opposite plateau affinities are live. This note excludes \(a=2\) and \(b=2\) separately. These are the **fixed calibrated midpoint** aliases, not every possible coincidence of an active singleton with an opposite scalar endpoint.

## 1. The actual midpoint and the literal ordinary weights

The true left normalized calibration cubic has factor \(X-a/2\). In its own coordinate \(Y=1-X\), the right normalized cubic has factor \(Y-b/2\). Thus \(a=2\) places the left calibrated midpoint at \(X=1\), the opposite ordinary endpoint, and \(b=2\) places the right calibrated midpoint at \(X=0\). These are not the already-excluded outer active clock \(z=0,1\). The shape equations on these singletons read
\[
  a=2:\quad 2Q(1)=P(1),\qquad
  b=2:\quad 2Q(0)=P_R(0).
\]
The two statements follow respectively from \(f_L(1)=1/2\) and the right own-profile value \((1-0)^2(0-d)/b=1/2\).

The actual compensated ordinary conditions remain valid in the presence of this endpoint alias. For \(x=0,1\), the polynomial \((\Omega Q)/(X-x)\) is paid without any division by the opposite cubic at \(x\). Subtract the polynomial Lagrange sum on all ten active labels as in the literal-weight audit. If an active singleton shares this scalar endpoint, its extra summand is exactly \(\Omega'(x)k_x P(x)^2\), since its ordinary share obeys \(b_{\rm alias}Q(x)=k_xP(x)^2\); the two terms cancel before the particular endpoint weight is isolated. In particular no formula uses \(D_s(0)^{-1}\) or \(D_s(1)^{-1}\). The two full plateau laws use the already measured \(V_a,V_d\) and have the rank-safe reduced form \(\lambda N_x=T_x\), requiring no individual pair weight or charge pivot.

## 2. Two exact univariate fields, no bivariate projection needed

The two fixed-width specializations \(\Pi(2,b)\) and \(\Pi(a,2)\) have exact degrees 84 and 98, respectively, and each is **irreducible over \(\mathbb Q\)**. This is checked by complete exact factorization of the reconstructed first-pool polynomial, not by assuming irreducibility follows from irreducibility in two variables. Thus each branch has only one entire width field and no other affine fibre.

| Fixed width | Whole field degree | Full simple \((p,a,b,F')\) | Measured \(Q\) in increasing coefficients | Reduced ordinary left/right | Common-\(\lambda\) determinant |
|--|--:|--|--|--|--:|
| \(a=2\) | 84 | \((59,2,39,41)\) | \(20,33,16,51,47\) | **33,19** | 27 |
| \(b=2\) | 98 | \((43,27,2,32)\) | \(34,36,18,5,13\) | **32,4** | 10 |

In the first row \(F'\) is taken in \(b\), in the second in \(a\). A simple full-degree local root of the primitive monic irreducible field equation gives an embedding of the entire \(\mathbb Q\) width field. All used denominators are units there. The fixed other width is exactly 2, so there is no second conjugacy or partial common-root issue to resolve. Any true necessary equality in that field would remain zero in this reduction, contrary to the displayed ordinary residuals. This reasoning eliminates every characteristic-zero root in the corresponding field, not just that residue pair.

For completeness the \((\lambda,N_a,T_a,N_d,T_d)\) residues are \((57,9,8,6,28)\) and \((14,33,0,34,42)\). In the second row the left \(\mu_a-f_a\nu_a\) reduces to zero, so a reconstruction dividing by the left two-state charge would be invalid at this place. The reduced law never divides by that charge and still rejects. No conclusion about exact vanishing of that charge is made.

Both fixed midpoint aliases are excluded on this ordered equality chart. Opposite scalar endpoints being roots of the *other quadratic factors* in the calibration cubics remain separate. This is not an unrestricted numerical stage improvement.

## Replay and formal scope

Run **python3 -B replay_erk11_dormant8_endpoint_midpoints.py** with python-flint 0.9.0. The source is standalone and cache-free (2.766 seconds in the checked run). Core Lean checks the endpoint alias scalar cancellation over arbitrary commutative rings and the two exact residue scores on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. Actual tableau and whole coefficient-field transfers remain mathematical/exact-computational.
