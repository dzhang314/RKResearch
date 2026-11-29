# An exceptional arithmetic fourth is impossible for an ordinary fifth

Consider the real strict ten-stage order-eight SDIRK one-dirty-first, nine-distinct, eight-ordinary plus one actually reverse-live silent chart. Suppose the nine-site reverse numerator is quadratic, the mixed numerator is cubic, the **arithmetic front** is used, and the actual extra silent stage is 6 or 7. **The entire exceptional cubic fourth-clock law is impossible**, whatever the actual fifth clock. The argument is exact over characteristic zero. This is an exclusion of a complete fourth-clock subchart; the unrestricted real interval remains **10–11**.

Use the [ordinary signed and calibrated fifth construction](../sdirk-eight-quadratic-pure-cubic-star-six-seven/README.md#the-genuine-weighted-fifth-quartic-and-the-two-complete-star-head-laws) up to, but not including, the subsequent star split. The [shared-root proofs](../sdirk-eight-quadratic-pure-cubic-one-shared-all-placements/README.md) already exclude all quadratic-denominator common roots. For \(Y=X/\gamma\) and \(t=1/\gamma-1\), take \(S(Y)=(t+1)^3L_3(Y/(t+1)),\ L(Y)=(t+1)^4L_4(Y/(t+1))\); the actual normalized profile is \(S/T\). Now \(A=2+v,\ B=3+2v,\ m=(1+3v)/2,\ v^2=2\). With physical \(2,3,4,5,10\) all ordinary, the three-head calibration \(F=\Delta T\) is well-defined and the true ordinary fifth satisfies the reconstructed quartic \(U(y)=0\). Set \(P_2=(\Delta S-FH_4)/[(Y-A)(Y-B)(Y-s)]\). The [two actual arithmetic fifth reads](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth) supply \(M_\nu=E_\nu P_2+P_\nu F=0\), \(\nu=A,\tau\), and the quadratic necessary cross \(Q_5=0\). This uses the genuine fourth pivot \(D(s)\ne0\), not a nonzero fifth amplitude slope. All formulas are regenerated from the corresponding actual front in arithmetic_head.py.

In the notation of those reads let \(J(s,y)=R_\tau A_1-R_A B_1\) and \(r_s(s,y)=\kappa(s+y-6-2v)\), \(\kappa\ne0\). Their comparison is \(J(h_5-H_4(y))+r_s (y-A)(y-B)(y-s)=0\). Write \(C_3(s)\) for the **monic** normalization of \(J(s,6+2v-s)\), exactly cubic over \(K=\mathbb Q(v)\). The subset \(J(s,y)=0\) is necessarily on this fourth law, but its converse is not assumed. In particular **no substitution \(y=6+2v-s\) is made** in the following exclusion. Every regular fifth above a root of \(C_3\) is included.

For each \(Z=M_A,M_\tau,U\) form the fixed fifth Sylvester \(R_Z=\operatorname{Res}_y(Q_5,Z)\), in grades \((2,3),(2,3),(2,4)\). Reduce its coefficients modulo the monic \(C_3(s)\). Each remainder has fourth grade two. Let
\[
       N_Z(t)=\operatorname{Norm}_{K/\mathbb Q}
        \operatorname{Res}_s(C_3,R_Z\bmod C_3).
\]
The fourth Sylvester uses fixed grades \((3,2)\). A finite common fifth root forces the first Sylvester to vanish even if its leading coefficient drops. A finite fourth satisfying the cubic forces the second Sylvester to vanish, even if its remainder's leading coefficient vanishes. Neither cubic irreducibility, generic squarefreeness, nor an actual guessed fourth embedding is required. Taking the product with its \(v\)-conjugate preserves necessity.

The three **original rational** projection degrees are exactly \(156,156,252\). The gcd of the first two is degree 108, and its gcd with the ordinary-weight projection is **one over \(\mathbb Q[t]\)**. This contradiction does not require an integrality assumption on any unknown. As a second check both monic final parents retain their full degrees at 1129 and 3001 with gcd one.

The factor that can now be removed in the complementary arithmetic search is explicit. On any still-physical head put \(B_*=J P_2+r_s F\). Then \(B_*(y)=Q_5(y)=0\), and the source verifies the exact polynomial identity
\[
 \operatorname{Res}_y(Q_5,B_*)=
      (s-A)^2(s-B)^2 C_3(s)\,H(s,t),\qquad
 (\deg_s H,\deg_t H)=(11,18).
\]
The first two gaps are nonzero by actual chronological distinctness; the full cubic is now nonzero by the separate proof above. Thus **the full monic cubic, once**, may be divided, with its intersections already covered. No individual factor of an observed residue polynomial is used to separate this component. No claim for the remaining \(H=0\) is needed for this independent checkpoint.

Run **fixed.py** with python-flint 0.9.0 for all original-field computations, this literal factor identity, and the two complete final Bezout checks. **direct.py** rebuilds \(C_3\) from actual precursor amplitudes at trial zero and one at 3001, for both embeddings. At every one of its three geometric roots it rebuilds all three true fifth resultants by sampling the terminal parameter and reconstructing the degree-26/26/42 polynomials before checking their joint gcd. It does not read precomputed parent or Jacobian coefficients. The [stock Lean receipt](../../lean/RKCert/ReviewedNative/SDIRK8PureCubicArithmeticExceptionalFourth.lean) checks the actual full degree-108/252 Bézout identity at 1129 on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The tableau and projection derivation remains source-level. --graph DIR selects the original fifth-graph helper in an out-of-tree checkout.
