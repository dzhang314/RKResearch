# The noncanonical raw at the later Q-clock cannot be stage 16 when honest Q is in the final pair

**Statement.** Assume a real strictly explicit width-19 tableau of ordinary order 12 on the [original protected neutral complementary four/four, paired nonliteral chart](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-nonliteral/README.md). The early raw pairs are at 4/5 and 6/7. The four distinct values on the later positive \(Q\)-fibre include **no** canonical \(w=P(q)\) peer. Assume \(hA\ne0\) and that the honest score \(H\) at \(q\) is among the final two positive interior scores. Then the third, late, noncanonical raw \(R\) at \(q\) cannot be original stage 16.

The proof uses the strict order of the actual tableau. First the column at 16 fixes the reflected slope. Depending on which side of the first honest score the exterior raw lies, the remaining obstruction is either one quadratic-interpolation identity or a pair of incompatible polynomial conditions. This excludes a placement, not width 19.

## 1. The actual column at \(R\) fixes the slope

The [exterior-17 final-pair argument](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-seventeen-final-q/README.md) rules out a raw after the penultimate positive score. Thus stages 17 and 18 are the honest scores \(H,D\), where \(D\) is a \(P\)-score. Write \(S,L\) for those two stages in physical order, and write \(y,x\) for their respective reflected clocks. The two remaining \(P\)-scores are \(C_1<C_2\); \(I\) is the exterior raw; \(a\) is the first positive honest score. Write \(s_j=1-c_j\), with
\[
 t=s_H=s_R,\qquad z=s_I,\qquad u=s_{C_1},\qquad v=s_{C_2},\qquad d=s_D .
\]
The five clocks \(z,u,v,d,t\) are distinct. All six coordinates \(R,I,C_1,C_2,H,D\) have nonzero \(h_j\); \(h_a=k_a=0\). The nonzero true first-score taps \(K_j=A_{j,a}\) at the four other honest scores and the relation \(R>a\) are earned in [the original first-score argument, §1](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-stationary-final-q/README.md). Use normalized entries \(\widehat A_{ij}=h_i A_{ij}/h_j,\ \widehat b_j=b_j/h_j\) on these six coordinates. Then \(\widehat h_j=1\) and \(\widehat\gamma_j=(\widehat b_j s_j^2+1)/2\), where \(\gamma=(bY^2+h)/2\). For \(a\) use scale 1, not \(h_a\). As in the linked derivations, \(Y\) denotes the diagonal matrix of reflected clocks.

From \(hA=h\tau(Y-x)\), \(bYA=\gamma\), and \(bY^2A=bY^3/3+hE(Y)\), the [adjacent-suffix identities](../erk12-nineteen-protected-four-four-neutral-complementary-nonstationary-tail-law/README.md) give
\[
 \chi=1+2\tau(y-x)/x,\qquad
 h_L=-b_Lx^2,\qquad \chi h_S=-b_Sy^2,\qquad
 E(s)=s/3+\tau(2y/(3x)-1)(s-x).
\]
Thus \(\chi\ne0\). In the actual raw column \(R=16\) the only contributing successors are \(S,L\): stage 19 contributes to none of these rows. Let \(B_S,B_L\) be their normalized \(bY\)-contributions. Then
\[
 B_S+B_L=1/2,\qquad yB_S+xB_L=E(t),\qquad
 -yB_S/\chi-xB_L=\tau(t-x).
\]
Elimination gives \(\Delta t=N\), where \(\Delta=1-2\tau+2\tau(\tau+1)y/x\) and \(N=\tau y(2\tau-1)\). Since
\[
 \Delta y-N=y(1+\tau)\chi,\qquad
 \Delta x-N=x+(3y-2x)\tau ,
\]
the only possible \(\tau\) is \(-1\) if \(H=S\), or \(-x/(3y-2x)\) if \(H=L\). In the latter case a zero denominator would force \(x=0\), impossible. Both \(h_D\) and \(h_H\) are now fixed field constants. We have used no equation evaluating \(z\) as if \(I\) were 16.

## 2. Which interpolation conditions must hold?

Normalize the late \(q\)-loading as in the [first-score and selector calculation](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-seventeen-final-q/README.md#2-a-loading-that-removes-the-slope-from-the-forward-data):
\[
 M=h_H K_H+h_R A_{R,a},\qquad
 \mu=h_HK_H/M,\qquad \lambda=1-\mu .
\]
Here \(M,\mu,\lambda\) are nonzero. The three moment equations at \(a\) say that the measure with masses \(h_{C_i}K_{C_i},h_D K_D,M,h_I A_{I,a}\) at \(s_{C_i},d,t,z\), respectively, annihilates \(1,s,s^2\). These equations remain true for \(hA\ne0\): the affine correction and the \(K\) terms vanish at \(a\).

Use the actual selectors \(Z_6,Z_7\) with normalized values \(\lambda,\mu\) at \(R,H\), respectively, and negative Lagrange cardinal coefficients for evaluation at \(t\) at the compensating nodes \((z,u,v,d)\) and \((z,v,d)\), respectively. Both vanish at the remaining sites. In particular \(\widehat Z_{7,C_1}=0\) and \(\widehat Z_{6,C_1}\ne0\). Their scalar models \(P_6,P_7\) interpolate the **unnormalized** values at the seven honest nodes. The earned grade-seven and grade-eight trace identities give \(AZ_6-JP_6\in G P_0,\ AZ_7-JP_7\in G P_1\) on those nodes, with \(G=JF,\ J\) integration from zero, \(F\) the monic product over the honest nodes other than 1. The scalar interpolation functionals used below are therefore explicit: at an honest node \(\xi\) subtract \(G(\xi)JP(a)/G(a)\) from \(JP(\xi)\) for the first calibration, and subtract \(G(\xi)\) times the affine interpolant of \(JP/G\) at \(a,C_1\) for the second. In either case add back the same interpolation of the **actual** values \(AZ/G\).

In the \(h\)-normalized coordinates, let
\[
 r_{k,j}=\sum_i\widehat\gamma_i s_i^{\,k-1}\widehat A_{ij}
               -\widehat\gamma_j s_j^k/(k+2),\qquad k=2,3 .
\]
The true rows lie in \(K+hP_k\). A single polynomial of degree at most \(k\) therefore has values \(r_{k,C_1},r_{k,C_2},r_{k,D},r_{k,I}\) at the four indicated clocks and \(\lambda r_{k,R}+\mu r_{k,H}\) at \(t\). The weighted combination cancels the \(K\)-component; it does **not** identify the two individual reads.

Once the earlier internal taps into a column \(j\) are fixed, its \(S,L\) taps are determined by \(bYA,bY^2A\) (since \(x,y\) are distinct nonzero and the two weights are nonzero), then its \(R\) tap by \(hA\). Subtract all actual earlier internal contributions on each row. The last-pair tap is \(\widehat A_{L,S}=-x\widehat\gamma_S\); the replay checks \(\widehat A_{R,R}=0\) after solving the actual \(R\)-column. This procedure determines only necessary entries and conditions.

## 3. The exterior precedes the first score

In this order stages 12–15 are \(I,a,C_1,C_2\). Now \(A_{I,a}=0\) by strictness. The three first-score moments fix \(M,h_{C_1},h_{C_2}\): if \(L_j\) denotes the cardinal at \(j\) on \((u,v,t)\), then
\[
 M=-h_D K_D L_t(d),\qquad h_{C_i}K_{C_i}=-h_D K_D L_{s_{C_i}}(d).
\]
The reverse-direction tap \(A_{a,I}\) need not vanish. To see why it does not affect the computation, put \(w=A_{a,I}/h_I\). For the first calibration at \(C_i\) denote the subtracted-model value by \(F_i(P)\) and the coefficient of the \(a\)-advance by \(f_i=G(c_{C_i})/G(a)\). For the second calibration at \(C_2\) denote these by \(G_2(P)\) and \(g_0,g_1\), the coefficients of the \(a,C_1\) advances. The normalized \(C_1\leftarrow I\) tap divided by \(h_{C_1}\) is \(F_1(P_6)/\widehat Z_{6,I}+f_1 w\). The normalized \(C_2\leftarrow I\) tap divided by \(h_{C_2}\) is \(G_2(P_7)/\widehat Z_{7,I}+g_0 w+g_1\widehat A_{C_1,I}/h_{C_1}\). Hence the first-calibration read at \(C_2\) gives
\[
 \widehat A_{C_2,C_1}
 =h_{C_2}\frac{F_2(P_6)-g_1F_1(P_6)
      -(\widehat Z_{6,I}/\widehat Z_{7,I})G_2(P_7)}
        {\widehat Z_{6,C_1}}.
\]
Indeed \(f_2=g_0+g_1 f_1\), so the \(w\)-terms cancel exactly. All selector divisors used here are nonzero by distinctness. Subsequent residuals on \(C_1,C_2,R,S,L\) use no tap into \(I\), which is earlier than all of them.

Take the quadratic through the three required \(k=2\) values at \(d,t,u\). Its value at \(v\) must be \(r_{2,C_2}\). The exact field computation in before.py, with indeterminate \(z\), clears denominators and removes only factors \(z-u,z-v,z-d,z-t\), all nonzero. The remaining difference is a **nonzero constant** in each of the fifteen Lobatto orientations and both choices of \(H\). Thus no exterior clock can satisfy this order.

## 4. The exterior follows the first score

Here \(a=12\), and stages 13–15 are \(I,C_1,C_2\) in chronological order subject to \(C_1<C_2\). If \(C_1,C_2,I\) is the order, both \(P\)-scores precede both late raws; this is already excluded by the [two earlier \(P\)-scores corollary](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-seventeen-final-q/README.md). In the other two orders take the two unknowns \(z\) and \(U=M(t-z)/[h_D(d-z)]\). Set \(H_j=h_j(s_j-z)/[h_D(d-z)]\). The moment equations in §2 give \(H_D=1\) and
\[
 H_{C_i}=-\frac{U(t-s_{C_{3-i}})+K_D(d-s_{C_{3-i}})}
                       {K_{C_i}(s_{C_i}-s_{C_{3-i}})} .
\]
These two affine functions and \(U\) are nonzero. Thus the actual \(h_{C_i}\), \(\mu,\lambda\) follow rationally from \(z,U\). No numerical value is assigned to either.

The \(a\)-advance now vanishes. In order \(I,C_1,C_2\) the grade-six comparison at \(C_1\), then the grade-seven and grade-six comparisons at \(C_2\), determine the three true internal taps in that order; use the observed \(C_1\)-advance in grade seven. In \(C_1,I,C_2\), grade six at \(C_1\) gives a scalar equation instead; the two \(C_2\) comparisons determine its two earlier taps. The remaining tap \(\widehat A_{I,C_1}\) occurs in the \(C_1\) quadratic residual with coefficient \((z-t)/2\), because the two raw sites \(I,R\) have zero ordinary weight and normalized \(\widehat\gamma=1/2\). The residual at the interpolating clocks \(z,d,t\) does not involve that column. Consequently the \(k=2\) identity at \(C_1\) determines the tap, dividing only by \(z-t\).

For either order, form the degree-two interpolant of the \(r_k\)-values at \(z,d,t\) and subtract it from the values at \(u,v\). For \(k=2\) both residuals must vanish; for \(k=3\) their quotients by \((s-z)(s-d)(s-t)\) must agree. For \(I,C_1,C_2\), call the two quadratic residuals and this cubic comparison \(f_1,f_2,f_3\). For \(C_1,I,C_2\), use the first scalar forward equation for \(f_1\), and keep the quadratic residual at \(C_2\) and the cubic comparison for \(f_2,f_3\).

After clearing denominators, remove only factors dividing powers of \(U,H_{C_i},z-u,z-v,z-d,z-t\). These are all guarded. In the first order form \(\operatorname{Res}_z(f_1,f_2)\) and \(\operatorname{Res}_z(f_2,f_3)\); in the second \(f_1\) is already independent of \(z\), so retain it and \(\operatorname{Res}_z(f_2,f_3)\). Removing the same guarded \(U\)-factors gives polynomials of degrees 15 and 13, or 3 and 8, respectively, in \(U\). All polynomials in \(z,U\) and both eliminations are computed in characteristic zero in the degree-eight Lobatto splitting field; the eliminations use actual Sylvester determinants. In all sixty orientations/orders the pair specializes at \(w=44\bmod479\) with both degrees preserved and gcd 1. Thus its characteristic-zero Sylvester determinant in \(U\) is nonzero. This contradicts the required common root; it does not rely on reducing a putative real tableau modulo 479.

**Replay.** Python 3 and python-flint 0.9.0. Arithmetic imports are the pinned sibling files listed in PUBLIC_DEPENDENCIES.tsv. The fifteen field-symmetry representatives cover all 120 physical fixed-clock assignments. In the scripts C,B stand for \(C_1,C_2\); H or D in the second output column identifies the penultimate score.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B before.py | diff -u before.expected.txt -
    python -B after.py | diff -u after.expected.txt -

This is a written proof with exact arithmetic replays, not a Lean certificate or an improvement of the unrestricted real ERK12 stage interval.
