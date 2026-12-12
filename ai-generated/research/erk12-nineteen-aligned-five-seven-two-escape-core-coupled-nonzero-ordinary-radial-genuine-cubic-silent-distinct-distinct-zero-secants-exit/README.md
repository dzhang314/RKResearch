# The zero late-secant leader is impossible in the silent generic harmonic cubic

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core, assume \(Bv\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0,\ M_3=XM_2\) for genuinely quadratic \(M_2\), silent literal origin, and distinct clocks in both actual pairs \(6,7\) and \(8,9\). For true cubic harmonic \(H\) with leftover root \(r\ne2\), the leading coefficient \(l=D'-a\zeta\) of the [original late-secant polynomial](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-parameter-reduction/README.md#2-a-coefficient-comparison-using-only-the-original-base-rows) is nonzero. This excludes the full zero-leader exception retained in the [finite-scale projection](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md#1-obtain-a-safe-head-formula-before-using-any-square), not the \(l\ne0\) generic scale points. The unrestricted real ERK12 interval is still **19–20**. This is a written exact arithmetic proof, not native Lean.

## 1. At zero leader both actual old heads are polynomial

Keep the original paid notation \(Q=(X-S)(X-L)=X^2-eX+j\), \(f=X^2(2-X)\), \(g=V-f\), \(J_1=a(X-r)\), \(\xi=(e-2)/j\), \(\gamma=20-8e+3j\), and \(Z=\zeta(X-2)+\gamma/4\). The true eighth and ninth clocks \(y,z\) are distinct nonzero untapped base clocks with \(g(y)g(z)\ne0\). Their actual sum and product give
\[
             \mathcal T=X^2-(2+\xi\pi)X+\pi,\qquad \pi=yz,
 \qquad XD-J_1 Z=l\mathcal T .
\]
Their clocks never meet \(S,L\), in fact without the zero-leader hypothesis. If \(\pi=j\), then \(\mathcal T=Q\); the original lower marker \(Dg=(X-1)QJ_1\) makes the nonzero affine \(D\) vanish at two distinct roots. If \(\pi\ne j\), subtracting the quadratics gives \((\pi-j)(1-\xi X)\). For \(\xi=0\) this is a nonzero constant; otherwise \(\xi^2 Q(1/\xi)=1-2\xi=Q(2)/j\ne0\). Neither possible case permits a shared root.

Now suppose \(l=0\). Since \(a,r\ne0\), the constant coefficient gives \(c=ar(\gamma/4-2\zeta)=0\), so \(\zeta=\gamma/8\), \(Z=(\gamma/8)X\), and \(D=(a\gamma/8)(X-r)\). As \(D\not\equiv0\), \(\gamma\ne0\). The genuine old secant \(gZ=X(X-1)Q\) gives both old heads by evaluating the polynomial
\[
                         V_0=f+8(X-1)Q/\gamma .
\]
This calculation divides only by the old nonzero clocks and \(\gamma\); it holds even if the leftover canceled pole \(r\) itself is occupied. It also excludes a late clock at \(1\) because its defect would vanish. The full earlier pair at \(2\) is unavailable. The true old drivers are \(P-mV_0\) and \(N=DV_0\) holds identically.

In the \(r\ne2\) formulas for \(a,j,\zeta,D\), the exact reduced numerator of \(c\) is linear in \(r\) and the resultant in \(r\) of the reduced \(l,c\) numerators is \(-32Q_t^2F_{13}\), with \(F_{13}\) irreducible of degree 13. The replay computes the stated polynomial identity from the pinned exact source. Since \(S,L,r\) all avoid \(2\), \(H(2)=-80tQ_t\ne0\); no quotient by a possible zero on this chart is used. Thus \(t\) lies in the degree-13 field \(K\), and the nonzero linear coefficient of \(c\), of degree at most four in \(t\), fixes the actual \(r\) in \(K\). The only remaining old parameter is the actual product \(\pi\).

## 2. Exact polynomial reconstruction includes all tenth rank exceptions

The two [original compensated head identities and the tenth compatibility polynomial](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md#2-no-exceptional-rank-curve-is-silently-discarded) depend on the old clocks and their true defects, not on using \(c/l\) to determine their product. Keep \(\pi\) free and use \(V_0\) on both actual old rows. With \(E=(9-5e+9j/4)\pi+j\), the true calibration is \(\ell_+=\pi Q(2)/E\), \(\ell_0=(1-3j/(2\pi))\ell_+\). The original relation for \(\ell_+\) proves \(E\ne0\). The coefficient \(\pi L_c\) is polynomial. Multiply \(C_+,H_+\) and the corresponding \(E_p,L_B\) by \(E\), so every original head coefficient and the tenth polynomial \(B_{10}\) is now polynomial over \(K[\pi]\). The replay verifies all monic divisions in the original two-moment formulas; it also finds \(B_{10}\) equal to \(\pi\) times a genuine quadratic independent of \(\pi\).

At a true tenth repeating \(1,S,L\) both head pivots must vanish to avoid the earlier padded head. The common gcd of their two values at \(1\) is constant in \(\pi\), as is the common gcd of their two norms on \(Q\). A tenth repeating \(y\) or \(z\) loses its tap to the other old donor by the combined equation. If its own earlier donor has \(D=0\), the marker difference removes that tap too; injectivity of the true calibrated sum at the nonold nonzero clock would give the same two heads. Otherwise its own tap is nonzero, because without it the original marker would also give the same head. The two true same-clock equations in the cited proof are then valid; neither relies on an active square nor on adjacency. Their polynomials in the old clock have constant gcd over this exact degree-13 field. This forbids either repeat. The pair at \(2\) is full. These arguments justify removing all padded old factors at a genuine tenth.

Write the true silent square as \(V^2=V(R_0+kR_1+uR_2)+(kL_1+uL_2)W\) in the original anchored polynomials. Substitute \(V_0,P-mV_0\) at both late clocks and take coefficients of the remainder modulo the monic \(\mathcal T\). The \(2\times2\) system gives a determinant \(\Delta\) and the two replacement determinants \(K_0,U_0\). Their common gcd consists only of factors of
\[
    \pi(\pi-j)E\,\mathcal T(1)\mathcal T(2)\operatorname{disc}(\mathcal T),
\]
all already nonzero on actual rows. Thus the silent square solve is nonsingular. No projection factors are removed at a true zero of any of those guards.

For either original cleared head identity \(IV=H_*\), form
\[
 \Delta(H_*^2-H_* I R_0)
 -K_0\bigl(H_* I R_1+L_1 I(PI-mH_*)\bigr)
 -U_0\bigl(H_* I R_2+L_2 I(PI-mH_*)\bigr).
\]
The true square implies this polynomial vanishes, with no division by \(I\). Monic division by \((X-1)Q\mathcal T\) is exact; the divided polynomial is necessary at any permissible true tenth. The two exact divided bidegrees in \(X,\pi\) are \((5,6)\). Their two resultants with \(B_{10}\) have degree 17 in \(\pi\) with a degree-17 common gcd. Saturating only by the displayed nonzero guard product leaves one monic irreducible quartic over \(K\). Since \(B_{10}\) has no physical degree drop, this is a complete algebraic candidate set for the actual \(\pi\), not a residue-only necessary condition.

## 3. All four chronological orders fail at the original twelfth

Select the simple place with \(p=31,t=23,r=11,\pi=22\). The degree-13 polynomial retains its leader, \(t=23\) is simple, and the original linear \(r\)-solve has unit leader. Every coefficient of the exact monic quartic in \(\pi\) is integral at this place. Its residue is \(X^4+13X^3+16X^2+30X+30\), with simple root \(22\). Irreducibility of the quartic over the exact \(K\) makes this a place of the same abstract field for every actual real embedding, not a proposed reduction of a free real parameter. The actual \(r,\pi\) are integral before evaluation, and all earlier harmonic and late clocks follow from their true monic quadratics.

At that place use the [true eleventh and twelfth reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-quadratic-regular-exit/README.md#2-a-physical-twelfth-excludes-the-degree-126-field), replacing just the old head computation by \(V_0\) above. The two old orderings for each quadratic are retained. At each ordering, the original tenth unit-led quadratic and its divided squares have sole common residue \(23\). Its unit subsystem recovers the actual head and two taps. The genuine eleventh Cramer pair and true divided square have full unit leaders and a nonsingular original reconstruction at every candidate; the true quartic leaves four simple residues. This verifies integrality in order, before reducing the two later receivers or their tap columns. At the twelfth, the actual grade-seven calibration including \(\Psi(tX)\), the older single ranks and the leader of the genuine residual quadratic are units. Its three original divided square polynomials and that quadratic have constant common gcd in all \(2\cdot2\cdot4=16\) cases. Hence there is no true twelfth, which completes the zero-leader exclusion.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
