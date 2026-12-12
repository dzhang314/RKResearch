# Origin nonzero cubic: complete forward-echo exit when raw8 is away from zero

**Theorem.** Retain the real strict nineteen-stage aligned full-spread \((f_5,f_6)=(5,7)\) single-clock two-escape core with dense \(\alpha=\delta=0,\ N_1(X)=\kappa X,\ \kappa\ne0,\ R_3(0)\ne0\). If the true forward seventh receiver is a clean echo, then the first middle raw site, physical8, must have numerical clock zero. This excludes the whole forward-echo branch with \(c_8\ne0\), not the forward-fresh branch or the remaining echo at numerical origin. Unrestricted real ERK12 remains **19–20**. Original-tableau proof with exact arithmetic, not native Lean.

## 1. Recover the actual raw8 cubic read from clean9

Use the [nonzero-origin chronology and first-pair proof](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-origin-nonzero-cubic-chronology-and-pair/README.md). It supplies the genuine original middle pair \(c_8=c_9=ty,\ A_{98}\ne0\) under the present \(c_8\ne0\) assumption. Normalize \(Z=c/t,\ A_0=A/t,\ V=v/v_3,\ W=w/(t^2v_3)\), with \(t=c_3,\ p=2t,\ r=tz\). Put \(J=D_5,\ q=3z^2-15z+20,\ T=z^3q\). The distinct nonzero forward donor labels are \(1,2,z,y\). We have \(z\notin\{0,1,2\}\), \(y\notin\{0,1,2,z\}\). The genuine lower marker gives \(S=\kappa t^2v_3=-3J(2t)/4\ne0\), and \(W_9=J(ty)/S\). At every raw stage, including a potential raw origin, the true identity is \(J(tZ)=\mathcal R(Z)m(Z)+S W\), with normalized cubic \(\mathcal R\) and quadratic \(m(X)=v_3(M_3(X)/X)(tX)\).

The usual actual forward capture of the clean seventh echo and true fifth scalar advance at clean9 give
\[
\begin{split}
 E&\coloneqq[16J(tz)-T J(2t)]/(z-2)=0,\\
 G_1&\coloneqq[y^3UqJ(2t)-16zV_*J(ty)]/(y-2),\\
 G&\coloneqq[G_1-(z^3-6z^2+10z)E]/(y-z)=0,
\end{split}
\]
where \(U=2y^3-3y^2z-9y^2+15yz+10y-20z\) and \(V_*=2yz-5y-3z^2+11z-10\). These are [the actual origin clean gates](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-origin-shared-cubic-zero-complete-exit/README.md) and need no condition on the cubic's constant term.

At actual clean9, the four genuine first scalar moments determine the ordinary tap sums \(u_a\) at \(a=1,2,z,y\). Its tap \(u_y=A_{98}/t\) to the sole earlier \(y\)-donor is nonzero. The three cubic-mark moments are \(0,W_9,K(y)W_9\), with \(K\) the same true affine grade-six multiplier calibrated at clean5,7. Let \(L_1(X)\) be the cardinal polynomial at \(1\) for the labels \(1,2,z\). Let \(L_1[M]\) be the combination of the three moments with the coefficients of \(L_1\). The clock-one cubic-weighted tap must be the ordinary tap \(u_1\), since its only nonsilent donor is raw3 with \(V=1\). Thus the actual product of the unknown cubic read and the known tap must be
\[
      u_y\mathcal R(y)=[L_1[(0,W_9,K(y)W_9)]-u_1]/L_1(y).
\]
The cardinal divisor is nonzero by the distinct donor labels. This is an actual weighted moment identity; no earlier assumed formula for the cubic constant term is used.

At raw8 the genuine compensated \(K_2\)-advance vanishes by strictness through the first seven. The two grade-five inlet equations give
\[
 W_8=\alpha\,\mathcal R(y)+\beta,\qquad
 \alpha=[15(y-z)(y-2)-(3y^2+3y-14)]/12,\quad
 \beta=-[15(y-z)(y-2)y^2(2-y)+y^3(3y^2-15y+20)]/12 .
\]
The true quadratic \(m\) is determined by the previous three raw values through \(J(tZ)=\mathcal R(Z)m(Z)+S W\), and the true \(J(tz)\) can be replaced by \(T J(2t)/16\). The raw8 marker therefore gives the necessary residual
\[
        u_y[J(ty)-S\beta]-[m(y)+S\alpha]\,[u_y\mathcal R(y)]=0 .
\]
After substituting the just-recovered weighted tap product and \(W_9=J(ty)/S\), its denominator is \(960\,y(y-z)(z-1)q J(2t)\). Its numerator divides exactly by \(y-2\); call the primitive quotient \(H\). All removed factors are nonzero at the actual middle pair. The polynomial degrees of \(E,G,H\) in \((t,z,y)\) are \((5,4,0),(5,6,4),(10,5,7)\).

## 2. Exact finite projection and removal of its exceptional fields

The two nested integer resultants are
\[
                   P_1=\operatorname{Res}_y(G,H),\qquad
                   P=\operatorname{Res}_z(E,P_1).
\]
Their exact degrees are \((75,54)\) in \((t,z)\) and 452 in \(t\), respectively. They vanish at the actual clocks by the corresponding formal Sylvester determinants, including possible leading-degree losses.

Here is the complete factor check for \(P(t)\), ignoring fixed nonzero constants. Factors \(t^8\) and \(J(2t)^{12}\) are impossible by the actual first pair. Two factors of degrees two and eight (both with multiplicity four) have no real roots by exact Sturm counts. The degree-five factor at forbidden \(z=1\) is \(E(t,1)^4\); if \(E(t,1)=0\), then \([E-E(t,1)]/(z-1)\) also vanishes at the actual \(z\ne1\). Its projection against \(P_1\) is exactly coprime to \(E(t,1)\). The other degree-five factor, of multiplicity 26, is \(C(t)=\mathrm{lc}_z E\), the leading \(z\)-coefficient. If \(C(t)=0\), first take exact \(t\)-remainders of \(E,P_1\) modulo \(C\). Their true \(z\)-degrees are then 3 and 43, not 4 and 54. The \(z\)-projection of these remainders, reduced again modulo \(C\), is exactly coprime to \(C\), excluding this specialization at infinity. No real-root claim is made from an unverified numerical degree.

This leaves two irreducible exact factors \(Q_{28}^2\) and \(Q_{138}\). In the degree-28 field the exact gcd of \(E(t,z)\) and \(G(t,z,z)\) as polynomials in \(z\) is linear. Its unique root also annihilates \(H(t,z,z)\) by exact field arithmetic. Thus an exact diagonal common root exists. At a simple place above 19 the two formal \(z\)-polynomials \(E,P_1\) retain degrees 4 and 54 and have gcd \(z-17\) at \(t=13\). This bounds the characteristic-zero common gcd by degree one, so the actual \(z\) must be the exact diagonal root just recovered. At this \(z\), the formal \(y\)-degrees 4 and 7 are retained and the residue gcd is \(y-17\). The true diagonal root already gives \(y=z\) exactly, so the gcd bound forces that equality, impossible. This does not infer an exact equality merely from equal residues.

## 3. Test both actual stage-10 statuses in the final field

At a simple place of the degree-138 factor above 41, the \(z\)-polynomials \(E,P_1\) retain degrees 4 and 54 and have linear gcd \(z-12\) at \(t=16\). The \(y\)-polynomials \(G,H\) retain degrees 4 and 7 and have gcd \(y-33\). Thus \(t,z,y\) reduce to \(16,12,33\), with all three unit-leading conditions checked. The actual \(u_y,\mathcal R(y)\) follow from §1 by unit divisions at this place; \(u_y\) reduces to 15. The entire true normalized cubic is then recovered from its values at \(1,2,z,y\). Its remaining coefficient in the actual three-point interpolation is 16 in this residue. The raw quadratic \(m\) is interpolated from \(1,2,z\), all genuine nonzero reads.

Use the two actual stage-10 residual equations of the [paired advance calculation](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-affine-unshared-exit/README.md), §4. Explicitly, the first four true scalar moments recover the ordinary tap sums \(u_a\) at \(1,2,z,y\). The fifth scalar residual is
\[
                   \sum a^5u_a-X^6/6-P_3(X)V+K(X)W/3 ;
\]
the actual grade-six data \(P_3,Q_3,K\) are calibrated from the original first nine. The middle commutator gives \(u_y^{\,9} b_y=(X-y)u_y^{\,10}\), where \(u_y^{\,9}=A_{98}/t\ne0\) and \(b_y\) is the stage-10 tap to clean9. Subtract \(\mathcal R(y)(u_y^{\,10}-b_y)\) from the three cubic-weighted moments (with marks \(1,y,y^2\)) and recover the clock-one read at donors \(1,2,z\). It must equal the actual ordinary \(u_1\), giving the second residual. These equations depend on the recovered actual cubic, not the particular formula of the affine unshared chart.

At any clean stage10 use \(V=0,\ W=J(tX)/S\), **including numerical zero** here: the nonzero-origin indicator proof identified the actual clean quotient outside the origin indicator, and that indicator is supported on literal1 and possibly literal18, never on 10. For a raw stage use \(V=\mathcal R(X),\ W=[J(tX)-\mathcal R(X)m(X)]/S\), also valid at a raw origin. Both residual polynomials have degree at most six. On the clean status both divide exactly by \((X-2)(X-z)(X-y)\), and on the raw status by \((X-1)(X-2)(X-z)(X-y)\), by the actual old clean and raw stages and their padded zero later taps. None of these repeated physical labels is available to stage10 by the exact dense census; we remove no factor at numerical zero.

All divisions in this construction (distinct donor differences, the integer moments, the true cubic and fifth calibration reads, \(S\) and \(u_y^{\,9}\)) are units at the place above 41. The deflated clean cubics and raw quadratics retain full degrees and are coprime. Their characteristic-zero resultants are therefore nonzero. This handles both actual stage-10 statuses without needing its prospective clock \(X\) to reduce integrally. No true initial off-origin pair can occur. By the preceding compulsory-pair theorem this excludes the entire forward-echo \(c_8\ne0\) branch.

## Replay

Exact integer factorization, two nonreal Sturm counts, separate specialization deflations, an exact diagonal root over the degree-28 field, and the two actual stage-10 good-place checks. Cold replay 3.748 s.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
