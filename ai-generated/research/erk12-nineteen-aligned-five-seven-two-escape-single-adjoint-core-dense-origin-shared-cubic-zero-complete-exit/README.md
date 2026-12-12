# Complete shared-origin exit when the dense cubic profile vanishes at zero

**Theorem.** In the real strict nineteen-stage aligned full-spread \((f_5,f_6)=(5,7)\) two-escape single-clock core with dense \(\alpha=\delta=0\) and \(N_1(X)=\kappa X\), \(\kappa\ne0\), the actual cubic profile cannot satisfy \(R_3(0)=0\). The only shared-origin possibility left in this dense chart has \(R_3(0)\ne0,\ M_3(0)=0\). No unrestricted stage improvement is asserted: real ERK12 remains **19–20**. Exact proof, not native Lean.

## 1. Reduce the genuine first pair to a finite set

Use the true origin-shared chronology and original first middle pair of the [double-zero packet](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-origin-shared-double-zero-exit/README.md), §1. That transfer needs only \(R_3(0)=0\), not \(M_3(0)=0\). Normalize \(Z=c/t,\ A_0=A/t,\ V=v/v_3,\ W=w/(t^2v_3)\), with \(t=c_3,\ p=2t,\ r=tz,\ \ell=ty\). Stages 5,7,9 are clean and at the same nonzero labels as raw stages 4,6,8, respectively. The first-pair true tap \(A_{98}/t\) is nonzero. Denote the actual compulsory quadratic by \(A(y,z)\). As before \(z\notin\{0,1,2\},\ y\notin\{0,1,2,z\}\).

Write \(J\coloneqq D_5\). At these three nonzero clean labels, \(W=-4J(tZ)/(3J(2t))\) by the marker and \(W_5=-4/3\). In particular \(J(2t)\ne0\). Exactly the two clean scalar gates \(E,G\) in §2 of the double-zero packet are necessary: their proof uses only these clean stages, their true fifth scalar advance, and the echo. We do not use the raw interpolation gate \(H\) of that packet. Explicitly, with \(q=3z^2-15z+20,\ T=z^3q\) and the same \(U,V_*\),
\[
 \begin{aligned}
 E&\coloneqq[16J(tz)-T J(2t)]/(z-2),\\
 G_1&\coloneqq[y^3UqJ(2t)-16zV_*J(ty)]/(y-2),\\
 G&\coloneqq[G_1-(z^3-6z^2+10z)E]/(y-z).
 \end{aligned}
\]
There is no evaluation of a clean head at numerical zero in these equations. The necessary resultants are \(B_G=\operatorname{Res}_y(A,G)/z^2\), \(P=\operatorname{Res}_z(E,B_G)\). Every removed factor was earned nonzero. The degree of the exact \(t\) polynomial \(P\) is 120.

The replay factors \(P\) into \(t^3\), a degree-four factor proportional to \(J'(2t)\), the fifth power of the degree-five leading \(z\)-coefficient \(C(t)\) of \(E\), two further irreducible quintics \(Q_5,\widetilde Q_5\), one irreducible degree-ten factor \(Q_{10}\), and one irreducible degree-68 factor \(Q_{68}\). The first is forbidden. The two specialization exclusions in the double-zero packet each use only \(E,B_G\): \(J'(2t)=0\) gives the deflated echo at \(z=2\), and \(C(t)=0\) uses the exact \(t\)-remainders modulo \(C\) before the \(z\)-projection. Both exclude their factor without needing \(H\), as independently checked here. The Sturm count for \(Q_{10}\) is zero real roots.

For the quintics, simple good places modulo 17 yield actual \(z\) determined uniquely from \(E,B_G\): the two formal \(z\) degrees 4 and 18 are retained and their gcd is linear. Moreover \(z=3\) is an **exact** common root over \(\mathbb Q(t)\) when \(Q_5(t)=0\); \(z=5/3\) is the corresponding exact root for \(\widetilde Q_5(t)=0\). Both exact divisibilities are checked, so these are the only characteristic-zero \(z\)'s, not merely residue representatives. For \(z=3\), the actual quadratic allows \(y=4,18/7\), and the unit-leading \(A,G\) residue gcd selects \(4\); the other rational candidate has a distinct residue. For \(z=5/3\) the candidates are \(0,110/57\), and the residue gcd selects \(0\), forbidden. For \((z,y)=(3,4)\), the actual clock-one \(V\)-tap consistency of the [paired advance proof](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-affine-unshared-exit/README.md), §2, gives \(2W_9/5+16/15=0\). This uses only the original paired profiles. The marker would now give \(J(4t)=2J(2t)\), exactly coprime to \(Q_5\). This disposes of both quintics.

At the remaining irreducible \(Q_{68}\), select the simple place \(t=7\) modulo 13. The \(z\)-equations retain degrees 4 and 18 and have gcd \(z-7\); the \(y\)-equations then retain degrees 2 and 4 and have gcd \(y-11\). The chosen leading coefficients are units, so actual \(z,y\) are integral at the corresponding place (alternatively extend the place to their algebraic field). Their reductions are necessarily 7 and 11. In particular all donor labels \(0,1,2,z,y\) are distinct in this residue field.

## 2. The first nine stages determine two gates on stage 10

The genuine [dense head identity](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-head-fit-and-nonzero-coupling/README.md) now divides by \(X\) on both \(F(X)=XD_5(X)\) and \(R_3(X)\), since \(R_3(0)=0\). With \(\mathcal R\) the normalized actual cubic, define \(\mathcal Q(X)=\mathcal R(X)/X\) as a polynomial, not a quotient of stage reads at zero. On raw stages the normalized identity reads
\[
                  J(tZ)=\mathcal Q(Z)m(Z)+S W,\qquad
                  S\coloneqq\kappa t^2v_3=-3J(2t)/4 .
\]
Here \(m(X)=v_3M_3(tX)/t\) is an arbitrary cubic. Its true values follow from the four actual raw stages at \(1,2,z,y\) with actual fifth values \(0,0,z^2(z-1)(3z-7)/3,W_8\), where \(W_8=y(y-1)(y-2)(12y^2-21yz-21y+15z^2+7z)/(6(z-2))\). All four \(\mathcal Q\)-reads are nonzero. Thus interpolate \(m\), and the true raw fifth profile is the degree-at-most-five polynomial
\[
              W_{\rm raw}(X)=[J(tX)-\mathcal Q(X)m(X)]/S .
\]
This is the genuine scalar fit, not a choice of free stage coefficient.

The two actual stage-10 gates are precisely the original equations of the [affine unshared stage-10 proof](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-affine-unshared-exit/README.md), §4. For clarity, the four ordinary tap sums \(u_a\) at \(1,2,z,y\) are recovered from the true four compensated scalar moments; the fifth scalar equation and the true marked cubic equation determine the residuals. The first residual is
\[
        \sum_{a\in\{1,2,z,y\}} a^5u_a-X^6/6-P_3(X)V+K(X)W/3 .
\]
The cubics \(P_3,Q_3\) and the affine \(K\) come from the same grade-six flag: \(K\) is calibrated at clean5/7 and the two cubics at their four true raw donors, including raw8 itself. For the second residual the known middle commutator fixes the tap from 10 to clean9 by
\[
                         (A_{98}/t)b_y=(X-y)u_y .
\]
Subtract the marked \(y\)-contribution of \(\mathcal R(y)(u_y-b_y)\) from the three \(V\)-weighted moments \((1-X)V,\ W+(1-X)V,\ Q_3(X)V+K(X)W\). Interpolate the remainder at \(1,2,z\); the recovered clock-one read must equal \(u_1\). This is the second residual.

For clean \(X\ne0\), use \(V=0,\ W=J(tX)/S\); for raw \(X\), use \(V=\mathcal R(X), W=W_{\rm raw}(X)\). Both residual polynomials have degree at most six in either case. On the clean branch the factors \(X-2,X-z,X-y\) are exact simultaneous factors by the original preceding clean stages, extended with zero later taps. On the raw branch the same argument gives \(X-1,X-2,X-z,X-y\). The arguments at the paired label \(y\) use the actual raw8 and clean9 predecessor rows, with the latter's tap to raw8, exactly as in the cited proof. No factor \(X\) is removed here. Clean nonzero duplicates, beyond the first \(h\)-score at literal18, are excluded by saturation and the earlier chronology. Raw labels are distinct except for the earlier discussed possible \(h\)-pair involving literal18, and a raw origin is impossible by \(R_3(0)=0\). Thus all removed factors are earned nonzero for the applicable actual status.

At the place modulo 13, the direct normalized tap computation gives \(A_{98}/t=11\). All divisions (fixed integers, distinct donor differences, \(J(2t)\), \(f(z)\), the known raw and fifth reads, and this subdiagonal) are units. The two deflated clean cubics and the two deflated raw quadratics retain their full degree caps and are coprime there. This supplies nonzero characteristic-zero resultants, without assuming integrality of the prospective \(X\) itself.

The separate possible clean numerical origin has \(X=0,\ V=0\) and necessarily \(W\ne0\), since the only extra zero-head clean origin might be literal18. Its first three compensated scalar moments are zero and its fourth is \(-W/5\). Cardinal interpolation then gives \(\sum a^5u_a=-(3+z+y)W/5\): the coefficient of \(X^3\) in the degree-three remainder of \(X^4\) on the four donor labels \(1,2,z,y\) is their sum. Its first residual therefore forces
\[
                       [-3(3+z+y)+5K(0)]W=0 .
\]
The bracket reduces to 7 at the same place, excluding the clean origin too. This uses no polynomial-quotient formula for its actual fifth read. All three original statuses for stage10 are impossible.

## Replay

Exact factorization and Sturm count with simple good-place gate checks. Cold replay 0.685 s.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
