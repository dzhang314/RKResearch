# Hand elimination of the quartic-root-one explicit-fifth scalar system

**Exact conditional theorem.** The actual first-three fits and explicit-fifth scalar system (1) of [the quartic-root-one unit ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-quartic-root-one-explicit-fifth-p5-unit-ingress/README.md) are incompatible in its stated original real twenty-stage DIRK14 chart. The proof completes the numerical obstruction at five, with no \(Q_4\) equation and no arithmetic replay. An application to either physical fifth or sixth must separately pay the actual scalar hypotheses.

By the [unit ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-quartic-root-one-explicit-fifth-p5-unit-ingress/README.md) and [the nonunit-fit cutoff](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-quartic-root-one-explicit-fifth-p5-nonunit-fits-complete/README.md), \(u,h,D,\lambda,5\alpha\) are units at the chosen place. In what follows write their residue values without bars, and set \(D=u-1,\ s=u+1,\ k=1+2u,\ a_0=u+2\) (so \(9u-2=-a_0\)). Thus \(u,h,D,a_0\) are units. Also \(s\ne0\): if \(u=4\) the actual first-three hull reduces to a triple factor at \(c=S/2\). The first two derivatives of \(Jp_0\) vanish there. For the changed quartic \(\bar P=(x-2)(x-1)^3\), the only derivative zeros are 1 and \(7/4=3\); at 3 the second derivative is a unit, and at 1 the sample \(Jp_0(c)=c^4/12\ne0\) would equal \(\lambda P(c)=0\). The actual monic divisor of \(Jp_0-\lambda P\) therefore forbids \(u=4\) when \(\lambda\) is unit.

From the same true first-three remainder minors as [the changed-quartic calculation, §3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-quartic-root-one-fourth-no-extra-p5-complete/README.md#3-changed-residue-polynomials-and-the-only-candidate), after the paid \(s\)-cancellation, the two necessary polynomials are
\[
        F=3ks h^3+4u^2h^2+u^2k,\qquad
        G=2s h^4+3u k h^3+4u^2h^2+2u^3 .
\]
Their derivation is independent of \(Q_4\): at the quartic residue coefficients \((0,4,2,2)\) the remainder coordinates are
\[
 U_1=1-2u+4h^2+3h^3,\quad U_0=uD+u h^2+2h^4,\quad
 J_2=D^2(1-u+4h^2)+uD+u^2,
\]
and \(K_2=-k s^2,\ k_1=-s,\ k_0=u k\) give \(F=ksU_1-J_2,\ G=sU_0+ukU_1\). The case \(k=0\) (\(u=2\)) is impossible already by \(F=4u^2h^2\ne0\). Thus \(u^2+1=(u-2)a_0=k a_0/2\) is a unit and all following cancellations involving \(u,k,s,a_0,D\) are earned.

## 1. Elimination away from \(C=u^2-u+1=0\)

The quadratic consequence of the two equations is
\[
                           C h^2-k^2 s h+u kD=0,\qquad C=u^2-u+1 .
\tag{1}
\]
Indeed put \(J_0=3kG-2hF=u(4k^2+2u)h^3+2ku^2h^2-2u^2kh+ku^3\). Then \(3ksJ_0-u(4k^2+2u)F\) has its cubic term canceled; divided by \(u^2\), its coefficients in degrees \(2,1,0\) are respectively \(k^2-3u^2=C,\ -k^2s,\ uk[3ks-4k^2-2u]=ukD\). This is polynomial arithmetic over \(\mathbb F_5\).

If \(C\ne0\), reduce \(F\) by \(h^2=(k^2s h-ukD)/C\). The coefficients of \(C^2 F_{\rm rem}\) are \(k^2sL\) and \(uk M\), with
\[
   L=3k^3s^2+uC(u+3),\qquad
   M=-3k^3s^2D-4u^2DC+u C^2=-DL+3u C(u^2+1).
\]
For the first equality, use \(h^3=[(k^2s/C)^2-ukD/C]h-uk^3sD/C^2\) and \(4u-3D=u+3\); for the second, use \(C-3D^2=3(u^2+1)\). Thus with \(X=ks h-uD\) the vanishing of \(F_{\rm rem}\) gives
\[
                            L X=-3u^2 C(u^2+1).
\tag{2}
\]
The right side is a unit, proving \(L\ne0\) before it is inverted. Equation (1) is \(C(X+uD)^2=k^3s^2 X\). Substitute (2), use \(X+uD=-uM/L\), and cancel only \(u^2C/L^2\ne0\). One obtains \(M^2+3k^3s^2(u^2+1)L=0\).

Now \(L=ka_0 L_3\) with \(L_3=2u^3+u+4\), as is checked by the common expansion \(4u^5+u^3+3u^2+2u+3\). Also \(M=ka_0M_4\), where \(M_4=-D L_3+4uC=3u^4+u^3+u+4\), using \(u^2+1=ka_0/2\). Dividing the last equation by \((ka_0)^2\) gives
\[
 \begin{aligned}
  0&=M_4^2+4k^3s^2L_3\\
   &=3u^8+2u^6+u^5+4u^3+3u^2+2\\
   &=(u^2-1)(3u^6+u^3+3)
     =3D s^3 C^2 .
 \end{aligned}
\]
The last factorization uses \(3u^6+u^3+3=3(u^3+1)^2\) and \(u^3+1=sC\). Its value is nonzero in this branch, contradiction. No field degree or irreducibility assumption is used.

## 2. The remaining \(C=0\) roles fail the actual fourth equality

Now \(u^2=u-1=D,\ u^3=-1,\ ks=-1\); by (1), \(h=uD/(ks)=1\). The exact ghost relation at the clustered doubled pole gives in residue
\[
         d=-P_0/W_0=\frac{2D h^3}{u^2}=2 .
\]
Indeed \(P_0\equiv2,\ W_0=-re\,\theta\), \(re=u/h^2,\ \theta=u/(Dh)\), and the two degree-four primitives have equal leading normalized term \(5JP(\rho)\equiv5M\equiv1\). This step is the changed-quartic ordinary ghost relation, not the prior constant-one formula. Thus \(S=1,\ \theta=1-u,\ Q=2+3u,\ \overline{5\alpha}=-u/a_0\), where \(Q\) is its direct scalar primitive at doubled pole residue one.

The actual \(A_*M=(\rho-\theta)Q\) gives \(\overline{A_*/5}=(1-\theta)Q\) and \(B\equiv-1\). For the exact fourth diagonal formula, multiplication by 5 and reduction makes the two \(5\kappa d\) terms cancel by \(B-1/4\equiv0\), hence \(\overline{5\eta}=d-\overline{5\alpha}\). Thus the true fourth equation \(A_*\eta=(d-\theta)B\) implies
\[
       u(2+3u)\frac{3u+4}{u+2}=-1-u .
\]
Here the denominator \(u+2=-(9u-2)\) is an earned unit by the nonunit cutoff. Since \(u^2=u-1\) one has \((2+3u)(3u+4)=2(u+2)\). Therefore \(2u=-1-u\) and \(u=3\), contradicting \(C(3)=2\ne0\). This eliminates also the remaining residue branch, completing the hand contradiction for the exact scalar system.
