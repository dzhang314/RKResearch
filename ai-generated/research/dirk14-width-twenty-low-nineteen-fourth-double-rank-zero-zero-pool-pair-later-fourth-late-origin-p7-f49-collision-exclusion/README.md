# Late-origin chart at seven: one F49 first-three role and no fourth-pole collision

**Exact scope.** Use the original real ordinary width-20 DIRK14 tableau with \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, zero-\(\xi\)-pool active double, two ordinary weighted exterior cleans and a literal exterior unweighted first ghost. Use the principal array omitting only the other exterior pure axis. As in statement 2 of the [p7 good-place theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-good-place/README.md), there is a genuine extra retained origin strictly between the fourth proper retained clock \(d\) and the first actual pole \(\rho\). At every extending place above seven the first-three scalar residue role reduces to the unique one below (up to the two field embeddings); the fourth cannot reduce to the pole. The noncollision residue and no-extra-origin arrangements are not excluded here.

## 1. Exact finite ground ingress

The [Stage A certificate](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-later-fourth-late-origin-p7-stage-a/RESULT.md) gives the full exact monic ground determinant
\[
          u^8(u+1)^{14}(u+5)^3(u+6)^3(u^2+2u+3)
\]
in characteristic seven, with two independent determinant checks and full factor-power verification. The actual normalized \(u=re/(r+e)^2\) is a root by the true first-three proportionality. The first four factors vanish only at residues forbidden by the unit guards \(u,D=6u-1,4u-1,9u-2\), respectively. Thus \(u^2+2u+3=0\) in the actual residue field. This quadratic has discriminant 6, a nonsquare in \(\mathbb F_7\); its field is \(K=\mathbb F_7[u]/(u^2+2u+3)\) with \(u^2=4+5u\), regardless of how large the ambient residue field is. The exact frozen Stage A manifest and observed receipt, including literal stdout and empty stderr, are pinned separately; this proof does not use an intermediate exploration or a sampled substitution in place of the verified determinant.

Double the real clock variable and then reduce: the scaled numerical pole is 1 and the monic complementary quartic is \((X-1)^4\). Write \(s=2(r+e)\), \(k=1/s\), \(t=2\,t_{\rm physical}\) in the residue formulas. With the normalized variable \(z=X/s\), the true Stage A equations \(F=G=0\) are now equations for \(k\) over \(K\). The leading coefficients in \(k\) of \(F,G\) are \(3+3u,\ 4+5u\), both units. Their monic forms are
\[
 \begin{aligned}
 F_m&=k^3+(5+3u)k^2+(6+6u)k+1+3u,\\
 G_m&=k^4+(1+5u)k^3+3k+6.
 \end{aligned}
\]
For verification directly from Stage A's remainders, \(D^2=5,\ uD=3+u,\ u^2D=4+u\); thus
\[
  r_2=2k^2+(3+3u)k+5+u,\quad
  r_1=k^3+(5+3u)k+3u,\quad
  r_0=5k^4+(5+3u)k+3+2u .
\]
Substitution into the two exact equations for \(F,G\) gives the monic forms. With \(Q=k^2+5k+6+u\), the following identities give the whole common-root calculation:
\[
 G_m=(k+3+2u)F_m+(4+u)Q,\qquad
 F_m=(k+3u)Q+4u(k-1-2u),\qquad Q(1+2u)=0.
\]
So \(k=1+2u\) is the only common root even over an algebraic closure. In particular no secondary finite extension or choice of real ordering of the earlier roots is required.

## 2. Actual scale, calibration and the fourth collision contradiction

Substituting this \(k\) into the earlier definitions gives
\[
 s=2+6u,\quad P=(2r)(2e)=us^2=4+6u,\quad
 t=s\,u/D=6+3u,\quad r_1=u,\quad
 \lambda=c_1/(12r_1)=5+2u .
\]
Here and below displayed data are in \(K\). The original leading ratio \(\lambda\) is unchanged under doubling: both \(Jp_0\) and the monic complementary quartic scale by \(2^4\). For the physical polynomial \(p_1=xW_3\), \(Jp_1\) scales by \(2^5\) and the affine fit \(\mu\) scales by 2 (after changing its argument). The cubic \(W_3\) scales by \(2^3\), so its two fitted quotients \(U,V\) scale by 2 and \(2^2\), respectively. In the doubled residue notation put
\[
 \begin{aligned}
 W(X)&=(X^2-s X+P)(X-t)
        =X^3-(1+2u)X^2+(4+5u)X+2+2u,\\
 W_0&=W(0)=2+2u,\qquad
 \alpha=6,\quad \alpha_0=4u,\quad
 \kappa=5+6u,\quad \theta=2u,\quad \mu_0=4+4u,\\
 U(X)&=(4+5u)X+5+6u,\qquad
 V(X)=5uX^2+(4+6u)X+5 .
 \end{aligned}
\tag{1}
\]
For example \(\alpha=su/[5(9u-2)]\) and \(\kappa=-6(1-4u)/[5(9u-2)]\) give the two listed values, then \(\alpha_0=\alpha-t,\ \theta=1/5-\kappa/4,\ \mu_0=\lambda\alpha_0\). The displayed \(U,V\) follow from \(U=(1/4-\lambda)X-\lambda/W_0\), \(V=\theta X^2+(\alpha_0+\kappa X)U\). They also satisfy the two exact residue product identities \(WU=Jp_0-\lambda(X-1)^4\) and \(WV=Jp_1-\lambda(\alpha_0+\kappa X)(X-1)^4\), with \(p_0=X(X^2-sX+P),\ p_1=X W\).

The actual fourth row has no earlier extra retained origin, so the [true fourth read](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-finite-fourth-prefix/README.md#2-no-extra-origin-before-the-fourth) gives
\[
                F_4(X)=X(X-t)U(X)-(X+U(X))V(X)=0
                \quad\text{at }X=\overline{2d}.
\]
Precisely, the original row identity is multiplied by \(2^3\) under doubling: the first term has two clock factors and one \(U\); the second has one clock or \(U\) factor and one \(V\). All factors to be reduced are integral and no cancellation of the pole difference is made. At collision \(X=1\), (1) gives \(1-t=U(1)=V(1)=2+4u\). Thus \(F_4(1)=-(2+4u)\ne0\) because \(u\notin\mathbb F_7\). This rules out collision without presuming \(P_4(d)\) is a unit there or invoking a fifth/Hermite arithmetic test. No other pole placement follows.
