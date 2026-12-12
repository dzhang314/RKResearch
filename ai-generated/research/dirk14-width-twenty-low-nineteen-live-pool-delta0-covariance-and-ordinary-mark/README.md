# The live rank-ten trace has an exact covariance and ordinary mark

## Scope

Use the low last-double two-local-line equal-support \(f_5=3\) live numerical signed-pool cell in the pinned invariant-kernel dispatch, with \((e_6,\ldots,e_{12})=(12,14,15,16,17,19,20)\). Take only its \(\delta=0\) case (active sixth trace rank ten). The actual \(E_6\) trace on the active signed support \(S\) is \(\mathcal P_6(c)+u\mathcal P_2(C)\), the common inactive kernel \(K\) is pure of rank two, and the actual local active \(E_6\) trace has rank one or two according as the fourth value \(u\) does not or does vary on that clock. Let \(n\) be the number of active numerical clocks; \(12\le n\le16\). Exactly \(16-n\) of them vary in \(u\).

The existing rational and quadratic models have
\[
 \ell(C)u=P(c),\qquad u^{\odot2}=Q(C)u+R(c)\quad\hbox{on }S
\]
with \(\ell\ne0,\ \deg\ell,\deg Q\le4,\ \deg P,\deg R\le8\), and \(P\ne0\).
On this original trace, the paid precondition excludes any nonzero denominator of degree at most three with scalar numerator of degree at most seven. We refine the models and ordinary mark below. No case is excluded in this note, and the separate \(\delta=1\) and \(f_5=4\) branches are not covered.

## 1. Three signed moments at each clock

Let \(V_{\rm var}\) be the monic hull of the varying active numerical clocks and \(V_{\rm sing}\) that of the nonvarying ones. Write \(V=V_{\rm var}V_{\rm sing}\), of degree \(n\); the respective degrees are \(16-n\) and \(2n-16\). For each active clock \(s\), take the numerical pool of \(\xi,\xi\odot u,\xi\odot u^{\odot2}\). The pairs with scalar powers through degrees \(10,6,2\), respectively, are zero, since these are true grades through ten paired with \(\xi\). Thus the three pools can be written exactly as
\[
              d(s)/V'(s),\qquad e(s)/V'(s),\qquad f(s)/V'(s),
              \tag{1}
\]
with \(\deg d\le n-12,\ \deg e\le n-8,\ \deg f\le n-4\). This is the standard Vandermonde nullspace formula: the individual barycentric powers have the stated zero sums, and their count equals the nullity, by evaluation at the distinct roots. In particular \(d\) is not the zero polynomial in the live-pool case.

On a nonvarying clock the local active trace has rank one, so all pairwise differences of active coordinates are supported clock-local relations in \(L\). Therefore all the corresponding \(\xi\) entries are equal and nonzero, and their numerical pool is nonzero. In particular \(d(s)\ne0\) there.

On a varying clock, use the proved invariance of the subset-supported local relation space under multiplication by the actual \(u\). Its spectral projectors split the local trace over distinct \(u\) values. Each occupied value consumes at least one rank by the unit trace. Hence at rank two there are exactly two different values, each on a rank-one subgroup. All signed entries in one such subgroup are equal and nonzero, so both subgroup signed pools \(\Xi_1,\Xi_2\) are nonzero. The local covariance of the three pools is exactly \(\Xi_1\Xi_2(u_1-u_2)^2\), including when their sum vanishes. Consequently \(df-e^2\) is nonzero at every varying clock and zero at every nonvarying clock. This uses physical group pools and does not assume individual ordinary weights have one sign.

The original rational and quadratic identities give polynomial identities
\[
                \ell e=Pd,\qquad f=Qe+Rd,\qquad
                \ell f-Pe=kV                                      \tag{2}
\]
for a real constant \(k\). Indeed the first two differences vanish on all \(n\) roots and have degree at most \(n-4\). The third also vanishes on all of them and has degree at most \(n\). These follow by multiplying the **physical** identities by \(\xi\) or \(\xi\odot u\), then pooling; no division by signed numerical mass is made.

## 2. Exact covariance also when there is no varying clock

If at least one clock varies, \(df-e^2\) is nonzero by the local calculation. The only other case has \(n=16\) and every clock nonvarying. Suppose there that \(df=e^2\) identically. Divide \(\ell,P\) by their common polynomial gcd to write the rational model as \(p/l\) with \(l,p\) coprime. The first identity of (2) gives \(d=lD,\ e=pD,\ D\ne0\). The covariance zero and the second give \(l(Qp+Rl)=p^2\); thus \(l\) is constant. Since \(f=p^2 D/l\) is nonzero and has degree at most twelve, the scalar model \(p/l\) has degree at most six. All sixteen singly valued numerical signed pools are nonzero, so \(u(s)=e(s)/d(s)=p(s)/l(s)\) on every actual active clock, even at a formerly ambiguous root of \(\ell\). This contradicts the pinned exclusion of a low-degree scalar model. It proves the covariance cannot vanish even in this no-varying case.

The product \(df-e^2\) has degree at most \(2n-16\) and has all distinct roots of \(V_{\rm sing}\) of exactly that degree. Hence for a nonzero real \(\kappa\), after multiplying the rational numerator and denominator by a common nonzero scalar, the exact formulas are
\[
 df-e^2=\kappa V_{\rm sing},\qquad
 \ell=d V_{\rm var},\qquad P=e V_{\rm var}.                         \tag{3}
\]
Indeed (2) gives \(\ell(df-e^2)=k d V\), and \(k\ne0\) because \(\ell,d\) and the covariance are nonzero. Cancel only the nonzero polynomial \(V_{\rm sing}\) and use the first identity of (2). At every nonvarying clock the normalized denominator is a unit in the real field by \(d(s)\ne0\); it is not asserted to be a unit at any other possible pole. In particular a varying clock with canceled signed total is still retained.

## 3. Scalar quadrature and the true ordinary mark

Use \(\tilde b=b-\ell_0\) from the live-pool dispatch, with \(\ell_0\in L\), supported on \(S\), preserving the exact ordinary scalar quadrature. This is only an analyzing covector, not a new tableau. The original grade-four mark and multiplication invariance of \(L\) give
\[
                 \tilde b\odot u=\xi\,T_1(C)+\ell_1,
                 \qquad \deg T_1\le1,\quad \ell_1\in L .
\]
Both \(\ell_1\) and \(u\odot\ell_1\) have zero numerical pools. Write \(B_s\) for the ordinary \(\tilde b\) pool on clock \(s\). Summing the linear and weighted quadratic relations gives, respectively,
\[
 P(s)B_s=T_1(s)\ell(s)d(s)/V'(s),\qquad
 R(s)B_s=T_1(s)[e(s)-Q(s)d(s)]/V'(s).                               \tag{4}
\]
The first equality is identically zero at the varying clocks on both sides. On the nonvarying ones use \(V'(s)=V_{\rm var}(s)V_{\rm sing}'(s)\). Thus the two partial fraction identities with exact numerator degree smaller than denominator are
\[
 \sum_s \frac{B_s P(s)}{X-s}=\frac{T_1(X)d(X)^2}{V_{\rm sing}(X)},\qquad
 \sum_s \frac{B_s R(s)}{X-s}=\frac{T_1(X)[e(X)-Q(X)d(X)]}{V(X)}.      \tag{5}
\]
Each fraction on the right is \(O(X^{-7})\) at infinity, by the degree counts. Therefore each \(P,R\) is orthogonal to \(\mathcal P_5\) under ordinary integration on \([0,1]\), since each exact scalar test spends at most degree thirteen. Both vanish at zero: the original \(E_8\) differences \(\ell(C)u-P(c)\) and \(u^{\odot2}-Q(C)u-R(c)\) are zero on \(S\), hence belong to the pure common kernel \(K\). They vanish at the literal first zero stage, where the true \(u\) is zero. Consequently \(P,R\) both lie in \(X\operatorname{span}(J_6,J_7)\), with \(J_j\) orthogonal for weight \(X\,dX\). This proves the anchor even if the literal first coordinate were initially outside \(S\).

For a polynomial \(H\) let \(\tilde H(X)=\int_0^1[H(X)-H(t)]/(X-t)\,dt\). The scalar quadrature is exact for this test when \(H=P,R\). Eliminating the common scalar partial fraction sum from (5) now gives
\[
                       P\tilde R-R\tilde P=\kappa T_1.              \tag{6}
\]
Indeed the left side is \(R\sum B_sP(s)/(X-s)-P\sum B_sR(s)/(X-s)\), and (3) yields \(\kappa T_1\) on substituting the two exact numerators.

For completeness write \(P=Xp,\ R=Xr\) with \(p,r\in\operatorname{span}(J_6,J_7)\). One has \(\widetilde{Xp}=p+\tilde p^{\,X}\), with the superscript denoting use of the weight \(t\,dt\). Thus (6) is \(X[p\tilde r^{\,X}-r\tilde p^{\,X}]\). The adjacent-polynomial expression \(J_6\tilde J_7^{\,X}-J_7\tilde J_6^{\,X}\) is a nonzero constant. To see this, expand the two Cauchy integrals of \(J_6,J_7\) against \(t\,dt\) at infinity. Orthogonality gives respectively a nonzero order-\(X^{-7}\) first term (the degree-six norm divided by its leading coefficient) and \(O(X^{-8})\). The displayed polynomial equals \(J_7\) times the first integral minus \(J_6\) times the second, and so has a finite nonzero limit. It follows that \(T_1(X)=\lambda X\), with \(\lambda=0\) exactly when \(P,R\) are dependent.

Also zero is necessarily an active numerical clock. If not a root of \(V_{\rm var}\), \(P(0)=0\) gives \(e(0)=0\); then \(f=Qe+Rd\) and \(R(0)=0\) give \(f(0)=0\). The covariance in (3) forces \(V_{\rm sing}(0)=0\).

## 4. What the two cases do and do not give

If \(\lambda=0\), write \(R=\tau P\) since \(P\ne0\). Formula (3) becomes
\[
                  e(Qd+\tau V_{\rm var}d^2-e)=\kappa V_{\rm sing}.
\]
Both factors have degree at most \(n-8\), and the product has degree \(2n-16\), so both attain degree \(n-8\) and their simple real roots partition the actual nonvarying clocks. On the first set \(u=0\), and on the second it is nonzero. On every varying clock \(R=0\), so the actual two distinct fourth values are \(0,Q(s)\), with \(Q(s)\ne0\). Thus there are exactly eight actual active zero-\(u\) group labels and eight nonzero-\(u\) group labels, counted separately when they share a varying clock. The hull of the former is \(P\) up to scale and contains zero. The true local ordinary mark says every nonzero-\(u\) class has zero ordinary pool (not that all of its raw weights vanish). Ordinary quadrature therefore has seven or eight nonzero numerical pools on the zero-\(u\) labels. In the seven case they are Gaussian by exactness through degree thirteen, and the missing zero-\(u\) label is zero. In either case all seven proper zero-\(u\) label pools are nonzero. The genuine paid \(F_6,F_7\) are respectively \(K+u\mathcal P_2\) and \(K+u\mathcal P_3\) by the earlier rank count.

This gives the scalar grid needed for a separate actual grouped double-quotient argument, if its physical normalization and scalar/head hypotheses are independently checked. It does not import the old zero-signed-pool chronology. For \(\lambda\ne0\), every nonzero nonvarying clock has \(d(s)\ne0\) and its ordinary mark implies \(B_s u_s=\lambda s\,d(s)/V'(s)\ne0\); thus at least \(2n-17\) distinct nonzero ordinary numerical pools occur. At a nonzero varying clock both true active \(u\)-classes have nonzero ordinary pool separately, although their sum could vanish. That broader weighted grid does not inherit an eight-label role exclusion.

## Direct immutable dependencies

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-live-pool-invariant-kernel-dispatch	24dd346c79c25305f331a828ed460a3135a88902fd22e0df3e77c6960da35299
dirk14-width-twenty-low-nineteen-equal-support-fifth-three-zero-pool-six-seven	6066a0d0c406cec73a1e2c8ac7273416e66f79850de2c0836904a47bce5d31d7

The second pin supplies the local annihilator and \(u\)-multiplication splitting proved before imposing numerical signed zero pools, not a zero-pool result. This is source-only; no arithmetic or Lean run and no unrestricted real DIRK14 bound change.
