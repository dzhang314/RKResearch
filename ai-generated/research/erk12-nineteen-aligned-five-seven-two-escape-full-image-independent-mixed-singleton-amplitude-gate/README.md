# Mixed nonzero-pool singleton identity eliminates the unknown weights from early inlet gates

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with nonuniform square \(v^2=v R+m Q\), \(Q\ne0\), and nonzero numerical \(Bv\)-pool. The preceding [mixed clock count](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-L13-exit-and-L12-hulls/README.md) excludes \(L=13\). Here \(L\) is the number of distinct numerical labels on the fifteen nondirty nonliteral-endpoint physical sites, so \(L\in\{10,11,12\}\). We derive necessary low-degree equations using only the true singleton reads and double hull, before determining any ordinary weights or the square coefficients \(R,Q\). In the both-fresh \(L=12\) case there is an explicit additional scalar gate eliminating both the unknown relative inlet amplitude and the remaining numerator coefficient. These are new structural reductions, not a proof of a changed unrestricted bound (real ERK12 remains **19--20**).

## 1. A simple residue identity at every singleton

Use the [mixed Cauchy theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-cauchy-hidden-pairing/README.md), with monic distinct-label hull \(H=H_d H_s\) (double and singleton labels). Its exact Cauchy transforms satisfy
\[
\mathcal B=\frac{U}{D H},\qquad
\sum_x\frac{\gamma_x}{X-x}=\frac{V}{H},\qquad
\sum_x\frac{\mu_x}{X-x}=\frac{P_2}{H},
\]
where \(b_x,\gamma_x,\mu_x\) are the ordinary, \(bv\), and \(bv^2\) pools, \(V\ne0\), \(P_2=RV+QU\), and
\[
\deg V\le L-10,\qquad \deg U\le L-8,\qquad
\deg P_2\le L-7 .
\]
The two latter Cauchy transforms are genuine scalar pooled rows, including at a fixed interior root of \(D\).

At a genuine singleton label \(x\), the actual one physical peer with weight \(b\ne0\) and value \(v_x\) yields
\[
V(x)=H'(x)b v_x,\qquad
P_2(x)=H'(x)b v_x^2 .
\]
Therefore the simple necessary equation
\[
\boxed{P_2(x)=v_x V(x)}                                                \tag{1}
\]
holds at **every** singleton, including an occupied root of \(D\) and a silent singleton. It neither divides by \(D(x)\) nor uses the ordinary-pool ratio \(U(x)/D(x)\). In particular every known nonzero harmonic singleton has \(V(x)\ne0\). More generally, at most \(L-10\) distinct labels of the entire nondirty hull can have zero numerical \(Bv\)-pool, since every zero pool is a distinct zero of the nonzero polynomial \(V\). Thus \(L=10\) permits no zero pool at any label, \(L=11\) at most one, and \(L=12\) at most two.

## 2. Fixed double hull, known numerator residue, and a tiny linear system

The exact mixed discriminant is \(D V^2-U P_2=\kappa H_s\), \(\kappa\ne0\), and the fixed-root congruence is
\[
H_dP_2\equiv42\kappa X^2(1-X)^2D'\pmod D .
\]
No double label is fixed, so \(H_d\) is coprime to \(D\). Let \(Z\in P_4\) be the unique remainder
\[
 Z\equiv42X^2(1-X)^2D'H_d^{-1}\pmod D .
\]
For \(L=10,11\) the degree bound on \(P_2\) is at most four, so actually \(P_2/\kappa=Z\) (and \(L=10\) additionally requires \(\deg Z\le3\)). For \(L=12\) it is at most five, so \(P_2/\kappa=Z+\alpha D\) with a real scalar \(\alpha\).

Write \(\widehat V=V/\kappa\). Equation (1) now says, at each genuine singleton with known actual harmonic read \(v_x\),
\[
\begin{cases}
v_x\widehat V(x)=Z(x), & L=10,11,\\
v_x\widehat V(x)=Z(x)+\alpha D(x), & L=12.
\end{cases}                                                           \tag{2}
\]
Thus before fitting \(U,R,Q\) or any actual weights, the known singleton reads must satisfy a linear system in the coefficients of the nonzero polynomial \(\widehat V\) of degree at most \(L-10\) and, only for \(L=12\), the one coefficient \(\alpha\).

Equivalently do not divide by \(\kappa\). The matrix of rows
\[
(v_x,\ x v_x,\ldots,x^{L-10}v_x,\ -Z(x))
\]
with the additional column \(-D(x)\) for \(L=12\), has a nonzero kernel vector with last scalar coordinate \(\kappa\ne0\) (and extra coordinate \(\kappa\alpha\) when present). Its rank is at most 1,2,4 for \(L=10,11,12\), respectively. These rank conditions are homogeneous and are useful for exact residue certificates even when the unknown numerator coefficients have not been made integral.

For one orientation, use its normalized nonzero harmonic reads \(F(x)\) and its nonzero amplitude \(K\). All same-end points satisfy a common scalar rescaling of \(Z/F\), or \((Z+\alpha D)/F\) when applicable. In particular for \(L=11\) any three genuine same-end harmonic singleton reads must have collinear normalized values \(Z(x)/F(x)\), and for \(L=10\) any two must have equal normalized values. These statements require only that the indicated sites really are singleton; no unproved identification of cross-end double labels is made.

## 3. The both-fresh \(L=12\) amplitude-elimination gate

In this specific chronology the previous count proves that all six early harmonic singleton occurrences (three at each end) are genuine singleton labels. The sole new middle pair is at one end, and after orienting it first its actual label is \(\lambda=n(t,u)/l(t,u)\) with the earned positive denominator and true half-scale equation \(T_0(t,u)=0\). The double hull is exactly
\[
H_d=(X-p)(X-q)(X-\lambda),\qquad p=2t,\ q=1-2u ,
\]
and all three roots are distinct and nonfixed.

Normalize the forward harmonic amplitude to one. Let the forward three singleton labels be the distinct roots of
\(H_f=(X-t)(X-a)(X-b)\), with true harmonic values
\(F(x)=x^2(p-x)\ne0\).
Let the three reflected singleton labels be the roots of \(H_r\), with actual values \(K G(x)\), \(G(X)=(1-X)^2(X-q)\), \(K\ne0\). All these values are nonzero by the actual fresh inlet theorem. In particular \(F,H_f\) are coprime, as are \(G,H_r\).

Define the uniquely determined quadratic remainders
\[
T_Z\equiv Z F^{-1}\pmod{H_f},\qquad
T_D\equiv D F^{-1}\pmod{H_f}.
\]
Equation (2) at the three forward labels and \(\deg\widehat V\le2\) force the polynomial identity
\[
\widehat V=T_Z+\alpha T_D.                                          \tag{3}
\]
At the three reflected labels, (2) is now exactly the polynomial congruence
\[
K\,G(T_Z+\alpha T_D)\equiv Z+\alpha D\pmod{H_r}.                   \tag{4}
\]
The four polynomials \(G T_Z,G T_D,-Z,-D\), reduced modulo \(H_r\), have coefficient columns in \(P_2\). Form the resulting \(3\times4\) matrix \(E\). Equations (4) say that the nonzero vector \((K,K\alpha,1,\alpha)^\top\) lies in its kernel; the four coordinates satisfy the rank-one identity \(x_1 x_4=x_2 x_3\).

For \(i=1,\ldots,4\), let \(N_i=(-1)^{i+1}\det(E_{\hat i})\), where \(E_{\hat i}\) omits column \(i\). If \(E\) has rank three, the signed-minor vector spans its kernel; if its rank is smaller, all the signed minors are zero. In both cases the exact scalar equation
\[
\boxed{N_1N_4-N_2N_3=0}                                            \tag{5}
\]
is necessary. This eliminates \(K,\alpha\) without any division by an unknown kernel coefficient, including the lower-rank case. If rank three is established, \(N_3\ne0\) and \(N_1\ne0\) are also necessary, and the actual parameters are recovered uniquely as \(K=N_1/N_3,\ \alpha=N_4/N_3\). The three reflected values on either side of (4) are nonzero at their true harmonic labels, by the singleton residue identities; they need not be assumed nonzero in a diagnostic polynomial elimination.

The gate (5) is independent of the unknown square coefficients and of all actual row taps or ordinary weights. The remainders and signed minors can be written with cleared denominators whose units are earned by the nonfixed double hull and genuine distinct nonzero harmonic roots. They use the two harmonic hulls \(H_f,H_r\), which are determined by the fresh half scales and their true derivative inlet parameters from the actual inlet theorem, so an arbitrary labelling of the two new harmonic roots is unnecessary. This is a new finite polynomial constraint on those inlet parameters in addition to \(T_0\), not a sufficient condition for a tableau.

## 4. Consequences for guarded further reconstruction

If the actual square coefficients \(R,Q\) have subsequently been determined along with \(\widehat V\) and \(\widehat P_2=P_2/\kappa\), the remaining normalized ordinary numerator must be the exact quotient
\[
\widehat U=\frac{\widehat P_2-R\widehat V}{Q},
\qquad \deg \widehat U\le L-8 .
\]
Here \(Q\ne0\) by the mixed nonuniform hypothesis. Polynomial divisibility and degree are actual checks, not automatic assumptions. The normalized discriminant then gives
\(H_s=\kappa(D\widehat V^2-\widehat U\widehat P_2)\).
Since the true singleton hull is monic of degree \(2L-15\), the leading coefficient of the bracket determines \(\kappa\ne0\) uniquely and its degree is a necessary check. All remaining labels and weights are then recovered by the established Cauchy theorem, subject to the true root, chronological, and individual-weight guards. Thus (1)--(5) remove the ordinary weight variables from a substantial part of the initial mixed-pool search.
