# No early Gauss, genuine silent eighth: lost tail amplitude coefficient excluded

This excludes the specific lost-tail-coefficient stratum of the affine-coprime genuine quintic in strict ten-stage order-eight SDIRK8 over any characteristic-zero field. Physical first has the sole nonzero quadratic defect and is ordinarily and reversely silent. The other nine physical clocks are distinct; eighth is the actual ordinarily silent, genuinely reverse-live row. The reverse numerator \(T\) is affine and the mixed numerator \(S\) is degree five and coprime to \(T\). Neither physically literal early clock is an \(\ell_4\) Gauss root. Both actual literal front phases are covered. No order or positivity is used. The regular nonzero tail coefficient is separate.

## Exact tail slope and finite diagonal, with total loss retained

Normalize \(T=X-r\) and the genuine mixed numerator so the actual normalized amplitude is \(h(X)=S(X)/T(X)\) on every nonfirst physical site. All physical \(T(c_i)\ne0\), and all ordinary \(S(c_i)\ne0\). By the [simple signed cofactor identity](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-early-gauss-closed/README.md#simple-cofactor-and-deflation-at-the-genuine-ordinary-gauss-clock), \(S=(U+VX)\ell_4+B\ell_3,\ V,B\ne0\), and \(D_8=(S/V)R_3+\lambda (X-r)^2\ell_4\) with monic \(R_3\). Here \(\ell_j\) are shifted monic Legendre polynomials.

The [degree-independent actual silent-eighth restriction](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md#a-paid-physical-inverse-column-and-the-fixed-gap) fixes \(u^3-4u^2-u+2=0\), with \(x=c_{10}=1-\gamma,\ c=c_9=x-\gamma u,\ c_8=2c-x,\ k=1+2u-u^2\). Its true penultimate relation is \(2h(c)=k h(x)\). Neither that relation nor the proof below assigns ordinary weight to physical eighth.

Let \(a=\gamma A_0,b=\gamma B_0\) be the actual two literal early clocks, \(h_a,h_b\) their nonzero actual amplitudes, \(L_a=\ell_4(a),L_b=\ell_4(b)\), and \(\Delta=(b-a)L_aL_b\ne0\). Their two literal equations give
\[
\begin{aligned}
 \Delta S &= S_0(X,r)+B J(X),\\
 S_0 &= \ell_4(X)\{(b-X)L_b(a-r)h_a+(X-a)L_a(b-r)h_b\},\\
 J &= \Delta\ell_3(X)-\ell_4(X)\{(b-X)L_b\ell_3(a)+(X-a)L_a\ell_3(b)\}.
\end{aligned}
\]
This is exactly equivalent at the two early pegs and invokes no rank three yet. The actual tail relation becomes
\[
  C(r) B+E(r)=0,\ \
 C(r)=2(x-r)J(c)-k(c-r)J(x),\ \
 E(r)=2(x-r)S_0(c)-k(c-r)S_0(x).
\]
The **actual loss** treated here is \(C(r)=0\), hence \(E(r)=0\). This is not the leading coefficient loss of a resultant. Over the exact field \(\mathbb Q(t,u)\), \(2t^2=1\), with the fixed monic cubic in \(u\), write \(C=C_0+C_1 r\) and \(E=E_0+E_1 r+E_2 r^2\). Exact calculation gives \(\gcd_\gamma(C_0,C_1)=\gamma\) monic. Therefore with strict \(\gamma\ne0\), a true solution to \(C=0\) has \(C_1\ne0\); no simultaneous loss has been dropped. Now
\[
 R=C_1^2E_0-C_0C_1E_1+C_0^2E_2=0
\]
is the padded \(r\)-resultant. Its exact degree in \(\gamma\) is \(35\). Exact division by
\[
 \gamma^4\, L_a L_b\, (x-a)(x-b)(c-a)(c-b)
\]
leaves the full diagonal of degree \(19\). Every listed factor is a real source unit from strictness, the no-early-Gauss scope, or distinct physical sites; no reduction-based filter is used. Native `affineQuadraticResultant` does not assume the \(r\) leading pivots.

At \(p=1031,t=279,u=316\) the two defining algebraic roots are simple, in disjoint degree-two and degree-three coefficient fields. Every residual diagonal retains its exact degree. Complete simple factors are \(2,7,10\) for star, and \(1,4,14\) for arithmetic front. All six fields have \(C_1\) a unit, so actual \(r\) has well-defined integral reduction \(-C_0/C_1\). The replay verifies both true tail equations there and all retained physical nonpole guards. This does not require that the original tableau reduces.

## Actual fourth and a normalized degree-six cofactor cut

At \(q=\gamma s=c_4\), use genuine \(H_4(s)\) from the [literal clean pure-four graph](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure23-closed/README.md#rational-profile-pure-graphs-and-quadratic-literal-sixthseventh). Put \(E_2=(s-A_0)(s-B_0)\); the two exact polynomials
\[
 Q_0=(S_0(q)-\Delta(q-r)H_4(s))/E_2,\qquad Q_1=J(q)/E_2
\]
give \(Q_0+B Q_1=0\). The actual two earlier pads are nonzero. Both fourth parents retain full degree three and have gcd one in all six coefficient fields. Thus \(Q_1(s)=0\) would force an integral common root of \(Q_1,Q_0\), impossible. In the true case use the homogeneous profile
\[
 \widehat S=Q_1 S_0-Q_0 J=Q_1\Delta S .
\]
Here \(Q_0,Q_1\) depend on \(s\). Native `fourthProfile` checks the homogeneous substitution. In the ordinary cofactor the actual profile remains on the correct physical labels.

At the five genuine ordinary pegs \(a,b,c,x,q\), the four \(\widehat S\) columns are \(\widehat S,X\widehat S,X^2\widehat S,X^3\widehat S\), and the remaining column is \(P=(X-r)^2\ell_4\). The augmented determinant vanishes. Put \(X_0(s)=\widehat S(x)\). The amplitude column values at \(a,b,q\) have the common factor \(Q_1\), with coefficients \(\Delta(a-r)h_a,\Delta(b-r)h_b,\Delta(q-r)H_4(s)\) exactly as polynomial expressions in \(s\). At \(c,x\) the common factor is \(X_0\), with respective constants \(\chi=k(c-r)/(2(x-r))\) and \(1\), because both \(C,E\) vanish at the actual \(r\). The actual nonpole and terminal guards make \(Q_1,X_0\) nonzero at the true \(s\).

Expand along the \(P\) column. The other four columns give a four-node Vandermonde times their \(\widehat S\) values. If the removed row is one of \(a,b,q\), its term has \(Q_1^2 X_0^2\); if it is \(c,x\), it has \(Q_1^3 X_0\). Thus the raw determinant divided by \(Q_1^2 X_0\) is an explicit polynomial \(E_*(s)\) of degree at most ten: when \(q\) is not removed, the largest contributions are from the degree-four scaled fourth amplitude, one scalar factor of degree three, and a degree-three Vandermonde in \(q\). When \(q\) is removed, \(P(q)\) has degree six and the remaining scalar factor has degree three. The [native normalized Laplace lemma](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticSilentEightLostTailSlope.lean) performs the safe cancellation.

At each prospective collision \(q=a,b,c,x\) the actual polynomial determinant has repeated rows, so vanishes. At those **prospective scalar points**, the replay checks that both \(Q_1\) and \(X_0\) are units in every base coefficient field at this place. Hence the corresponding polynomial factor \(E_*\) really vanishes at these exact prospective points, not just after reduction. Their actual clocks are distinct in the original candidate. Thus
\[
              E_*(s)\big/\!\prod_{\xi\in\{a,b,c,x\}}(\gamma s-\xi)
\]
is polynomial of degree at most six and also vanishes at any actual distinct fourth. Its denominator as a polynomial is monic after a unit \(\gamma^4\); reduction agrees with the exact quotient. The replay checks that in every field the reduced quotient is full degree six, making \(s\) integral. This proof never divides a potentially zero reduced clock difference, and source nonzero \(Q_1,X_0\) at the actual \(s\) is established separately.

## Literal fifth in every complete field

All six degree-six \(s\) parents are fully factored, giving \(12\) and \(9\) fields for the two fronts. At each, the reconstructed \(\widehat S\) is genuinely degree five in reduction. At least one of the genuine four-peg matrices is a unit determinant for the three lower coefficients of \(R_3\) and its cofactor scalar. This is checked, not assumed from genericity. Exact local specialization reconstructs the true scaled ordinary product, checks its fifth known peg and divides out all five known ordinary factors. The remaining cubic contains the **actual physical fifth**, ordinarily active when eighth is silent.

The two literal fifth cubics are computed just as in the [one-Gauss fifth proof](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-early-gauss-closed/README.md#actual-fifth-not-an-exchanged-cofactor-root): actual earlier amplitudes and cubed clocks determine the two physical pure-four reads, and true \(h(Y)=\widehat S(\gamma Y)/(Q_1\Delta(\gamma Y-r))\) is multiplied by its actual denominator. Only three true literal predecessor pads are removed. The two resulting full cubics and the actual ordinary missing cubic have gcd one in all \(21\) fields. The resulting contradiction is on scalar data, not a claim of weighted good reduction.

Run `python3 check_tail_slope.py` with `python-flint==0.9.0` for the complete standalone exact replay. The three native scalar lemmas were checked with Lean/Mathlib `4.36.0`. The full chronology and arithmetic are source-level. This does not exclude the regular no-early-contact \(C(r)\ne0\) chart or other cases. The unrestricted strict SDIRK8 interval remains **10–11**.
