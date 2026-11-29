# Pure cubic with actual silent fourth: the whole star front is excluded

For strict real ten-stage order-eight SDIRK, assume the first row alone has nonzero quadratic defect, is silent in both weights, the nine other physical clocks are distinct, and the extra ordinarily silent **physical fourth** is actually reverse-live. Suppose the nine-site reverse and mixed numerators have degrees two and three. **No star front exists**, for either true ordinary eighth/ninth geometry. This holds in characteristic zero, and is not an increase in the global real interval **10–11**. Arithmetic front, and silent stages 2, 3, 5 remain separate.

## Four true ordinary nodes; the silent fourth calibrates only the profile

Use the [nine-site reduction and actual zero exclusions](../sdirk-eight-quadratic-pure-cubic-zero-fourth-fifth/README.md). A common root of the two numerator polynomials was already excluded, so take the coprime profile. In normalized clocks \(Y=X/\gamma,t=1/\gamma-1\), \(S(Y)=(t+1)^3L_3(Y/(t+1))\), \(L(Y)=(t+1)^4L_4(Y/(t+1))\), and \(h=S/T\) at every later physical stage; \(T\) is truly quadratic. The [signed ordinary cofactor](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md#signed-low-degree-cofactor-valid-at-shared-roots) gives \(T^2L+S R_3=\tau^2D_8\), \(\deg R_3\le3\), \(\tau=[Y^2]T\ne0\). On the star front write \(A=2+v,B=2-v,v^2=2\), \(h_a=(A-1)/2,h_b=(B-1)/2\). Fourth clock \(s\) is the **actual extra silent** \(z\). Its true amplitude \(H_4(s)\ne0\); it is *not* used as an ordinary node. The quadratic \(F=\Delta T\) is calibrated from actual \(A,B,s\), with \(\Delta=(B-A)(s-A)(s-B)H_4(s)\ne0\).

The original fifth tap cross gives the two complete [star fifth laws](../sdirk-eight-quadratic-pure-cubic-star-six-seven/README.md#the-genuine-weighted-fifth-quartic-and-the-two-complete-star-head-laws). Write the fifth normalized clock \(y=N/B_y\): in the gap branch \(y=(3s-1)/2\), retaining the original first fifth tap; in the contact branch \(h_5=H_4(y),\ y=-s-d_1/d_2\), retaining the true interpolated profile. The nonzero \(d_2\) follows from \(d_1,d_2\) coprime and the contact equation. These give a head parent \(f(s,t)\) of bidegree \((7,7)\) or \((4,11)\). The ordinary pegs are \(A,B,y,t\). In particular \(S(y),S(t)\ne0\), and the ordinary clocks \(C=c_9/\gamma,d=c_8/\gamma\) are distinct from them and one another.

Here is the four-node cofactor without a large Vandermonde. Interpolate \(R_1\) at \(A,B\) with values \(-F^2L/S\). Put
\[
 K_1(X)=(F(X)^2L(X)+S(X)R_1(X))/((X-A)(X-B)),\qquad
 K_2(X)=(S(t)K_1(X)-K_1(t)S(X))/(X-t).
\]
These are exact polynomial divisions, and \(\deg_X K_2=5\) on a genuine method. The primitive ordinary quartic is a nonzero scale of
\[
   W(X)=B_y^4\frac{S(y)K_2(X)-K_2(y)S(X)}{X-y}.
\]
This is the Bezoutian of \(K_2,S\) evaluated at the actual fifth. The polynomial identity for its coefficients is built before evaluating the ratio, so its genuine clock denominator is the only one cleared. It follows by first fixing the unknown cofactor at \(A,B\), then its remaining freedom at \(t,y\). Thus \(W(C)=W(d)=0\). The only common quartic factors removed are \((s-A)^2(s-B)^2\), paid by the star literal gaps. Its physical leading coefficient is nonzero because \(S(t),S(y),\tau,\Delta,B_y\) are all nonzero. No ordinary weight at the silent fourth was used.

## Reflected and arithmetic pairs give two independent rear constraints

The [ordinary rear comparisons](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quartic23-closed/README.md#two-exact-rear-comparisons) for an extra silent \(z=s\) give \((t-s)h(C)=k(C-s)h(t)\), where \(u=t-C\ne0,\ k=1+2u-u^2\). Write the cleared polynomial
\[
 G_1(u)=(t-s)S(t-u)F(t)-k(t-u-s)S(t)F(t-u).
\]
For the star rear, \(d=t-(2-u)\) and the second original comparison implies \((t-s)h(d)=k(d-s)h(t)\): substituting the first read into it and collecting the numerator gives \(u(t-s+u-2)\), and \(u\ne0\). The two nonterminal ordinary clocks are therefore roots of the **same** ratio equation. In centered coordinate \(w=C-(t-1)\) they are \(\pm w\), with \(w\ne0,\ \pm w\ne1\) by genuine distinctness. Form \(P(w)=G_1(1-w)/(w-1)\) and also the quartic \(W(t-1+w)\). If \(Q(w)=\sum q_iw^i\) has both these roots, its even quadratic and odd linear in \(w^2\) share a root. Hence necessarily
\[
   q_4q_1^2-q_2q_1q_3+q_0q_3^2=0 .
\]
This identity is valid even if the odd part loses degree or vanishes; only the true nonzero \(w\) was canceled. Applying it independently to the ratio and the weights gives two plane equations \(R,W_*\).

For the arithmetic rear, \(d=t-2u\), \(H_r=-2+u+4u^2-u^3\), \(J_r=2+3u-12u^2+4u^3\). The actual comparison gives
\((t-s)H_r h(d)+kJ_r(d-s)h(t)=0\). Let \(P(u)=G_1(u)/u\). The exact identity \(H_r k(2u)+k(u)J_r=-4u^2(3u-2)\) implies the finite common-root equations
\[
 P(u)=0,\qquad H_r [P(2u)-P(u)]/u-2(3u-2)(t-s-2u)S(t)F(t-2u)=0 .
\]
Their fixed \((4,6)\) Sylvester is necessary. Independently \(Q(u)=W(t-u)\) and \([Q(2u)-Q(u)]/u\) have a common root, giving a fixed \((4,3)\) weight Sylvester. The divided differences are exact polynomial identities. Neither \(H_r\) nor \(J_r\) is inverted, and an actual finite root kills a fixed Sylvester if a leading term drops.

Only true source factors are divided from the ratio plane: \((s-A)^3(s-B)^3(t-s)S(t)\) on the star rear or \((s-A)^{10}(s-B)^{10}(t-s)^2 S(t)^2\) on the arithmetic rear. The weight plane removes \(S(t), B_y^3 S(y)\) once (star) or twice (arithmetic); the arithmetic contact also removes \(B_y\) once. The two front orientations exchange \(A,B\); after a fixed nonzero scalar all three final plane equations are rational.

## Exact residual fourth-clock fibers

Compute \(N_R=\operatorname{Res}_s(f,R)\), \(N_W=\operatorname{Res}_s(f,W_*)\) at their nominal fourth grades. Any characteristic-zero solution annihilates both, even with a fourth-degree drop.

| Fifth / rear | Raw terminal degrees | Exact rational gcd degree | Degrees and multiplicities of its irreducibles |
| --- | --- | --- | --- |
| Gap / star | 204, 387 | 39 | \(3^3,6^3,3^4\) |
| Contact / star | 184, 507 | 33 | \(3^2,3^3,6^3\) |
| Gap / arithmetic | 722, 903 | 134 | \(18,3^4,2^7,3^{10},6^{10}\) |
| Contact / arithmetic | 642, 1183 | 124 | \(3^2,4^2,6^2,2^4,3^{10},6^{10}\) |

An exponent in the last column is a multiplicity, not a real-candidate count. On each **original** rational factor \(n\) work first over \(E=\mathbb Q[t]/n\). Recompute the actual degree of \(f\) there, making that polynomial monic (there is no identically-zero fourth parent). Remove from it, by exact gcd and division until coprime, factors that force a genuine source guard to vanish. Among the actual removals only \([X^2]F\ne0\), \(S(y)\ne0\), \(S(t)\ne0\), and the contact clock denominator \(B_y\ne0\) are needed: these follow from strict quadratic degree/nonzero head determinant, truly ordinary fifth/terminal, or the paid contact law. Two diagonal components have an identically zero guard. Otherwise the monic surviving fourth polynomial has degree at most six. This regularization is done **before reduction**; equality with a Gauss root only after reduction would not pay a division.

At \(p=1129\) and separately \(p=3001\), every diagonal factor keeps its degree and every coefficient used in the monic fourth has an invertible rational denominator. Hence first \(t\) and then \(s\) are integral at a prolongation of a chosen place. On every residual diagonal factor the true monic fourth and both original rear planes have joint gcd one, including all embeddings; the rear degrees need not be preserved for this last joint test. This contradicts existence even over an arbitrary characteristic-zero field. The four [stock Lean certificates](../../lean/RKCert/ReviewedNative/SDIRK8PureCubicStarSilentFourth.lean) check the complete Bézout identities after the original terminal gcd is removed, with full quotient grades up to 1059 at 1129, on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. They are not an end-to-end formalization of the tableau.

Run **proof.py** with python-flint 0.9.0. **direct.py** independently reconstructs all eight full projections at 3001: it computes the literal fifth predecessor weights at trial amplitudes zero/one, interpolates the signed ordinary cofactor directly at all four actual pegs, and builds both actual rear comparisons. It recovers the full bivariate planes on degree-certified, oversampled rectangular grids, then matches every coefficient of the two terminal eliminants for each of the four cases up to fixed nonzero scaling. --graph DIR selects the original fifth graph for an out-of-tree checkout.
