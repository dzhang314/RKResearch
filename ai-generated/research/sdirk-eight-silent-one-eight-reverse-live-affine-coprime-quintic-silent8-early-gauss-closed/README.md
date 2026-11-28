# Affine-coprime genuine quintic, actual silent eighth and an early ordinary Gauss contact

This excludes both literal fronts and either physically early contact (stage \(2\) or \(3\)) over any characteristic-zero field. The method is ten-stage strict SDIRK8 in the nine-site reverse-live chart: first is ordinarily and reversely silent with the sole nonzero quadratic defect, and the other nine physical clocks are distinct. Eighth alone among those nine is ordinarily silent and genuinely reverse-live. The true reverse numerator \(T\) is affine and the mixed numerator \(S\) is genuine quintic with \(\gcd(T,S)=1\). One of the two literal early clocks is a zero of the shifted quartic Legendre polynomial. This proof does not need a pure-\(L_5\) hypothesis and does not use order or positivity of the field.

## Simple cofactor and deflation at the genuine ordinary Gauss clock

Use the [rank-safe signed equation](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure23-closed/README.md#explicit-rank-safe-ordinary-cubic-cofactor) \(B(S,D_8)=\lambda T^2,\ \lambda\ne0\), with \(B(S,P)=S W_P-P W_S\) and \(W_P\) the polynomial divided-difference integral. Rescale as needed so \(T=X-r\) and actual normalized \(h=S/T\). No physical nonfirst clock is \(r\), since \(S(r)\ne0\) and \(S(c_i)=T(c_i)h_i\). Write
\[
                 S=(U+VX)\ell_4+B_3\ell_3,\qquad V,B_3\ne0
\]
in shifted monic Legendre polynomials. If \(B_3=0\), \(S,W_S\) share the root of the affine factor of \(S\), contradictory to the signed identity and coprimality.

A simpler cofactor works directly. For any \(T\) of degree at most two,
\[
 W_{T^2\ell_4}=T^2 W_{\ell_4},\qquad
 B(S,T^2\ell_4)=\frac{B_3}{2800}T^2.
\]
Indeed the first product difference adds only the integral of \(\ell_4\) times a polynomial of degree at most three in its integration variable. This vanishes by the true orthogonality of \(\ell_4\). Also \(W_S=(U+VX)W_{\ell_4}+B_3W_{\ell_3}\), and the adjacent monic Legendre Bézout \(\ell_3W_{\ell_4}-\ell_4W_{\ell_3}=1/2800\) is exact. See `check_simple_cofactor.py`, which verifies both affine and quadratic polynomials symbolically. This identity involves no numerator evaluation at the actual silent stage. For affine \(T\), reducing the paid equation modulo \(S\) gives the true shape \(D_8=(S/V)R_3+\mu T^2\ell_4\) with \(R_3\) monic cubic, since \(\gcd(S,W_S)=1\) and the second term has degree six. For a coprime quadratic \(T\) and genuine quintic \(S\) the same identity is available after accounting for the degree-eight leading coefficient of \(T^2\ell_4\), but no quadratic branch is excluded here.

Let \(G\) be the genuine ordinary early Gauss clock with \(\ell_4(G)=0\). Since \(S(G)\ne0\) and \(D_8(G)=0\), actually \(R_3(G)=0\). No cofactor value is divided there. Thus
\[
 \frac{D_8(X)}{X-G}=\frac{S(X)}{V} R_2(X)+\mu K_G(X),\qquad
 K_G(X)=(X-r)^2\frac{\ell_4(X)}{X-G},
\]
with \(R_2\) monic quadratic. This is an exact deflation by a **true ordinary peg**, not an inferred reduced Gauss contact. The fraction in \(K_G\) is an exact synthetic division of a polynomial. The [Lean scalar companion](../../lean/RKCert/ReviewedNative/SDIRK8AffineCoprimeQuinticGaussDeflation.lean) verifies the equivalent homogeneous Gauss deflation and the simpler product cofactor.

## Four orientations, preserving tail-slope loss first

The [actual silent-eighth fixed cubic](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md#a-paid-physical-inverse-column-and-the-fixed-gap) gives \(u^3-4u^2-u+2=0\), \(x=c_{10}=1-\gamma,\ c=c_9=x-\gamma u,\ c_8=2c-x\), and the true relation \(2h(c)=k h(x)\), \(k=1+2u-u^2\). This is not an ordinarily weighted arithmetic-rear case. Normalize the two literal early clocks \(c_2=\gamma A_0,c_3=\gamma B_0\). Select the actual early Gauss label \(G=\gamma G_0\), and let \(F\) be the other actual early clock. Both \(G_0,F/\gamma\) are literal constants in the quadratic front orientation \(2t^2=1\); the model uses \(\gamma=G/G_0\). Let \(h_G,h_F\) denote their true literal cubic amplitudes. Throughout they are genuine nonzero.

Work in the exact finite algebra defined by \(2t^2=1,\ u^3-4u^2-u+2=0,\ \ell_4(G)=0\). There is no need to assume the quartic remains irreducible in the compositum. Exact multiplication matrices prove inverses for \(G_0,\ell_3(G),\ell_4(F)\), and the scalar denominator of the literal \(H_4\) cubic. Thus there is no double early contact; the other early quartic value is actually nonzero. All rational denominators used are units at the selected place, checked upon reduction.

The first two literal reads give
\[
 B_3(r)=h_G(G-r)/\ell_3(G),\quad
 L(r)=[h_F(F-r)-B_3(r)\ell_3(F)]/\ell_4(F),
\]
and \(S=S_0+V S_1\) for
\[
 S_0=L(r)\ell_4+B_3(r)\ell_3,\qquad S_1=(X-F)\ell_4.
\]
The genuine penultimate comparison \(2(x-r)S(c)-k(c-r)S(x)=0\) gives \(a_1(r)V+b_1(r)=0\) with \(a_1\) nominally linear and \(b_1\) quadratic. The simultaneous loss \(a_1=b_1=0\) is explicitly checked **before** reconstructing a profile. At \(p=1031,t=279,u=316\), both fixed polynomials for \(t,u\) have simple roots, defining a place of the exact compositum of their disjoint degree-two and degree-three fields. The full monic Gauss quartic factors in degrees \(1,1,2\), all retained. In each of these fields for all four front/label orientations, \(a_1,b_1\) retain full degrees and gcd one. If the actual \(a_1\) vanished, its full unit-leading linear parent would give an integral \(r\), whose reduction cannot also annihilate \(b_1\). Thus the tail slope is a genuine exact nonzero factor in every candidate. No polynomial with both vanishing tail coefficients is removed by a residue assumption.

Now the true homogeneous profile is \(\widehat S=a_1 S=a_1 S_0-b_1 S_1\). Its leading quintic coefficient is \(-b_1\ne0\). The pure-four graph gives the actual cubic amplitude \(H_4(s)\) at \(q=\gamma s=c_4\); substitute
\[
             \widehat S(\gamma s)-a_1(\gamma s-r)H_4(s)=0 .
\]
Its exact quotient \(Q_4(s)\) by \((s-A_0)(s-B_0)\) has bidegree \((r,s)=(2,3)\), with actual distinctness making the pads genuine nonzero.

## Exact \(r\) ingress and full guarded fibers

At the four **ordinary** non-Gauss pegs \(F,c,x,q\), the deflated \(D_8/(X-G)\) forces the four-column relation on \(\widehat S,X\widehat S,K_G,X^2\widehat S\) with monic last coefficient after a common scale. Use the polynomial divided Vandermonde determinant as in the [pure-quintic peg method](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure47-closed/README.md). Its bidegree is \((8,4)\). Exact division by \((r-F)(r-c)(r-x)\), all original-field nonpole factors, leaves \(D_1(r,s)\) of bidegree \((5,4)\). No reduced pole or reduced clock coincidence is presumed impossible.

The padded \(s\)-resultant \(R=\operatorname{Res}_s(Q_4,D_1)\) has exact \(r\)-degree \(23=3\cdot5+4\cdot2\). The replay independently checks it in each reduced Gauss field via nominal \(7\times7\) Gaussian determinant on 24 distinct scalar \(r\) nodes, sufficient for the degree cap. The exact factorization is
\[
 R=a_1^3 b_1\, C_{\rm p}\, E_x^3\, Z,\qquad
 C_{\rm p}=(x-r)(c-r)C_3,\quad
 C_3=\frac{\widehat S(r)}{(G-r)(F-r)(x-r)(c-r)},\quad
 E_x=\frac{\widehat S(x)}{r-x},
\]
with \(C_3\) degree three, \(E_x\) degree one, and \(Z\) degree ten. The displayed divisions and product identities are checked in the exact base algebra. Each factor removed is genuinely nonzero: the tail slope and leading quintic coefficient; actual nonpole \(r\notin\{G,F,x,c\}\) with coprime \(\widehat S(r)\ne0\); and the true ordinary terminal amplitude \(\widehat S(x)\ne0\). The fact that certain factors vanish in a reduced root field is not used as a source guard.

At the chosen place every \(Z\) retains degree ten with unit leading; all its factors are retained. In each \(r\) field \(Q_4,D_1\) remain full degrees \(3,4\) with linear gcd. This makes actual \(r,s\) integral in succession (and their residues unique within each selected factor). Across the four orientations all \(29\) selected \(r\)/actual-fourth fibers are exhausted. No \(\gamma,r,s\) root or determinant pivot is inferred from a degree lost in reduction.

## Actual fifth, not an exchanged cofactor root

The four roots \(F,c,x,q\) belong to \(\widehat V D_8/(X-G)=\widehat S R_2+\mu' K_G\), where \(\widehat V=[X^5]\widehat S\ne0\). In each of the \(29\) fields at least one of the true three-peg coefficient matrices (columns \(\widehat S,X\widehat S,K_G\)) is a unit determinant. This supplies integral coefficients of the actual monic \(R_2\) and multiplier in that field. The replay never assumes a generic chosen pivot before checking it. It checks the fourth peg and divides by the four known factors, obtaining the actual ordinary missing cubic for stages \(5,6,7\) up to a common nonzero leading scale. In particular the **physical fifth** is an actual ordinary root; no assignment of ordinary weight is made at silent eight.

The [rational pure-four literal reads](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure23-closed/README.md#rational-profile-pure-graphs-and-quadratic-literal-sixthseventh) give two distinct fifth necessities. At prospective normalized \(Y\), use the actual first-three predecessor interpolants of their amplitudes and cubed clocks and the true \(M_0,M_1,M_2\). Substitute \(h(Y)=\widehat S(\gamma Y)/(a_1(\gamma Y-r))\), clearing only the true denominator; the row and graph formulas agree at each actually earlier normalized clock, so subtract only their three true pads. This gives two cubics, one from \(A'\boldsymbol h\), the other from the actual fourth-grade cubic residual. In all \(29\) fields those cubics and the ordinary missing cubic have gcd one. An actual fifth therefore cannot exist. The argument does not require the unknown tableau and its weights to have good reduction.

Run `python3 check_simple_cofactor.py` and `python3 check_local.py` with `python-flint==0.9.0`. This reconstructs the complete exact proof and local fibers without adjacent source executables. Four native scalar lemmas were checked with Lean and matching Mathlib `4.36.0`. The full chronology and finite elimination remain source-level. Mixed actual silent eighth with **neither** literal early Gauss contact, other mixed placements, and other unresolved support patterns are separate. There is no change to the unrestricted **10–11** interval.
