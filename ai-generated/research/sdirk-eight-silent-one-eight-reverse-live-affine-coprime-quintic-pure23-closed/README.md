# Affine-coprime genuine quintic: explicit cofactor, literal chronology, and pure \(L_5\) silent 2/3 exclusion

Scope: strict ten-stage SDIRK8 over a characteristic-zero field. Physical first is ordinarily and reversely silent and is the only nonzero quadratic-defect row. The other nine actual clocks are distinct; eight have nonzero ordinary weights, and one ordinarily silent row \(\zeta\) has actual nonzero reverse read at a separate clock \(z\). Assume \(\deg T=1,\deg S=5,\gcd(T,S)=1\) for the actual interpolating reverse and mixed numerators. The cofactor and quadratic chronology gates below apply to the full scoped affine-coprime genuine quintic. The **exclusion** proved here has the extra hypotheses \(S\propto L_5\) and literal \(\zeta=2\) or \(3\); it covers both literal fronts and both ordinarily weighted eighth rears. No ordering is used.

## Explicit rank-safe ordinary cubic cofactor

Let \(D_8\) be the monic ordinary nodal polynomial, \(D_9=(X-z)D_8\) the monic physical nonfirst nodal polynomial, and \(I(X^j)=1/(j+1)\). Use \(W_U(X)=I_Y((U(X)-U(Y))/(X-Y))\), and \(B(S,U)=S W_U-U W_S\). From the [actual nine-site paid equations](../sdirk-eight-silent-one-nine-site-pade/README.md) no physical nonfirst site is a root of \(T\), since \(S(c_i)=T(c_i)h_i\) and \(S,T\) are coprime. Every ordinary \(S(c_i)\ne0\) by the actual deflated relation \(b_iD_8'(c_i)h_i=\mu T(c_i)\), \(\mu\ne0\). The joined divided difference \((D_8(X)S(Y)-S(X)D_8(Y))/(X-Y)\) has \(Y\)-degree at most seven. Applying the paid eight ordinary quadrature weights and the actual barycentric values gives
\[
                          B(S,D_8)=\lambda T^2,\qquad \lambda\ne0 .
\]
Thus \(\gcd(S,W_S)=1\) already follows: a common zero would be a zero of \(T\), incompatible with \(\gcd(S,T)=1\). No new determinant pivot is assumed.

Normalize \(S_*=S/[X^5]S\) and \(T_*=X-r\), absorbing their scale into \(\lambda\). For shifted monic Legendre polynomials \(\ell_j=L_j/\binom{2j}{j}\), the paid \(I(X^jS)=0,\ 0\le j\le2\), gives
\[
 S_*=(X-\sigma)\ell_4+\beta\ell_3,\qquad \beta\ne0 .
\]
If \(\beta=0\), both \(S_*\) and \(W_{S_*}=(X-\sigma)W_{\ell_4}\) would vanish at \(\sigma\), contrary to the preceding coprimality. The exact homogeneous cofactor is
\[
 P_\#=-180\beta\ell_2+2800\beta(2r-\sigma-\tfrac12)\ell_3
                    +2800((r-\sigma)^2-\beta)\ell_4 ,
 \qquad B(S_*,P_\#)=\beta(X-r)^2 .
\]
Therefore the actual ordinary product is
\[
                         D_8=S_*R_3+(\lambda/\beta)P_\# ,
 \qquad R_3\ \text{monic cubic}.
\]
This follows by reducing the signed identity modulo \(S_*\) and cancelling the proven unit \(W_{S_*}\). Conversely the cubic multiple contributes zero because the divided difference of any cubic integrates against \(S_*\) through degree two. The [exact replay](check_general_cofactor.py) checks the full polynomial identity and the pure-\(L_5\) specialization. The [native companion](../../lean/RKCert/ReviewedNative/SDIRK8AffineCoprimeQuinticShape.lean) checks the triangular coefficient solve homogeneously, without a \(\beta\) inverse.

The genuine missing-moment correction is retained. With \(\delta=\sum_i b_i c_i^8-1/9\), paid \(\boldsymbol b^{\mathsf T}C^j\boldsymbol h=0\) through \(j=4\) implies actual read of \(X^3 S_*\) zero. Hence
\[
 -\delta=I(X^3 S_*)=(\beta+4/63)/2800=I(D_8).
\]
This is the actual-\(\delta\) argument in the [nine-site packet](../sdirk-eight-silent-one-nine-site-pade/README.md), with its explicit monic Legendre constant. The physical signed identity, independent of which literal row is silent, is
\[
 B(S_*,D_9)-S_* I(X^3 S_*)=\lambda(X-z)(X-r)^2 .
\]
In particular its corrected right side has degree at most three. Neither the formula nor the proof asserts ordinary precision eight in general. It is true when \(S\propto L_5\) because that particular normalized coefficient makes \(\delta=0\).

## Rational-profile pure graphs and quadratic literal sixth/seventh

Rescale the actual normalized cubic amplitude to \(h(X)=S(X)/T(X)\) on the nine nonfirst clocks; the pure column \(\boldsymbol h=(A-\gamma I)\boldsymbol g\) normalized by \(\gamma^3\) has \(h_1=0\). The [saturated paid flags](../sdirk-eight-saturation/README.md) and their [actual pure rows](../sdirk-eight-silent-one-eight-reverse-vanish/README.md) give \(F_4=\operatorname{Ann}(W_3)\), \(F_5=\operatorname{Ann}(W_2)\), with \(W_3\) spanned by the first four ordinary clock rows and \(\boldsymbol w,\boldsymbol w C\), and \(W_2\) by the first three ordinary clock rows and \(\boldsymbol w\). The first coordinate axis lies in both pure spaces. The polynomial \(L_4(\boldsymbol c)\) belongs to \(F_4\) by precision seven and the paid scalar \(w\) moments, and \(L_3(\boldsymbol c),L_4(\boldsymbol c)\) belong to \(F_5\). Multiplying the pure grade-three \(\boldsymbol h\) by clocks gives the remaining directions. On the nine nonfirst sites this yields the bases
\[
 F_4:\ h,Xh,L_4;\qquad F_5:\ h,Xh,X^2h,L_3,L_4 .
\]
Indeed a purported dependence, after multiplying by \(T\), has numerator \(\ell S+T P\) of degree at most seven and vanishes at nine distinct clocks. It is the zero polynomial. At \(r\) one gets \(T\mid\ell\), after which \(\deg S=5>\deg P\) forces \(\ell=P=0\). This polynomial independence is checked natively. The actual first-axis contribution is retained separately.

Consequently the [paid literal clean graph](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole67-clean-bridge/README.md#the-physical-pure-four-graph) through the fifth still works for this rational profile, without importing a common-root condition. Its literal fourth \(H_4(s)\), actual two-front normalized clocks \(A_0,B_0\), \(D(s)\ne0\), and genuine equations
\[
 D(s)(v-\ell_v(Y)h(Y))=R_v(s)(L_4(\gamma Y)-\ell_L(Y)h(Y))
\]
for \(v_A=A'\boldsymbol h,\ v_\tau=(A\boldsymbol c^{\odot3}-\boldsymbol c^{\odot4}/4)/\gamma^4\) use only the rank just proved and earlier literal reads. Here \(A'=A/\gamma\), \(Y=c_i/\gamma\), and \(\ell_v,\ell_L\) are affine interpolants from the first two nonfirst actual amplitudes. The strict predecessor moments after separating actual stage one are \(M_j\), with
\[
 M_0=Y-1-2h,\quad M_1=Y^2/2-Y-2h,\quad M_2=Y^3/3-Y^2-4h/3,\quad
 M_3=Y^4/4-Y^3-2h+v_\tau .
\]
At true sixth let \(P_3\) interpolate its four actual nonfirst predecessor amplitudes. The row imposes \(D(s)(v_A-h)=\sum_{j=0}^3 [Y^j]P_3 D(s)M_j\). Clear \(T(\gamma Y)\), known actual nonzero. Its numerator has degree at most six: \(h\) has numerator degree five; the pure-four multipliers are affine; the scalar terms multiplied by the affine \(T\) have degree at most five. The preceding four normalized clocks are true padded zeros by evaluating their own actual rows and assigning zero to unavailable strict predecessor taps. Hence the actual sixth satisfies a polynomial of degree **at most two**, after dividing only the genuine four distinct-clock factors.

At seventh use \(P_4\) interpolating the five actual predecessors and \(M_4=Y^5/5-Y^4-2h+v_\pi\), \(v_\pi=(A\boldsymbol c^{\odot4}-\boldsymbol c^{\odot5}/5)/\gamma^5\in F_5\). Its pure-five representation uses a quadratic multiplier of \(h\) plus \(L_3,L_4\). Thus clearing \(T\) yields degree at most seven, and the five actual pads leave another polynomial of degree at most two. This is a necessary condition with all leading losses retained. The early \(v_\pi\) values can be read before seventh from \(M_4=-\sum_{j=0}^3[Y^j]E_4 M_j\), where \(E_4\) is the product of actual clocks \(2,3,4,5\) in normalized coordinates: every nonfirst strict predecessor through stage six is a root of it. The pure-five graph coefficients remain true unknowns if their early linear system drops rank; a Cramer pivot is not assumed. Neither quadratic stage gate assigns ordinary weight at \(\zeta\), substitutes a continued profile at a hole, or makes a global exclusion.

## Exact pure-quintic literal orientations

For \(S\propto L_5\) the two nonzero early amplitudes \(h_A,h_B\) determine the affine denominator \(Q(X)=\gamma q_0+q_1 X\) by their actual values. With \(a=\gamma A_0,\ b=\gamma B_0\) and \(L_a=L_5(a),L_b=L_5(b)\), set
\[
 \Delta=(B_0-A_0)h_Ah_B,\quad q_0=B_0h_BL_a-A_0h_AL_b,\quad
 q_1=h_A L_b-h_B L_a .
\]
The normalized actual profile is \(\gamma\Delta L_5(X)/Q(X)\). All \(\Delta,L_a,L_b,q_1\) are source units; \(Q\) is affine and coprime to \(L_5\). The exact true fourth equation
\[
 H_4(s)(q_0+q_1s)-\Delta L_5(\gamma s)=0
\]
after the two actual pads \(s-A_0,s-B_0\) is a cubic. No silent amplitude is fabricated.

Use \(x=1-\gamma,\ c=x-\gamma u,\ k=1+2u-u^2\), and the actual \(z=a\) or \(b\) separately. The genuine penultimate comparison \((x-z)h(c)=k(c-z)h(x)\) gives \(G(u,\gamma)\) after clearing the true \(Q\) denominators and dividing only the real pad \(u\). Its bidegree in \((u,\gamma)\) is \((4,12)\). In star rear \(d=x-\gamma(2-u)\) use \((2-u)h(c)-u h(d)+(2u-2)k h(x)=0\); divide by \(u(u-1)(u-2)\) after clearing. In arithmetic rear \(d=x-2\gamma u\) use the actual \(H_{\rm r}h(d)+2J_{\rm r}h(c)-kJ_{\rm r}h(x)=0\), with \(H_{\rm r}=-2+u+4u^2-u^3,\ J_{\rm r}=2+3u-12u^2+4u^3\); divide only by \(u^2\) after clearing. These actual comparisons depend only on literal rear and distinctness, as in the [affine-coprime quartic chronology](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quartic23-closed/README.md#two-exact-rear-comparisons). The \(F(u,\gamma)\) bidegrees are \((4,17)\) and \((7,17)\). Both full exact padded \(u\)-resultants have degrees \(116,152\) respectively.

Remove only exact factors \(\gamma^{16}\) or \(\gamma^{17}\), \(L_aL_b Q(x)^3\), and
\[
 C_{20}=\frac{q_1^5 L_5(-\gamma q_0/q_1)}{L_a L_b}\ne0
\]
from coprimality. In arithmetic rear remove the exact terminal amplitude factor \(L_5(x)/(2x-1)\) of degree four, necessarily nonzero from \(L_5(x)\ne0\); this does not divide a possible reduced terminal contact. For arithmetic front with \(\zeta=3\) additionally remove \((x-z)^2\) or \(x-z\) respectively, genuine by distinctness. Exact multiplication verifies the displayed factorizations in \(\mathbb Q(t)[\gamma]\) and gives retained \(\gamma\)-degrees \(52,52,83,83,52,50,83,82\) in lexicographic front/rear/slot order (star before arithmetic).

The five true ordinary pegs are the other literal clock and actual \(8,9,10,4\). Their evaluation of \(D_8=\ell_5 R_3+\lambda P_Q\), where \(B(\ell_5,P_Q)=Q^2\), forces the five-row determinant of \(L_5,XL_5,X^2L_5,P_Q,X^3L_5\). Use its quotient by the **genuine** Vandermonde of those five actual clocks. The polynomial quotient is computed by Newton divided differences: for a monomial \(X^n\) its \(i\)th row is the complete homogeneous polynomial of degree \(n-i\) on the first \(i+1\) nodes. Thus the replay works even on coincident **residue** nodes, without dividing any reduced difference or choosing a rank-four pivot.

At \(p=1009,t=285\) all eight exact \(\gamma\) degrees are preserved. Every irreducible reduction is retained, including multiplicities; in all 43 \(\gamma\) fields, both gap parents and the actual fourth cubic retain full degrees. The complete gap gcd is factored over each field; its 52 residue extensions include linear and quadratic factors. In each, the five-peg divided determinant and actual fourth cubic in \(s\) have gcd one. The full-degree unit-leading parents successively make actual \(\gamma,u,s\) algebraic and integral at a place above this simple \(t\)-embedding. No good reduction of the tableau, weight, or denominator values is assumed. No inference about actual fifth is needed for this particular exclusion.

Run `python3 check_general_cofactor.py` and `python3 pure5_local.py` with `python-flint==0.9.0`. Three native lemmas were checked using Lean and matching Mathlib `4.36.0`; the full flag extraction and arithmetic are source-level. This does not yet exclude mixed \(S\), the other pure-quintic placements, or arbitrary ten-stage strict SDIRK8. Its unrestricted interval remains **10–11**.
