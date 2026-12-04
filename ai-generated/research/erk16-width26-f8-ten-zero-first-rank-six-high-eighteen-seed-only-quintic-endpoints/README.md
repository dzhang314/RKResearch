# The lower-capacity quintic cannot vanish at either endpoint

Use the [eighteen-site hull reduction](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-hulls/README.md) in the real original width-26 order-sixteen chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen numerical quadratic-seed labels on eighteen physical seed sites, and seed-supported \(P=E_8^\perp\). Assume its lower capacity \(q=h-4=1\). Then the genuine monic quintic \(J\) satisfies \(J(0)J(1)\ne0\). In particular the literal origin must be an individually live offseed site. The lower-capacity quintic with both endpoint reads nonzero and the separate upper localized \(q=h-3=2\) still remain.

## 1. Reduce to a quartic and a quadratic

The five individually live offseed abscissae are distinct, their hull \(H\) has both endpoints in \(JH\), and \(G=JH/[X(X-1)]\) is monic degree eight and orthogonal to degrees through five for \(X(1-X)\). Let \(a\) be the first physically nonzero living offseed clock and \(b\) the penultimate physically living offseed clock. Then \(a\ne0,1\), \(b\ne1\), and \(a\ne b\) by five distinct clocks and original chronology. There is no assumption \(b\ne0\).

Suppose \(J(0)=0\) and write \(J=XJ_4\). The previous exact forward law then supplies both \(\int_0^a J=0\) and \(\int_0^a XJ=0\), on original offseed row \(a\), because every earlier living offseed input has clock zero and the scalar polynomial vanishes there. These are degree-five and degree-six input tests, both using actual \(F_6\) uniform traces and \(F_7\) primitives. The original reflected row at \(b\) gives \(\int_b^1(1-X)J=0\): the paid seed fit of \(J\) lies in \(\mathbf d\mathbb R[X]_{\le3}\), so multiplying by \(1-X\) still advances in \(ND_5\subset D_6\), zero offseed, and the factor \(1-X\) kills the only later living clock. Thus
\[
        \int_0^a XJ_4=0,\qquad \int_0^a X^2J_4=0,\qquad
        \int_b^1 X(1-X)J_4=0 .
\]
As \(H\) contains the actual \(a,b,1\), one has \(G=J_4(X)(X-a)(X-b)S(X)\) for a monic quadratic \(S\), also when some roots coincide between \(J_4\) and \(H\). The three integral equations and the six low orthogonality equations for \(G\) will be shown inconsistent.

Once \(J(0)\ne0\) is proved, the literal origin cannot be onseed, since the actual uniform pure trace would force \(J(0)=0\). It cannot be silent offseed, since the full silent-axis kernel is already paid. Thus it is the first individually live offseed coordinate, at zero. In particular the penultimate live offseed clock \(b\ne0\). If \(J(1)=0\), the reflected law gives also \(\int_b^1 J=0\), since the unmarked paid \(\mathbf d\)-fit has degree at most three and \(J(1)=0\) kills the only later living term. Together with the known \(\int_b^1(1-X)J=0\) and \(\int_0^a XJ=0\), reflection \(X\mapsto1-X\) and exchange of the two recipients gives precisely the same three equations for the reflected monic quartic. Its new \(a'=1-b\) is neither zero nor one, its \(b'=1-a\) is not one, and they are distinct. Thus the first obstruction applies equally to \(J(1)=0\).

## 2. An exact moment pencil

The two left equations imply
\[
  J_4(X)=X^4+a u X^3+a^2 v X^2-a^3\left[\tfrac65(u+v)+\tfrac87\right]X
                                  +a^4\left[\tfrac25 u+\tfrac3{10} v+\tfrac37\right] .
\]
This is the monic quartic in \(X/a\) from the positive two-moment system, with its linear and constant coefficients solved. Write the right primitive of \(J_4\) in the form \((b-1)^2(C+Uu+Dv)\), with coefficients polynomial in \(a,b\). The exact monomial integrals defining those coefficients are \((1-b^{i+2})/(i+2)-(1-b^{i+3})/(i+3)\) on the coefficient of \(X^i\). In particular \(D=a^2D_0\), with
\[
       20D_0=2a^2b+a^2-6ab^2-4ab-2a+4b^3+3b^2+2b+1 .
\]

When \(D\ne0\), solve for \(v\) and multiply the quartic by \(D\), giving a new polynomial \(L\) affine in \(u\). When \(D=0\) but \(U\ne0\), solve for \(u\) and multiply by \(U\), giving \(L\) affine in \(v\). In either case the remaining coefficient is \(\lambda\), and the six equations
\[
              \int_0^1 X^{i+1}(1-X) L(X)(X-a)(X-b)S(X)\,dX=0,
                            \quad 0\le i\le5
\]
are a real \(6\times3\) pencil \((M_0+\lambda M_1)\boldsymbol\sigma=0\) for the nonzero coefficient vector \(\boldsymbol\sigma\) of \(S\). The original \(6\times6\) matrix \([M_0\ M_1]\) annihilates \((\boldsymbol\sigma,\lambda\boldsymbol\sigma)\). Exactly as in the [lower-capacity quartic certificate](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-quartic/README.md), its determinant is zero and, for each of two selected five-row submatrices, the signed cofactor vector has the two length-three blocks proportional. In the rank-deficient case that vector is zero and the same three cross determinants vanish. The final field checks use the actual \(6\times3\) pencil minors, not just these necessary cofactor projections.

## 3. The zero right-coefficient branch

All polynomial projections in this section are exact over the rationals. If \(D=0\), then \(D_0=0\) because \(a\ne0\). If also \(U=0\), the scalar equation requires \(C=0\). The gcd of the \(b\)-resultants of \(D_0\) against \(U/a\) and \(C\) is \((a-1)^4\), impossible. The removed factor \(a\) is nonzero.

If \(D=0\) and \(U\ne0\), take the \(b\)-resultants of \(D_0\) against the pencil determinant and the six cofactor conditions. Their degrees are \(135\) and \(242,240,237,242,240,237\), respectively. Their common gcd has no irreducible factors other than \(a,a-1\), and the cubic \(12a^3+40a^2+100a-125\). In the exact cubic field (irreducibility is checked), the gcd of the projected conditions as polynomials in \(b\) is \(b-3a/5\). At \(b=3a/5\) the actual \(6\times3\) pencil maximal minors have gcd one in the free coefficient. This eliminates the zero-coefficient branch.

## 4. The generic branch

For \(D\ne0\), the attached calculation divides the exact lifted determinant only by \(a^{17}D_0^3\), and the cofactor conditions only by powers of \(a,D_0\). All these factors are nonzero. Their reduced bidegrees are \((20,21)\) and \((40,35)\). Two of the exact \(b\)-resultants of the reduced cofactor conditions against the determinant have degrees \(1298\) and \(1315\). Their gcd is the monic associate of
\[
        a^{40}(a-1)^{60}
             (4a^3-30a^2+60a-35)^8
             (4a^5+43a^4+124a^3-70a^2-1960a+1715)^4 .
\]
The finite-root implication of the resultant does not assume specialized leading coefficients are nonzero. Since \(a\ne0,1\), only the two displayed quotient fields need be checked.

In each field, every reduced cofactor condition and the reduced determinant have a demonstrated exact double root as polynomials in \(b\): the replay substitutes the root in the polynomial and its derivative. The common root is \(b=1\) over the cubic field, and over the quintic field the exhibited double root is the polynomial
\[
       b=\frac14+\frac5{16}a-\frac{53}{392}a^2-\frac{99}{3920}a^3-\frac1{980}a^4 .
\]
To prove no other \(b\) is possible, reduce the two irreducible fields at the checked prime \(10000000141\). Both monic defining polynomials remain irreducible. All coefficient denominators are units at this prime; the reduced determinant retains degree \(21\) in \(b\), with unit leading coefficient. Thus a monic common characteristic-zero factor is integral at the associated valuation: it divides a polynomial having integral coefficients and unit leading coefficient. Its reduction has unchanged degree and divides the reductions of all necessary conditions. The exact finite-field gcd is the square of the exhibited linear factor in each field. Together with the exact double-root substitution, this pins the complete characteristic-zero gcd in \(b\). The cubic value \(b=1\) is impossible, and at the exhibited quintic-field value the genuine maximal minors have gcd one in the free coefficient, computed over that number field without modular specialization.

The computation proves a physical endpoint restriction, not existence of either projected candidate or impossibility of the whole two-parameter quintic. The two high-degree projections can take several minutes. No end-to-end Lean or unconditional stage lower bound is asserted.
