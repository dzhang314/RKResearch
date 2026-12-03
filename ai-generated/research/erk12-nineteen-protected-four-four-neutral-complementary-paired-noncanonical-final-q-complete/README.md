# On the noncanonical paired chart, honest q must precede the final two positive scores

**Theorem (original physical score order).** Suppose a real width-19 strictly explicit ordinary order-twelve tableau satisfies the [protected neutral complementary genuinely nonliteral paired four/four hypotheses](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-nonliteral/README.md). Both positive \(Q\)-clocks carry their early raw pairs at 4/5 and 6/7; the four distinct values on the later \(Q\)-fibre contain **no** canonical \(w=P(q)\) peer. Then the honest score at \(q\) cannot be the last or penultimate positive interior score. Since the earlier honest \(Q\)-score is the first of five, honest \(q\) must be the second or third. There is **no stationarity, slope, or exterior-placement assumption** in this conclusion.

Here is the enumeration needed for this conclusion, separated from the new calculation.

* The [stationary final-\(Q\) result](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-stationary-final-q/README.md) excludes \(hA=0\) in either proposed final-pair order.
* In the nonstationary case the [exterior-17 exclusion](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-seventeen-final-q/README.md) rules out a raw following the penultimate score: at most one such raw could occur, the \(q\)-raw cannot do so, and the exterior at 17 is also excluded. Thus 17 and 18 are \(H,D\) in some order, where \(H\) is honest \(q\) and \(D\) is a \(P\)-score.
* Write \(I\) for the exterior raw, \(R\) for the late \(q\)-raw, and \(C_1<C_2\) for the other \(P\)-scores. Physical 16 must be \(I,R\), or \(C_2\), since \(a\) is the first honest score, \(R>a\), and the final pair is already occupied. The first two placements are separately excluded by the [exterior-16](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-sixteen-final-q/README.md) and [late-\(q\)-raw-16](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-q-raw-sixteen-final-q/README.md) proofs.
* For \(C_2=16\), the [earlier-exterior exclusion](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-earlier-exterior/README.md) gives \(a=12\). The [one-raw-later obstruction](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later/README.md) then gives \(\tau\ne1/2\) and excludes all orders in which \(C_1\) precedes at least one late raw. The remaining original tail is 13–15 equal to \(I,R,C_1\) or \(R,I,C_1\). We now rule out **both** orders.

## 1. Project the original affine consistency conditions onto the slope

Use exactly the original two parameters \(U,\tau\) and the seven affine equations from [§§1 and 3 of the one-raw-later proof](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later/README.md#3-seven-necessary-affine-equations-in-three-actual-taps), now in the two remaining orders. These equations were derived before assuming an order within stages 13–15; only the three strictly chronological taps and hence their coefficients change. In brief, rows 0 and 1 are the grade-six-selector advances at \(C_1,C_2\); row 2 is the grade-seven advance at \(C_2\) calibrated at \(a,C_1\), using the *actual* \(C_1\)-advance. Rows 3 and 4 require the original normalized \(r_2\)-readings at \(C_1,C_2\) to fit the quadratic determined by the exterior, final \(P\)-score and decoded \(q\)-pair. Rows 5 and 6 require the \(r_3,kA\) readings to fit cubics. Four-row determinants of the three coefficients and constant column must vanish, without an assumption that the coefficient matrix has rank three. Write a string such as 0234 for this determinant on the indicated rows.

As before use \(s_j=1-c_j,\ u=s_{C_1},v=s_{C_2},d=s_D,t=s_H=s_R,\ z=s_I\), and \(S,L\) for 17,18 with clocks \(y,x\). In terms of the first-score taps \(K_i\),
\[
 H_1(U)=-\frac{U(t-v)+K_D(d-v)}{K_{C_1}(u-v)},\qquad
 H_2(U)=-\frac{U(t-u)+K_D(d-u)}{K_{C_2}(v-u)}.
\tag{1}
\]
Both must be nonzero. Also
\[
 r=h_{C_2}/h_D,\qquad z=(rv-H_2d)/(r-H_2),\qquad
 h_{C_2}=-\beta_{C_2}v^2 A_v/G_v,
\tag{2}
\]
where
\[
 A_v=(1-2\tau)v+3\tau y,\quad
 G_v=[1-2\tau+2\tau(\tau+1)y/x]v-\tau y(2\tau-1).
\]
Every denominator is physically guarded as in the earlier proof. Thus after clearing the denominators in a necessary minor we may remove factors of those guarded polynomials. This is done in the characteristic-zero Lobatto field, not by interpolation or a finite-field root search.

For each case form two Sylvester determinants in **\(U\)** on pairs of these cleared minors, leaving univariate polynomials in **\(\tau\)**:

| penultimate score | stages 13–15 | first pair | second pair |
|---|---|---|---|
| \(H\) | \(I,R,C_1\) | 0234, 0345 | 1234, 0123 |
| \(D\) | \(I,R,C_1\) | 0234, 0345 | 0345, 0123 |
| \(H\) | \(R,I,C_1\) | 0126, 0346 | 0123, 0126 |
| \(D\) | \(R,I,C_1\) | 0134, 0126 | 0123, 0126 |

Both projected polynomials must vanish at the actual slope. Dividing out the original univariate guards still leaves a possible common **quadratic** factor. Unlike the physical guards, it cannot be discarded without investigating its roots.

## 2. Locate the exceptional quadratic, then check it without assuming it away

The zero of \(H_1\) is the fixed, forbidden loading
\[
                    U_*=-K_D(d-v)/(t-v).
\tag{3}
\]
If one sets \(U=U_*\) formally, the extra coincidence \(z=u\) in (2) would require \(r(v-u)=H_2(U_*)(d-u)\). The numerator of this last equation, a polynomial in \(\tau\), is the exceptional factor. More explicitly, putting \(\chi=1+2\tau(y-x)/x\) and \(\varepsilon=\chi\) if \(D=S\), 1 otherwise, take the monic normalization of
\[
 B(\tau)=\beta_{C_2}v^2(v-u)A_v\varepsilon
       -\beta_D d^2 H_2(U_*)(d-u)G_v .
\tag{4}
\]
This origin explains the factor, but it does **not** imply an actual tableau with \(B(\tau)=0\) has the forbidden \(U_*\). That is why the second step is needed.

First divide each of the two actual projected polynomials by its maximal power of \(B\), using exact polynomial division over the characteristic-zero field. After the original univariate guards have also been removed, the two quotients are nonzero and coprime. The program verifies this by a specialization of the algebraic coefficients preserving both degrees and giving a unit gcd. Consequently any original solution must satisfy \(B(\tau)=0\).

Next work in the quotient by \(B(\tau)\), which need not be irreducible. Reduce each of the original selected bivariate minors modulo \(B\), and remove powers of \(U-U_*\) **there** by division with checked zero remainder in that quotient. This removal is justified at any original tableau by \(H_1(U)\ne0\), not by any claim about the slope. If an original tableau existed, all these remaining polynomials in \(U\) would have a common root. Form all their pairwise \(U\)-resultants. Their simultaneous vanishing is impossible at a root of \(B\): the replay verifies that the gcd of \(B\) with this family of resultants is one after a good specialization preserving the degree of \(B\) and the \(U\)-degrees of the individual inputs.

For precision about the latter certificate, lift the reduced coefficients in the quotient by the monic \(B\) using their degree-less-than-two representatives. The fixed-size Sylvester determinants of those lifts specialize to the indicated finite polynomials. If they all vanished at a characteristic-zero root of \(B\), their images would generate a proper ideal in the finite algebra \(K[\tau]/B\). In the two-dimensional monomial basis the matrix with columns the reduced resultants and their \(\tau\)-multiples has full rank at the good place (equivalently, the modular gcd with \(B\) is 1), so it already has full rank before reduction. Thus no such root exists. This proof does not reduce the unknown \(U\), slope, or tableau entries modulo a prime.

**Replay.** The public sibling proof supplies the original affine equations and fixed-field arithmetic. The four signed row-order combinations are run for each of the 15 Galois orientation representatives (all 120 fixed-clock assignments). Each row prints the two remaining projected degrees, the multiplicities of \(B\) removed, and the multiplicities of \(U-U_*\) removed from the nonzero quotient minors, followed by the good specializations \((w,p)\).

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED_SIBLING.sha256
    set -o pipefail
    python -B both_raws.py | diff -u both_raws.expected.txt -

Python 3 with python-flint 0.9.0; the symbolic run can take several minutes. This completes a score-order restriction on the stated original chart only. Honest \(q\) in an earlier position and unrelated width-19 charts are not excluded by this result.
