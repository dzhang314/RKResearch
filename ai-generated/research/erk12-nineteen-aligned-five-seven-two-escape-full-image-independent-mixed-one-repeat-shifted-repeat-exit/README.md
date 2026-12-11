# The last mixed one-repeat rank-four placement is impossible

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with nonuniform square and nonzero numerical \(Bv\)-pool at \(L=10\). Exactly one genuine first-seven inlet is repeated. The [rank-three](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-one-repeat-rank-three-complete-exit/README.md) and [repeated-end extremal](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-one-repeat-rank-four-repeated-extremal-exit/README.md) exclusions leave rank four with the repeated middle pair shifted and the fresh pair extremal. This packet closes that last placement. All mixed one-repeat configurations through \(L=10\) are now excluded; the mixed both-fresh \(L=10,11\) charts remain separate. The unrestricted real ERK12 interval stays **19–20**. Exact written proof and arithmetic replay, not native Lean.

## 1. Actual middle clocks and three small scalar constructions

Orient with the **repeated** inlet first. Its true grade-four seed is
\[
 f(X)=X(X-t)(X-2t)(X-tz)
\]
with \(t\ne0\) and normalized repeat \(z\notin\{0,1,2\}\). It is a compensated scalar-only column, so its middle reads are exactly \(f(c_i)\). Its opposite genuine fresh seed is \(g(X)=(1-X)^2(1-X-2u)^2\), with opposite half scale \(u\ne0\). The actual middle clocks have form \((c_1,\lambda,\lambda,\mu,\mu)\). Rank four makes \(a_{21}\ne0\), and the exact commutator on \(f\) at site 2, where its twice-advanced term is zero, forces \(f(c_1)=0\) since \(c_1\ne\lambda\). All five permitted double labels are used by the three early completed pairs and two middle pairs. No middle site can therefore repeat an earlier nondirty clock. The three nonzero roots \(t,2t,tz\) of \(f\) are those earlier clocks, so \(c_1=0\). Also \(\lambda,\mu\) are distinct from each other and from 0.

Let \(J\) be integration from zero in this orientation. Since the square of the strict middle matrix uses only its first three source columns, the actual compensated input \(f\), zero at 1 and with input clocks \(\lambda\) at 2 and 3, satisfies \(A_M^2(C_M-\lambda I)f=0\). Its paid pairing with \(g\), at total grade eleven, gives
\[
 N=\int_0^1 g J^2[(X-\lambda)f]=0 .
\]
Here and below a matrix acts on the original middle representative, and scalar pairings are its paid model. The actual prefix and suffix zeros remove all outside-middle contributions. Neither coefficient of the affine polynomial \(N\) is assumed nonzero.

Next, choose a nonzero genuine reflected grade-five model supported on the shifted repeated pair at positions 2 and 3, possible by dimension \(4+2>5\). Its coefficient row after \(B_J\) pairing is \(\eta\). Support on one clock makes the exact paired recurrence from the repeated-end proof valid for this shifted pair as well, with clock \(\lambda\) and true repeat row \(\ell_f\):
\[
 (j+1)\eta_j=\lambda j\eta_{j-1}+\gamma\ell_{f,j}\quad(2\le j\le5),\qquad
 \eta Q_\lambda=\gamma\ell_{f,1}.
\]
The original grade-five input \((C_M-\lambda I)f\) vanishes at both the first singleton and the second position, so its strict advance vanishes on both supported positions 2 and 3. Thus \(\eta((X-\lambda)f)=0\). The first-column recurrence and this last equality are two homogeneous linear equations in \(\eta_1,\gamma\) after solving the displayed recurrence. These parameters are not both zero, so the resulting primitive determinant \(M(t,z,\lambda)\) vanishes. This is only the two-row minor: we do not transfer the inapplicable third hull row from the extremal repeated pair.

Finally the original grade-five input \(h=(C_M-\lambda I)f\) is supported on positions 4 and 5, since \(f(c_1)=0\) and the other repeated middle pair is at \(\lambda\). It is nonzero there because \(\lambda\ne\mu\) and \(f(\mu)\ne0\). In the reflected orientation it is therefore an actual opposite model supported on the first pair of the fresh inlet. Its known row after \(B_J\) pairing has entries
\[
 \zeta_j=\frac1{j+1}\int_0^1 (X-\lambda) f(X)(1-X)^{j+1}\,dX,\qquad 1\le j\le5.
\]
The exponent \(j+1\) is the actual integration of the \(j\)-th anchored forward monomial in the fresh orientation. The replay also checks this against the exact factorial entries of \(B_J\).

The same clock-supported recurrence now applies to this known row in fresh coordinates, where the first pair clock is \(\nu=1-\mu\). The last four entries of the genuine fresh row are \(j(2u)^{j-1}\), independent of its derivative parameter. Consequently
\[
 (j+1)\zeta_j=\nu j\zeta_{j-1}+\beta j(2u)^{j-1},\qquad 2\le j\le5
\]
for some \(\beta\). All four \(3\times3\) row minors of these equations vanish. We use them with no division by any \(\zeta_j\) or any eliminated variable. After removing the exact earned powers of \(u\) the primitive polynomials \(P_i(t,z,u,\lambda)\) have degree quadruples \((6,2,2,2),(6,2,3,2),(6,2,3,2),(6,2,2,2)\). No derivative parameter or second pair clock remains in these gates.

## 2. Exact projection and unit leaders for both half scales

The genuine repeated marker equation is
\[
 R_f(t,z)=\frac{16D_5(tz)-z^3(3z^2-15z+20)D_5(2t)}{z-2}=0 .
\]
Form the five primitive \(\lambda\)-resultants of \(N\) with \(M\) and each \(P_i\). Then take their \(z\)-resultants with \(R_f\), obtaining integer polynomials \(W_0,\ldots,W_4\) in \(t,u\) of exact bidegrees
\[
 (90,32),(56,24),(56,28),(56,28),(56,24).
\]
Each vanishes at the actual half scales, including lost leading coefficients at a specialized point.

The characteristic-zero \(t\)-projection \(\operatorname{Res}_u(W_1,W_4)\) has degree at most \(2688\) by the Sylvester row counts. The \(u\)-projection \(\operatorname{Res}_t(W_0,W_1)\) similarly has degree at most \(3952\). Both caps are attained modulo 12289, with all formal input degrees preserved. These are thus the exact characteristic-zero degrees and both leaders are units at this prime. Every possible actual \(t,u\) is algebraic and integral at a place above 12289.

For clarity, the replay computes the finite-field resultants by exact interpolation at all powers of a verified root of unity of sufficiently large order. It checks the output degree cap and **every** interpolation value. At a point where one input loses degree, the formal specialized resultant is the usual resultant times the appropriate power of the other input's leading coefficient, with the orientation sign when the first input loses degree. This follows from the product formula with the nondegenerate input's roots. If both lose degree, their homogenizations have a common root at infinity and the formal resultant is zero. Thus no fiber-degree loss is hidden in interpolation, and there are more samples than the proved degree cap. These residue operations are exact; no intensity of general modular root search is assumed to imply a characteristic-zero result.

## 3. Complete projective residue census

At the same prime the common necessary \(t\)-gcd of the tested pairwise \(u\)-resultants of \(W_0,\ldots,W_4\) has degree 224, with exactly four distinct irreducible factors of degrees \(6,9,20,21\), each to the fourth power. This is solely a residue restriction, not a claimed characteristic-zero factorization. For each of these \(t\) orbits, intersect all five original bivariate equations in finite \(u\). Then test all projective \(z\) against \(R_f\) and the five original \(\lambda\)-projections, and all projective \(\lambda\) against \(N,M,P_i\). At infinity the evaluation is of the coefficient at each polynomial's formal highest degree in the relevant variable. Finite roots are obtained by the exact gcd. Every irreducible factor, multiplicity, necessary finite-field embedding and conjugacy orbit is checked; a positive-dimensional affine fiber would cause failure rather than be discarded.

Here \(z\) is algebraic by \(R_f\), which has constant coefficient 8 in \(z\). A possible nonintegral algebraic \(z\) would have a projective residue at infinity, included in the test. At each \(t,u,z\) residue surviving to the \(\lambda\) test, at least one of the original \(\lambda\) equations is a nonzero polynomial in the residue field. In particular at least one of those original equations, homogenized with respect to \(z\) if necessary, is nonzero over the actual field. Thus any actual \(\lambda\) is algebraic and has a projective reduction at a further place. No integrality assumption on either \(z\) or \(\lambda\) is needed.

The exact orbit counts in \(t,u,z,\lambda\) are \(4,4,4,0\), with no infinite \(z\) or \(\lambda\) survivor. This leaves no lift of the original necessary equations, excluding the last placement. The conclusion is a scoped chart exclusion, not a global stage bound.

## Replay

The replay constructs all original equations from actual scalar models and recurrence coefficients, verifies the formal degree caps and unit leaders, checks every finite-field interpolation value, and exhausts the residue fibers. Requires Python and python-flint. Measured cold exact replay: 2.495 s, exit zero.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
