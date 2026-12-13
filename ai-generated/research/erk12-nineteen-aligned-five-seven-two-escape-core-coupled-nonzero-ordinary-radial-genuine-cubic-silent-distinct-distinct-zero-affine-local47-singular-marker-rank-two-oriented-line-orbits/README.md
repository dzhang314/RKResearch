# Ten fixed Frobenius-orbit tests for singular nonzero rank two

**Proposition.** In the shared paid real regular width-nineteen zero-affine \(F\) chart at \(47\), take a nonzero canonical residue matrix of rank two with singular off-filled primitive marker. Each necessary original orientation assigns one of twenty distinct fixed **geometric** lines in the quintic quotient. Simultaneous Frobenius gives ten ordered representatives. Their input coefficients are constant linear combinations of the earlier monic rank-one read arrays; no new canonical \(F/M\) construction is needed to test a chosen representative. None of the new tests is executed here, and no new rank-two exclusion or unrestricted ERK12 improvement is claimed (**19–20**).

## 1. Simplify the original divided reverse line

By the [paid fixed-line theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-nonzero-rank-fixed-lines/README.md), the nonzero singular rank-two support is a pair of distinct fixed roots \(\alpha,\beta\) of \(\bar D=D_5/132\bmod47\), with an original orientation: \(\alpha\) is the forward residue of the actual \(15/16\) match, \(\beta\) the other new double. Thus the **reflected** residues are \(\rho=1-\alpha,\ y=1-\beta\). Put \(g=\bar D/[(Z-\alpha)(Z-\beta)]\). All four constants \(\rho,y,g(\alpha),g(\beta)\) are nonzero. The cited proof uses the original [cleared physical reverse equation](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-literal-thirteenth-reverse/README.md#3-orient-the-two-new-doubles-in-the-zero-affine-branch) and the paid divided marker evaluations to obtain the line
\[
  \Gamma E_\alpha+\Lambda E_\beta,\quad
  \Gamma=g(\alpha)y^3(6y^2-15\rho y+10\rho^2),\quad
  \Lambda=\rho^5 g(\beta),\quad
  E_\omega=\frac{\bar D/(Z-\omega)}{\bar D'(\omega)}.
\]
No reduced ordinary or old tableau denominator may be replaced by a unit here.

Set \(\ell_\omega=\bar D/(Z-\omega)\). Since \(\bar D'(\alpha)=(\alpha-\beta)g(\alpha)\) and \(\bar D'(\beta)=(\beta-\alpha)g(\beta)\), the same line is represented by the much smaller polynomial
\[
                L_{\alpha\beta}=w(s)\ell_\alpha-\ell_\beta,
           \qquad s=y/\rho,\qquad w(s)=s^3(6s^2-15s+10).
\]
The removed scalar is \(\rho^5/(\alpha-\beta)\), a unit. This is the ratio \(y/\rho\) in the original cleared law, **not** the reciprocal \(J\)-ratio. It is valid even when \(B_4(L_{\alpha\beta})=0\); no division by \(B_4\) or by a pivot is used anywhere in the line equations.

In fact \(w(s)\ne0\) for all these ordered pairs. The only possible unit roots of \(w\) at \(47\) are \(31,42\). The fixed marker set is \(1/2\), \(-4\pm\theta/4\), \(5\pm\theta/4\) with \(\theta^2=41\), and reflection preserves it. Multiplication by the rational scalars \(31\) or \(42\) cannot carry the unique rational midpoint to a different marker, and cannot carry a nonrational marker to any marker because its \(\theta\)-coefficient would not be \(\pm1/4\). Thus both supported slots are nonzero for every formal line. For a fixed unordered support, the opposite line is \(w(1/s)\ell_\beta-\ell_\alpha\). Were they proportional, independence of the two single-slot polynomials would give \(w(s)w(1/s)=1\), contradicted by \(60(s-1)^4/s^2\ne0\) for the difference from 1. Distinct supports cannot give proportional lines. These are twenty formal candidates, not actual tableau solutions.

## 2. Exact orbit grouping and the existing small-scale tests

Write \(m=1/2\), \(a,a'\) for the two roots of \(Z^2+8Z+34\), and \(b,b'\) for the two roots of \(Z^2-10Z+43\). Frobenius fixes \(m\), swaps \(a,a'\) and swaps \(b,b'\). It acts simultaneously on the pair, the line coefficients and the two actual coordinate residues. It fixes no ordered pair of distinct roots. One representative per orbit is:
\[
\begin{array}{c|l}
\text{unordered support types}&\text{ordered representatives}\\\hline
m\text{ with either quadratic}&(m,a),(a,m),(m,b),(b,m)\\
\text{within one quadratic}&(a,a'),(b,b')\\
\text{across the two quadratics}&(a,b),(a,b'),(b,a),(b',a)
\end{array}
\]
There are six unordered support orbits. The intra-quadratic pair is conjugate to its own reverse; the other support orbits generally have two distinct ordered directions. No reflection of the actual \(t,r\) chart or interchange of the physical match is assumed. In particular it would be unsound to combine two orientations just because \(C\) is the same. The canonical coordinate field of an actual rank-two singular line has even degree by the fixed-line theorem, but no parity filter on its scale alone is used.

For any of the ten representatives, the three necessary \((11,2)\) equations \({\cal E}_i\) are linear in the five reads. Hence they are \(w(s){\cal E}_i(\ell_\alpha)-{\cal E}_i(\ell_\beta)\), reusing the same archived triples and individual marker read vectors. This supplies the same degree-\(\le44\) projection and exact [geometric scale envelope / same-pair zero-matrix subtraction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts/README.md) as the rank-one computation, including after base change to \(K=\mathbb F_{47^2}\). The read vectors of \(\ell_\alpha,\ell_\beta\) are just abstract basis vectors; this calculation does not assert that either is an actual rank-one point. A single representative can be tested with the [existing fixed-field pipeline](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector/README.md) before considering others. There is no need for a broader determinant/fibre scan.

## 3. Direct check of the chosen intra-plus line

Take \(\alpha=a,\ \beta=-8-a\), where \(a^2=-8a-34\). Then \(\rho=1-a,\ y=9+a\), \(\rho y=43\) and \(y^2=10a\). Thus \(s=y/\rho=21a\), and \(s^2=20s-1\). Successive reductions give
\[
    s^3=23s+27,\quad s^4=17s+24,\quad s^5=35s+30,
    \qquad w(s)=43+44s=43+31a .
\]
For clarity the read calculation is in the **same canonical original** five coordinates:
\[
\begin{array}{c|c|c|c}
 &\ell_a&\ell_{-8-a}&(43+31a)\ell_a-\ell_{-8-a}\\ \hline
 A&2a+13&-2a-3&42a+5\\
 B_1&a+10&2-a&12a+32\\
 B_2&13a+11&-13a-93&39a+24\\
 B_3&a+21&13-a&24a+24\\
 B_4&1&1&31a+42
\end{array}
\]
All operations are in \(\mathbb F_{47}[a]/(a^2+8a+34)\); the chosen orientation is checked directly against the original forward ratio. Its opposite ordered pair is its Frobenius image and does not need a second run. This computation cannot be interpreted as a proof for either cross-quadratic or midpoint-support pair.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
