# Fixed T=5 Delta-drop: genuine high rows and rational reverse ratio

**Scope.** Retain the shared paid regular real width-nineteen zero-affine finite-distinct unit-marker rank-two chart at \(47\) with \(B_4\ne0\). This held selector tests only the separate \(\Delta=0\) part at \(T=5\). It keeps both possible actual \(r\)-residues and does not import a same-scale exclusion or the previous \(\Delta\)-unit inverse test. It reads only canonical triples and admitted scale evidence, never \(F,M\). Unrestricted real ERK12 stays **19–20**.

The [verified nonvertical site receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-five-scale-exact-vertical-selector/receipt.txt) makes \(T=5\) a fixed admitted scale. At this scale the true primitive pivot is
\[
             \Delta(5,r)=29+14r+4r^2=4(r-1)(r-19)
\]
by direct evaluation of the three common-normalized canonical coefficients. Both roots are simple, so even over residue extensions the only possibilities are \(r=1,19\). The three original line identities \(m_i\Delta=B_3U_i+B_4V_i\) hold without pivot inversion. With the given \(B_4\ne0\) they give \(bU_i+V_i=0\) at each actual pair, \(b=B_3/B_4\). The first \(U_0\) is a unit at both coordinates; each has the same forced \(b=7\), and all three high reads are checked. This does not claim the underlying rank at these two coordinates is zero.

By the [previously proved unique orientation](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-polynomial-inverse-projection/README.md#1-exact-residue-ingress-and-orientation-in-the-coordinate-field), the actual reflected clocks belong to the canonical residue coordinate field \(\mathbb F_{47}(T,r)\). Indeed the canonical nonzero-rank-two kernel fixes the monic double quotient over that field; a nonsplit quadratic would swap its two roots by Frobenius, requiring both reverse orientations, impossible for nonzero distinct reflections with unit marker. At \(T=5,\ r=1,19\) this field is exactly \(\mathbb F_{47}\), irrespective of the coefficient field of the actual tableau. Thus the exact ratio of the reflected clocks is in \(\mathbb F_{47}\). The later \(s^{47}-s\) gcd is not a scan over guessed rational clocks or a field-parity heuristic.

## Fixed ratio equation with all pointwise guards

Use \(s=y/\rho\), \(W(s)=6s^5-15s^4+10s^3\), and \(B(s)=(W-1)/(s-1)=(s-1)^2(6s^2+3s+1)\). The original polynomial line gives
\[
       b=22-\rho+\rho/B(s),\qquad
       \rho=\frac{d B(s)}{1-B(s)},\qquad d=b-22=-15 .
\]
The earlier formula holds before any scale test. Here \(d\ne0\), \(\rho\ne0\), \(B(s)\ne0\); thus \(B(s)=1\) is indeed impossible on this case, and \(1-B(s)\) is a paid unit for the ratio substitution. Also \(s\ne0,1\) and \(W(s)\ne0\) since the two marker values of \(D\) are units.

Write \(A=1-B,\ L=dB,\ C_i(s)=(s^i-W)/(s-1)\), each an exact polynomial, and use the actual reverse law to get the necessary numerator
\[
    \Phi_d(s)=\sum_{i=0}^{5}D_i C_i(s)L(s)^i A(s)^{5-i}=0 .
\]
Its degree is at most 24. It has an exact factor \(B\), since \(C_0=-B\) and all other terms contain \(L\). It also has exact lowest order three at \(s=0\). There \(B=1+s+O(s^2)\), \(A=-s+O(s^2)\), and \(L=d+O(s)\). In increasing \(i\), the first five terms have orders at least \(5,5,5,5,4\), using \(C_1=A\), \(W=10s^3+O(s^4)\); the \(i=5\) term has leading \(10d^5s^3\) because \(D_5=1\) and \(C_5=10s^3+O(s^4)\). The coefficient \(10d^5\) is a unit. Consequently \(\Phi_d/(B s^3)\) is a nonzero polynomial of degree at most 17, with the indicated nonzero constant read. This argument works with any \(d\ne0\) but the selector uses only the fixed \(d=-15\).

Compute the exact gcd of this polynomial with \(s^{47}-s\) by modular powering. That gcd is squarefree and has precisely all **geometric rational residue** roots of the cleared comparison. Its guard divisors are removed at equal ratio values only. Besides \(s,s-1,B,A,W\), they are the exact cleared marker values
\[
       G_1=A^5D(L/A),\qquad G_2=A^5D(sL/A).
\]
Removing a root of \(G_i\) is safe because \(A\) is already nonzero on the chart. If any ratio remains, it is only a necessary clock pair at these coordinates; the selector leaves it OPEN without substituting a residue for an actual tableau or importing \(F,M\). If none remains, both pivot-drop pairs are genuinely impossible under the named clock and chart guards.

## Held replay

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 8s python3 replay.py /path/to/ai-generated/research

One Python 3.10+ stdlib call, 5 seconds wall, 4 seconds CPU, 128 MiB address-space cap, 16 KiB file output and 256 KiB authenticated reads. It uses exactly two predetermined simple \(r\) roots, one shared ratio polynomial and exact gcds; no residue coordinate scan, no full model reconstruction, and no output is prespecified. This source is held and unrun.
