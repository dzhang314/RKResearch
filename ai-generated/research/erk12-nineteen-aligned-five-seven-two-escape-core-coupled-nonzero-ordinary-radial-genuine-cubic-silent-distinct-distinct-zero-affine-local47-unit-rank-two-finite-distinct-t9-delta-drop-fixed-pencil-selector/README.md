# Fixed T=9 Delta-drop recovery at both exact residue roots

**Scope.** Test only the remaining \(T=9\) support in the already checked degree-1642 block, on the shared paid real regular width-nineteen zero-affine finite-distinct unit-marker rank-two \(47\)-chart with \(B_4\ne0\) and residue \(\Delta=0\). This selector tests precisely the actual two finite \(r\) candidates, rather than presuming that a projective/leading degeneracy in the prior necessary projection is a physical root. No original \(F,M\) computation, alternate scale, or unrestricted stage-count improvement (**19–20**).

## 1. True finite pivot roots and old-pair nonoverlap

The [fixed large-block receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector/receipt.txt) has only the necessary scale \(T=9\) after its tested guards. Direct evaluation of the pinned common normalized \(\Delta\) gives
\[
             \Delta(9,r)=43+35r+41r^2=41(r-3)(r-42),
\]
with nonzero full leader and simple roots. Thus the only two possible finite residue \(r\)'s, in every extension, are \(3,42\). The old [physical \((9,23)\) theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nine-twenty-three-physical-disc/README.md) tests only \((9,23)\) and its own original old-row pivots; it is not a same-scale exclusion. Here the exact rank-zero witness polynomial from the authenticated TRI(1642,1) block gives \(r_{\rm old}=23\), and \(\Delta(9,23)=24\ne0\). The independently recorded \(\Delta=0\) canonical rank-zero support factors have no \(T=9\) root. Neither of these old authorizations supplies a needed nonzero tenth, eleventh, or other old-model denominator at \(r=3,42\).

## 2. Original low and high reads, with any paid nonzero pivot

From the [full polynomial multiply-backs](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt) and [compensated line theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-delta-drop-hasse-compensated-plane/README.md), recheck
\[
  \Delta W_{ij}=U_iV_j-U_jV_i,\qquad
  U_i m_j-U_j m_i=W_{ij}B_4
\]
with the literal signs. The scalar identities are rechecked in the full short polynomial arrays, before fixing \(T=9\). At each actual pair use the three high identities \(b U_i+V_i=0\). If a chosen high pivot would vanish, the test simply selects an actual nonzero \(U_i\) among the three; there is no default division by \(U_0\) or \(U_2\). The code keeps an unexpected all-zero \(U,V\) condition OPEN rather than constructing a pencil there. If \(U=0,V\ne0\) or the three high equations disagree, it is a true inconsistency for \(B_4\ne0\). Otherwise the normalized reads satisfy
\[
   B_4=1,\quad B_3=b=-V_i/U_i,\quad
   m_j=(U_j/U_i)\lambda+W_{ij}/U_i,\qquad \lambda=m_i .
\]
All three antisymmetric low equations are checked on the resulting affine line. No zero common residue factor is used as an inverse.

Here \(\lambda\) really lies in \(\mathbb F_{47}\), even if the actual tableau's residue field is larger. The [canonical read formula](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-primitive-inverse-plane/README.md#1-exact-common-plane-before-reducing-any-real-tableau) identifies \(m_i\) and \(B_4\) as entries of the **same** primitive common canonical polynomial matrix in \((T,r)\); if a different projective multiplier representative is used, its common nonzero scalar cancels in their ratio. The original entries evaluated at either rational pair give ground-field values. Hence \(\lambda=m_i^{\rm can}/B_4^{\rm can}\) is in the ground field because the actual denominator is nonzero. This is not reasoning merely from rationality of \(T,r\) for unrelated physical parameters.

## 3. One shared finite inverse kernel, no artificial root at infinity

The program authenticates the [verified q0 inverse-pencil implementation](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-drop-hasse-pencil-selector/replay.py) and uses **only its inverse-arithmetic function body**, fenced by exact source strings (not its coefficient/scale/fibre setup). The sole added algebra operation is to intersect the actual common squarefree inverse-cubic factor with \(\lambda^{47}-\lambda\) after the ground-field argument above. The adapter labels results and does not change reconstructed coefficients. This uses the genuine two finite inverse cubics rather than any padded resultant, so a projection root at \(\lambda=\infty\) is never accepted as a line. If the genuine cubics both vanish identically the outcome stays OPEN. As in the q0 pilot, any nonempty finite support still needs the original \(\alpha\)-guard, full inverse constant check, reflected nonzero/distinct guards and genuine oriented reverse law; any unexpected simultaneous zero orientation condition stays OPEN. An empty outcome at both exact roots covers only this \(T=9\) pivot-drop remainder in the selected block.

## Held replay

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 8s python3 replay.py /path/to/ai-generated/research

Python 3.10+ stdlib only; five seconds wall, four seconds CPU, 128 MiB address space, 16 KiB output and 256 KiB authenticated input bytes. One fixed scale, two actual root pairs, no original-model computation and no scan. No worker execution; static source checks only.
