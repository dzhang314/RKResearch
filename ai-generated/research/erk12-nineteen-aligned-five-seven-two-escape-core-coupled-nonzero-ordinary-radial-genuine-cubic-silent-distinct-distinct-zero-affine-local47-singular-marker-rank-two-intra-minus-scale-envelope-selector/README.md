# Held singular rank-two intra-minus ordered representative

**Held source, no execution.** Test only the oriented pair consisting of the two roots of \(Z^2-10Z+43\) in the [fixed-line theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-two-oriented-line-orbits/README.md). Its other orientation is the Frobenius conjugate; no other ordered representative is enabled. This reuses the [pinned geometric selector](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector/README.md) and alters just its fixed line and labels, not its exact scale or same-pair calculation. No new rank-two exclusion or unrestricted ERK12 change (**19–20**) is claimed.

## Exact selected read vector

Let the existing field generator \(a\) solve \(a^2+8a+34=0\), and choose the two **minus** markers \(\alpha=1-a\), \(\beta=9+a=10-\alpha\). Thus the reflected clocks are \(\rho=1-\alpha=a\), \(y=1-\beta=-8-a\). The direct symbolic check, written first in the natural \(\alpha\) coordinate, is
\[
\begin{gathered}
       \rho y=34,\qquad y^2=38-8\alpha,\qquad
       s=y/\rho=y^2/34=26-3\alpha,\qquad s^2=22s-1, \\
       s^3=13s+25,\quad s^4=29s+34,\quad s^5=14s+18,\qquad
       w=s^3(6s^2-15s+10)=36+14s=24+5\alpha.
\end{gathered}
\]
The selector checks these field values from the original forward ratio, and checks the cleared reverse line evaluation on both actual fixed support slots. Using the two true monic quotients \(\ell_\alpha,\ell_\beta\) gives
\[
\begin{array}{c|c|c|c}
 &\ell_\alpha&\ell_\beta&(24+5\alpha)\ell_\alpha-\ell_\beta\\ \hline
 A&30\alpha+26&44-30\alpha&30\alpha+5\\
 B_1&30\alpha+12&30-30\alpha&7\alpha+12\\
 B_2&31\alpha+2&30-31\alpha&32\alpha+27\\
 B_3&\alpha+21&31-\alpha&39\alpha+23\\
 B_4&1&1&5\alpha+23
\end{array}
\]
where \(\alpha^2=10\alpha-43\). All five entries are verified in the inherited \(a\)-basis, with no inversion of \(B_4\), no use of the reciprocal \(C_2\)-polynomial, and no truncation of a leading slot. This uses the same \(K\) and orientation-independent source as the intra-plus calculation, but switches both physical forward marker residues.

## Limits

The wrapper contains a single enumerated representative record in the fixed splitting field; CLI input does not choose a marker, orientation, or prime. It verifies the two parent sources and replaces just the original line construction and assertion. Future representatives would require separately audited pinned data; none is tried here. The remainder is the original degree-\(\le44\) necessary projection, exact allowed scale intersection over \(K\) including any linear split factors, and subtraction of truly matching rank-zero \((T,r)\) fibres. Any vertical or surviving support stays OPEN and excludes nothing outside its reported verified scope.

The inherited lifetime-safe finalization, 20-second internal cap, hard outer 25 seconds, 1 GiB, 64 KiB file and managed 32 KiB stdout are unchanged. No canonical coefficient reconstruction or computation on another representative is allowed by this source.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout --signal=TERM --kill-after=1s 25s python -B replay.py
