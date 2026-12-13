# One fixed-field check of the older marker determinant

**Scope.** Only the fixed degree-thirteen shallow filled residue above \(47\) of the paid real regular zero-affine, no-old-marker chart, with the genuine \(\ell_+\) pole and the original donor units. This tests the single two-by-two necessary vanishing from the [exact old-marker proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-old-marker-compensation-determinant/README.md) and nothing else. A nonzero determinant would exclude that fixed support under these hypotheses, simultaneously for the two retained tenth residues. Zero or a failed guard gives no exclusion. No arithmetic outcome has been recorded and unrestricted real ERK12 stays **19–20**.

The driver reads and checks the canonical old coefficient prefix through \(\chi\) in the [pinned prior driver](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-true-tenth-selector/replay.py). It stops strictly before the old \(\ell_+\) inversion, whose denominator must vanish in the field of this leaf. It does not run the old tenth selector or reconstruct either actual tenth root, any tenth tap, or any later row. The previously paid donor units enter only through the [original sealed receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-filled-degree-thirteen-original-donor-only-selector/OBSERVED.txt). The fixed irreducible degree-thirteen field and reconstructed \(r\) are exactly those in that prefix. A nonzero value remains nonzero under every embedding into any extending residue field.

For an independent check of the coefficient reads, put \(S=2+\xi\pi\) and use \(T=X^2-SX+\pi\). The coefficient of \(X^j\) of the true comparison denominator \(C=S_0+X(2-X)Z_*\), in descending order, is
\[
 (C_3,C_2,C_1,C_0)=(1-\zeta,\;-e-1+2\zeta-\beta,\;j+e+2\beta,\;-j).
\]
Independently of monic division, \(X^2=SX-\pi\), \(X^3=(S^2-\pi)X-S\pi\) in the quotient. Thus the constant and linear coefficients of the two remainders must be
\[
 \begin{aligned}
  L_{0,1}&=(\xi\pi-\mu,\ 1+\mu\xi-\xi S),\\
  C_{0,1}^{\rm rem}&=(C_0-\pi C_2-S\pi C_3,\quad
              C_1+SC_2+(S^2-\pi)C_3).
 \end{aligned}
\]
The driver compares both formulas against independent monic divisions of the displayed original polynomials. It checks the named old midpoint and marker disjointness and the quotient norm units, including \(C\) and \(L\), without splitting \(T\). The determinant is the single product difference \(L_0 C_1^{\rm rem}-L_1 C_0^{\rm rem}\). No numerical scan, physical rank test, or new clock calculation is permitted.

Static parsing of the driver and its exact fenced source has been completed; execution has not. Use a single invocation capped at twelve seconds including termination grace:

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout --signal=TERM --kill-after=2s 10s python -B replay.py
