# Fixed degree-1642 TRI quotient: necessary Delta-drop scale support only

**Scope.** Test one authenticated degree-1642 scale block of the shared paid regular real width-nineteen zero-affine finite-distinct unit-marker rank-two \(47\)-chart, with \(B_4\ne0\) and residue \(\Delta=0\). The only selected block is the precise \(\mathrm{TRI}\) record \((d_T,d_r)=(1642,1)\) with 1643 ascending coefficient bytes and SHA-256 \(\texttt{3143266d4a6253dde9d384409dc9032e488e834cdf4ce8220432660df228ddc9}\). The other records are not searched or executed. No full polynomial \(N'(T)\), global resultant expansion, or original \(F,M\) is built. This can only exclude or narrow the guarded Delta-drop part of this one block. Unrestricted real ERK12 stays **19–20**.

## 1. Same exact bounded kernel as the small pilot

The [degree-five receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-five-quotient-selector/receipt.txt) checks the full signed divided and undivided \(6\) by \(6\) comparisons in its small quotient, and verifies both \(T=5\) root values \((28,34)\) and \(N'_{\rm off}(5)=18\). It also records the fast quotient arithmetic and an empty degree-five support. This program authenticates that receipt and uses the exact same homogeneous cubic formulas, same divided Bézout matrix, same chosen orientation and quadratic norm. It does **not** rerun either the degree-five block or the \(T=5\) holdout, and contains no \(6\) by \(6\) oracle. The [proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-homogeneous-pencil-scale-cap-544/README.md) covers the literal column division and all rank/degree drops algebraically, not only at those examples.

Read the signed normalized original TRIPLES from their pinned receipt. For the [verified compensation quotients](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt) recheck all three literal multiply-backs \(\Delta W_{ij}=U_iV_j-U_jV_i\) in the **full small coefficient polynomials** before applying any modulus. Construct only the cubics and the divided \(3\) by \(3\) Bézout determinant in the specified finite quotient. Their highest cubic coefficients satisfy the exact formulas \(f_3=U_2^3,\ g_3=U_2(U_1^2-U_0U_2)\); the program checks them there. The divided entries use \(U_2^2\) and \(U_1^2-U_0U_2\) as proved, not division by any evaluated \(U_2\) (which may be a zero divisor). The known \(q_0,q_2,T-5\) parts are removed only for this stated scope; the source reports the exact removed factor. A rank-zero witness in a scale record is not used as the physical \(r\).

## 2. All degree drops, no split-field scan

Let \(\Delta=d_2r^2+d_1r+d_0\). Use exact gcds in the selected squarefree scale block to split into the four disjoint cases:

* Where \(d_2\) is a unit, form the free rank-two algebra by the monic \(\Delta/d_2\). Evaluate the divided \(3\) by \(3\) determinant there and take its genuine quadratic multiplication norm, allowing repeated roots and any residue extension. The support gcd gives the exact necessary set of this projection (all removed scalars are units here).
* Where \(d_2=0,d_1\ne0\), test only the true finite root \(r=-d_0/d_1\) directly. This leaves no spurious \(r=\infty\) from padding and uses only the checked linear coefficient as an inverse.
* If \(d_2=d_1=0,d_0\ne0\), no finite drop root exists and that subblock is empty under the named hypothesis.
* If all three coefficients vanish, retain that entire subblock OPEN: this is an identically-zero \(\Delta\), not a justification for treating the scale as excluded.

The product of the eligible component factors is checked to be a divisor of the exact tested block, and its degree is at most 544 by the global off-base necessary projection theorem. The code prints full bytes of the resulting small support polynomial, with exact degrees and digests for longer intermediate subblocks. A retained scale is only necessary support and says nothing about a physical inverse line or a lift. No \(T\)-factorization, per-scale scan, or branch outside the one input block is performed.

## Held resource contract

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 50s python3 replay.py /path/to/ai-generated/research

One fixed invocation, no flags selecting another block and no fallback. Python 3.10+ with python-flint 0.9.0. The program caps wall time at 45 seconds, CPU at 40 seconds, address space at 1 GiB, regular-file output at 16 KiB and authenticated reads at 256 KiB. Each live degree-at-most-1642 quotient branch uses at most 500 rank-two products or 3,006 native modular \(T\)-products, each of pre-reduction degree at most 3282, plus the explicitly checked gcd/Euclid operations. Short coefficient arrays have the same bounds as in the pilot. The return prints operation counts; no wall-time estimate is an observed mathematical result. If any cap, pin, exact division or degree check fails, there is no scope conclusion. All verification and flush occur before the deliberate successful exit that avoids FLINT teardown. No worker execution.
