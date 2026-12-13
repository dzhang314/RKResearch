# Held unit-marker line for two finite reflected-zero doubles

**Held source, no execution.** In the shared paid regular real width-nineteen zero-affine \(F\) chart at \(47\), retain unit primitive marker and nonzero canonical rank-two reduction. This tests only two actual integral reflected doubles **both having zero residue**. It does not use a specific \(y/\rho\) residue or ordinary-square integrality and does not test a pole or a nonzero coincidence. No new closure or unrestricted real ERK12 change (**19–20**) is asserted.

## Exact inverse division and reads

The [original zero-boundary kernel proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-zero-and-pole-double-boundaries/README.md#3-direct-common-matrix-ingress-for-these-edge-shapes) uses true reflected clocks \(\rho=1-c_{15}\), \(y=1-c_{13}\). Both have positive valuation here, so their physical forward labels \(Z_\rho=1-\rho,\ Z_y=1-y\) are integral and reduce to \(1\). In the exact inverse cubic remove the **actual monic filled factor** \(Z-2t\); the remaining actual factors are \((Z-Z_\rho)(Z-Z_y)\) up to scale, still monic primitive with unit leading coefficient. Thus the actual reduced quadratic is \(q=(Z-1)^2\). The distinct true double clocks are not identified by their common residue, and numerical \(Z=1\) is not the literal old normalized \(X=1\) unless earned separately.

The [common scalar/kernel argument](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-sole-matched-pole-fixed-line/README.md#2-the-canonical-common-nonzero-multiplier-is-the-inverse-line) only needs a unit primitive marker, a unit filled factor and a nonzero canonical residue matrix. The actual \(\bar L q\) is a nonzero constant in the fixed quintic quotient, hence \(\bar L\) is proportional to \(q^{-1}\). With \(\bar D(1)=26,\ \bar D'(1)=3\), use the exact monic divisions
\[
 \ell_1=\frac{\bar D(Z)-\bar D(1)}{Z-1}
       =Z^4+22Z^3+20Z^2+2Z+5,\qquad
 P_2=\frac{\ell_1-\bar D'(1)}{Z-1}=Z^3+23Z^2+43Z+45.
\]
Then \((Z-1)^2\ell_1^2\equiv 26^2\) and
\[
      \ell_1^2\bmod\bar D
       =3\ell_1-26P_2
       =3Z^4+40Z^3+26Z^2+16Z+20 .
\]
The second equality can be checked independently: multiply \(3\ell_1-26P_2\) by \((Z-1)^2\) and use the two polynomial divisions, obtaining \(26^2\bmod\bar D\). Since \((Z-1)\) is a unit modulo \(\bar D\), these degree-at-most-four representatives agree. Both product and exact read identities are checked. The five reads of this representative are \((11,16,26,40,3)\), since \(A=20-3\cdot3=11\). They could be rescaled to \((35,21,40,29,1)\), but no \(B_4\) division is used.

This one line covers all the old zero-boundary ratio possibilities \(1,6,17\); the [simple-square zero-singleton consequence](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-zero-coalescence-simple-square-singleton/README.md) is a different conditional result and is not used to earn the present line. Nor does the selector treat either pole branch or the [nonzero critical coincidence](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-coalescent-nonzero-double-confluence/README.md) as having kernel \((Z-1)^2\).

## One exact receipt-only selector; other finite families not enabled

The wrapper changes only this fixed line and labels in the [same scale/same-pair engine](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector/README.md). It checks two monic divisions, two independent inverse-line calculations and all five reads. The auxiliary \(\mathbb F_{47^2}\) field is only a coefficient extension; this is a rational direction. The original degree-\(\le44\) line projection, exact scale-envelope union, geometric factorization (including linear splits), and true same-\((T,r)\) zero-matrix subtraction are unchanged. A remaining fibre or incomplete result is not an exclusion. Hard outer 25 seconds and inherited internal and resource caps; no construction of \(F,M\) or exploration of another line.

For a later finite boundary family, the same construction works with \(q=(Z-z)^e\): use
\[
              \ell_z=\big((\bar D(Z)-\bar D(z))/(Z-z)\big)^e\bmod\bar D ,
\]
checking \(\bar D(z)\ne0\). In the opposite sole-pole case \(e=1,\ z=1-\bar\rho\); factor \(D_5(\rho)-22\rho^5\) over \(\mathbb F_{47}\) and keep every irreducible factor of its squarefree part. Each root is nonzero and nonmarker, and one coefficient field per actual factor with Frobenius descent covers all roots. That may need a coefficient extension larger than the current quadratic one, with its packing width and \(47^d\) irreducibility checks adapted, rather than keeping just roots in \(\mathbb F_{47^2}\). In the nonzero finite coalescent case \(e=2,\ z=1-\bar c\); the critical factors are \(c-19,\ c-29,\ c^2-c+39\). Their three fields already embed in the current quadratic field. None of those factor tests is enabled here. Both-pole, opposite sole-pole, and general finite-distinct cases are not merged into this one-line check.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout --signal=TERM --kill-after=1s 25s python -B replay.py
