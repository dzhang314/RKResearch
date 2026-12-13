# Held midpoint trace-zero phase 2: four paid residue factors

**Held, not executed.** Fix the literal marker branch at **exact physical \(t=1/2\)**, genuine nonzero affine quotient, and a trace polynomial **identically zero in characteristic zero**. Retain the regular original scalar inverse locus of the [phase-1 exact midpoint receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-exact-r-support-phase-one-selector/receipt.txt). The only inputs are its four independently authenticated prime-61 factors of degrees \(2,2,9,23\), all simple, with a true unit \(r\)-leader. A unit six-contact determinant rejects the corresponding geometric roots. This phase does not examine solutions with a nonzero trace, assert equality of the phase-1 support to \(F(1/2,r)\), or remove the eleven separately logged original inverse-zero loci. Unrestricted real ERK12 remains **19–20**.

## True old rows and the homogeneous test

Every actual \(r\) on the stated phase-1 locus is integral at the selected place. Each reduced root is covered by one of the four authenticated irreducible factors over \(\mathbb F_{61}\), with base extension to its degree as needed. The code checks the exact factor multiply-back against the unit-led primitive polynomial. It uses only the source of the literal univariate *old-coefficient prefix* from phase 1, once; it does not rerun the phase-1 gcd and projection or form any bivariate expression. It reads the original coefficient values in the four indicated fields with no division by a nonunit. Any failed evaluation or guard records OPEN for that factor.

The literal normalized third \(X=1\) has \(V=1,W=0\), and at this midpoint \(P(1)=m(1)=0,\ P(2)\ne0\). The old harmonic pair and earlier late pair are their genuine monic quadratics. Check all reductions used in the old singleton, filled and late secant denominators. Recover \(X_{10}=-j_0/j_1\) with the original unit \(j_1\), check the literal degree-two tenth, both divided squares and the actual head square. Use the exact literal identity
\[
      H_g-fD_g=(X-1)Q\,\pi L_c a(X-r)
\]
and the true nonzero tenth prefactor, not a division by \(X_{10}-r\) or a substitute old head. All these checks precede the determinant; a lost rank, degree, separation or denominator is OPEN.

Use [the independently verified six-contact model](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-trace-zero-six-contact-fixed-61-selector/README.md). In physical \(Z\), \(H(Z/t)=Z^2(2t-Z)I^\circ+(Z-t)Q_Z J^\circ\), where both unknown polynomials have degree at most two and \(I^\circ\ne0\). Let \(\Psi'(Z)=Z D_5(Z)\), \(\Psi(0)=0\). At this midpoint \(T_0=(Z-1)\Psi\) and \(Z-2t=Z-1\). In the fixed quintic quotient \(D=D_5/132\), \(Z-1\) and \(T_0\) are units, so the trace rows are the coefficients \(Z^2,Z^3,Z^4\) of the remainder of
\[
       (1-Z)^3\bigl[Z^2(2t-Z)I^\circ+(Z-t)Q_Z J^\circ\bigr]/\Psi(Z).
\]
The script also compares this midpoint simplification with the genuine \(T_0\)-based expression in the quotient. Append the two actual monic \(\mathcal T_Z\)-remainder rows of
\[
               t Z_{\rm sec}(Z/t)J^\circ-ZI^\circ
\]
and the literal tenth row
\[
 D_g(X_{10})J^\circ(Z_{10})
    -\bigl(\pi L_c a(X-r)\bigr)(X_{10})\,I^\circ(Z_{10})=0 .
\]
This is the original necessary homogeneous six-by-six matrix. The code never reconstructs unknown \(H,I\) or assumes either integral. An actual real solution makes the determinant exactly zero before reduction because its nonzero \(I^\circ,J^\circ\) vector lies in the kernel. The coefficient checks give integral matrix entries at the chosen place, so a unit determinant in the corresponding residue field is a contradiction even if the unknown head coordinates have poles. A zero determinant is necessary support only.

The receipt, if accepted, will show each of the four exact determinant wires or a named OPEN status. If all four are units, its conclusion is exactly the **paid midpoint inverse-locus trace-identically-zero** exclusion. The original eleven inverse-zero loci are still reported outside this result, independently of whether they have any true points. No other marker scale or nonzero trace is tested.

CPU limit 22 seconds soft / 24 seconds hard, address space 768 MiB, external wall cap 30 seconds. The Python entry point explicitly flushes and exits only after the complete exact check returns, to avoid extension-context destruction-order noise; unhandled exceptions still fail. OPEN is an observed scope status, not a mathematical success.

    sha256sum --strict -c SHA256SUMS
    sha256sum --strict -c JOIN_INPUTS.sha256
    timeout -k 2s 30s python -B replay.py
