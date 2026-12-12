# The true tenth at slope \(23\) after the harmonic label collision

**Proposition.** In the [paid real nineteen-stage affine \((0,2)\) chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-tangent/README.md), impose the genuine whole-middle zero-affine identity and original guards, and let \(\overline{t/(r-2)}=23\). After regularizing the true harmonic interpolation, the original tenth is integral with residue \(0\) or \(2\), and the original equations give the head and tap values below. Neither branch is excluded by these tests. The result applies to both characteristic-zero tangent candidates reducing to slope 23; it does not discard either candidate or cover slope 37. The unrestricted real ERK12 interval stays **19–20**. Written exact proof with arithmetic replay, not native Lean.

## 1. Keep the actual literal row in the harmonic interpolation

Here \(\bar\kappa=-1\), and \(Q\) reduces to \((X-1)(X-31)\). The two actual older harmonic clocks remain distinct from each other and from the actual literal head at \((1,1,0)\) by the paid original chart. In particular only their **residues** collide with the literal label. The earlier quadratic \(\bar{\mathcal T}\) is disjoint from \(\bar Q\) and from \(0,1,2\), and the earlier late safe \(Z_*\) is a unit on it under the tangent guard calculation.

Use the [exact harmonic normalization](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-rebate-four-twenty-five-disc/README.md#1-cancel-old-label-factors-before-reducing) on both initial inputs and matching outputs. For any original feature or RHS that appears on the harmonic line set \(g_h(X)=g(X,f(X),w_h(X))\). The literal stage gives the same \(g_h(1)\) because \(f(1)=1,w_h(1)=0\) exactly. Keep its actual row and replace the two harmonic rows by the values of
\[
                         \frac{g_h(X)-g_h(1)}{X-1}.
\]
This is an exact polynomial quotient with integral coefficients. The row operations are invertible at the two true clocks, since each differs from 1 in characteristic zero. Now take the two coefficient rows modulo \(Q\) in this divided model. Their residue Vandermonde is a unit, since the residue harmonic roots are 1 and 31. At residue 1 the divided row is the derivative of \(g_h\) at 1, with tangent \((1,1,-4/3)\), not a copy of the literal row. This exact frame is used for the original initial fits, including their right-hand sides. Its determinant reduces to 29.

Likewise, in each original scalar interpolation with harmonic datum \(F(X)/f(X)\) and literal/filled linear interpolant \(l(X)\), the exact numerator \(F-f l\) vanishes at 1. For the first-five fit corrections this is because their constant at literal \(1\) is the actual value on \((1,1,0)\); for the older square and driver interpolants the claimed value follows from \(f(1)=1,w_h(1)=0\). Take \(\operatorname{quo}_{X-1}(F-f l)\) in the polynomial ring, then invert only \((X-2)f(X)\) modulo \(Q\). This inverse is a unit at both reduced harmonic roots. No interpolation divides by the vanishing residue of the true separation from literal 1.

With these exact changes the original older late quadratic reduces to \(X^2+28X+16\), and the older late head, driver and calibration ratios all have unit denominators. The replay checks the safe \(Z_*\) and the actual \(K_0+K_1 V_{\mathcal T}\) denominators in the entire late quotient. The calibrated \(\ell_0,\ell_1,\ell_2\) reduce to \(23,5,6\). The two true old square rows, in their coefficient frame, have determinant 26 in residue, so the actual square parameters \(k,u_{\mathrm{sq}}\) are integral with residues \(30,29\).

## 2. The two genuine tenth alternatives

Use the [original four tenth equations](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection/README.md). Their head and constant columns have exact factors \(X-2\). Divide these two columns polynomially, interpreting the old unknowns as the actual unweighted old moments divided by the nonzero \(\delta=X_{10}-2\). The resulting augmented determinant has degree at most seven because the head degree is at most two, the constant degree at most five and the old columns are constant. The exact monic factors \((X-1)Q\mathcal T\) are justified by the five padded earlier single rows in characteristic zero, even though the first two of these factors meet in residue. The compensated quadratic reduces to \(22X(X-2)\), a unit-led quadratic. Therefore the true \(X_{10}\) is integral with residue \(0\) or \(2\).

At each residue the true compensated head and moment solve has a unit minor. The replay evaluates every original lower row and the true square. With
\[
               m_0=\frac{\tau_y+\tau_z}{\delta},\qquad
               m_1=\frac{y\tau_y+z\tau_z}{\delta},
\]
for the two actual older late clocks, the paid reductions are
\[
 \begin{array}{c|c|c|c|c}
 \bar X_{10}&\bar V_{10}&\bar W_{10}&(\bar m_0,\bar m_1)&
                  \text{square residual}\\ \hline
 0&14&6&(1,32)&0\\
 2&30&20&(5,23)&0 .
 \end{array}
\]
In both cases \(m_1-Xm_0\) is a unit on the whole old late quotient in residue. The true old Vandermonde is a unit, so each actual old late tap divided by \(\delta\) is a unit. In the residue-zero alternative \(\delta\) is a unit and both true late taps are units. In the residue-two alternative their valuations equal \(v(\delta)>0\). Its head reduces to \(30=\bar k\), i.e. the other filled head, and not to \(-4\). The [exact alternate-anchor identity](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-two-e3-quadratic-physical-tenth/README.md#2-identify-the-actual-second-anchor-before-dividing-anything-by-delta) is the relevant one for any later \(\delta\) compensation. Neither of the two tested tenth alternatives is an actual existence claim, and no lower-eleventh pivot or grade-seven rank is checked here.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    timeout 20s python -B replay.py | diff -u replay.expected.txt -
