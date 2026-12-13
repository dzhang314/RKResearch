# Opposite sole pole: exact factorization and held two-field line tests

**Held source, no execution.** This engine treats only the sole **other** reflected double \(y\) being a pole, with integral reflected match \(\rho\), in the shared paid regular real width-nineteen zero-affine \(F\) chart at \(47\). It retains unit primitive marker and nonzero canonical residue rank two. Its two fixed field choices cover every root of the exact reduced opposite-pole condition, not just roots in the former quadratic coefficient field. No new exclusion or unrestricted real ERK12 improvement (**19–20**) is claimed.

## 1. The original boundary and its two irreducible factors

The [actual opposite-pole classification](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-zero-and-pole-double-boundaries/README.md#1-ingress-and-pole-orientations) gives unit \(\rho\) and
\[
                           D_5(\bar\rho)=22\bar\rho^5 .
\]
Indeed \(D_5(\rho)\) is a unit, the pole term has the exact fifth-power valuation, and the leading coefficients in the original reverse relation give \(132=6D_5(\bar\rho)/\bar\rho^5\) after the valuation comparison. No pole is reduced as an affine residue. The normalized fifth degree equation factors over \(\mathbb F_{47}\) as
\[
         \frac{\bar D_5(X)-22X^5}{16}
                     =(X^2-3X+17)(X^3-10X+33).
\]
The numerator's leading coefficient \(132-22\) reduces to \(16\). To verify the factorization and irreducibility in small exact arithmetic, put \(u=1/X\). The monic reciprocal factors are
\[
                (u^2-14u-11)(u^3-6u^2+10).
\]
The quadratic discriminant is \(5\), a nonsquare at \(47\). For the cubic \(B=u^3-6u^2+10\), repeated multiplication modulo \(B\) gives the following ascending coefficient triples:
\[
\begin{array}{c|rrrr}
 &u^8&u^{16}&u^{24}&u^{48}\\ \hline
 & (15,-10,-1)&(12,19,-9)&(11,-19,-10)&(3,-8,5).
\end{array}
\]
Since \(u\) is a unit in this quotient, it follows that
\[
                  u^{47}-u\equiv-(5u+8)(u+1)\pmod{B}.
\]
The two possible common roots are \(-8/5=-11\) and \(-1\); at them \(B\) has nonzero values \(21,3\). Hence \(B\) has no linear factor and is irreducible. The original two factors are reciprocal, distinct, irreducible of degrees two and three, and their product is squarefree. In particular a quadratic-field-only test would omit the entire cubic orbit.

Every root \(\bar\rho\) of the equation is nonzero (its constant term is nonzero), and \(\bar D_5(\bar\rho)\ne0\) because \(22\bar\rho^5\ne0\). The two allowed IDs select the actual two factor fields, not an embedding that presumes rational old coefficients. Each choice covers every conjugate of the selected root by Frobenius.

## 2. The actual degree-lost kernel and exact fixed line

Write \(Z=tX\) and \(z=1-\bar\rho\) for the finite forward double residue. After actual monic filled division the other forward double is a pole; its primitive linear factor has constant reduction. Therefore the reduced quadratic line loses just its top degree and is \(q=Z-z\). Reflection gives \(\bar D(z)=-\bar D(\bar\rho)\ne0\) for \(D=D_5/132\). The [canonical inverse-line argument](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-sole-matched-pole-fixed-line/README.md) needs only unit-marker transfer and nonzero canonical reduction, not either old head denominator as a residue unit. Hence the actual common multiplier is on the line
\[
                 \ell=(\bar D(Z)-\bar D(z))/(Z-z),\qquad
                 q\ell\bmod\bar D=-\bar D(z).
\]
The selector independently checks the old factorization, correct original pole equation, true-residue reflection, monic quotient and its inverse product. A second synthetic read computation uses
\[
  B_4=1,\quad B_3=21+z,\quad B_2=45+zB_3,\quad B_1=29+zB_2,\quad A=zB_1 .
\]
For clarity in the natural factor generator \(\bar\rho=X\) the five read vectors are
\[
\begin{array}{c|l}
\text{ID}&(A,B_1,B_2,B_3,B_4)\\ \hline
\texttt{pole-quadratic}&(39-X,\ 21-10X,\ 3+27X,\ 22-X,\ 1)\\
\texttt{pole-cubic}&(28+X+30X^2,\ 35+41X+24X^2,\ 20+24X+X^2,\ 22-X,\ 1).
\end{array}
\]
These follow by the defining factor relation in that field, and are checked against the actual polynomial reads.

## 3. Controlled coefficient-width generalization, not a new global reconstruction

The [existing receipt-only fixed-line engine](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-plus-orbit-scale-envelope-selector/README.md) is hash-checked and reused. The selected field and line are replaced by the exact data above. A coefficient of its finite field is packed in \(d\) ascending base-\(47\) bytes, not hard-coded at \(d=2\), and its scale-field Rabin check uses \(47^d\) with \(d\in\{2,3\}\). The original raw archive data remain \(\mathbb F_{47}\) polynomials embedded into this field. All gcds and split scale factors are checked after that base change, so a factor linear over the selected field cannot be dropped. The \((11,2)\) equations, degree-\(\le44\) projection, bounded exact scale-envelope union, and true same-\((T,r)\) zero-matrix subtraction are unchanged.

Only one selected ID runs per process. A complete empty test excludes that factor's entire Frobenius orbit, and **both** verified-empty tests would be needed to close this branch. Any surviving fibre, vacuous projection, or failed read remains OPEN. The inherited 20-second inner limit, hard outer 25 seconds, 1 GiB, 64 KiB output file and 32 KiB managed stdout caps apply. No old \(F/M\) reconstruction or alternate factor fallback is inserted.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout --signal=TERM --kill-after=1s 25s python -B replay.py pole-quadratic
