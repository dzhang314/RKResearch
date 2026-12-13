# Verified Bezout eligibility gate on the five verified triangular blocks

**Exact eligibility check, replayed.** Use only the [observed canonical triangular receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt): five product-algebra blocks of total dimension \(1709\), already pivot-saturated and stripped of the excluded \(h_{13}\) coordinate. Generate the two original binary cubics and the denominator quintic inside those blocks, then apply a \(3\times3\) Bezout determinant and a sufficient no-common-pole guard. This is the first eligibility gate, **not** the six-equation membership solve, no reverse-norm or physical-method test. No old reconstruction, whole-field scan or \(h_{13}\) evaluation is part of this gate. Unrestricted real ERK12 stays **19–20**.

## 1. Literal binding to the old data and the descended coefficient convention

Check the input manifest, receipt bytes and READY digest of the ordered BASE/TRIPLES/TRI records. Parse the one original \(T\) base and the five squarefree scale factors with paired monic \(r\)-polynomials; check the recorded \((d_R,d_T)=(1,1642),(2,5),(3,12),(4,4),(5,1)\), scale disjointness/divisibility and unreduced dimensions. No representative is inferred from a digest. The three original exact common signed triples are in order \(A,B_1,B_2\), each \((\Delta_i,U_i,V_i)\) from the observed \(\texttt{TRIPLES}\) payload. With \(D_*=\prod_i\Delta_i\), use the original pivot fit
\[
 (A,B_1,B_2)_\lambda=(U_i\prod_{j\ne i}\Delta_j)_i,\qquad
 (A,B_1,B_2)_\mu=(V_i\prod_{j\ne i}\Delta_j)_i .
\]
The final two reads \(B_3,B_4\) are \((D_*,0),(0,D_*)\) in these respective basis columns. Check that \(D_*\) is a unit on every localized block. The common scaling is the one of the [accepted finite-algebra gate](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-finite-algebra/README.md); no choice of evaluated old Cramer pivot occurs. For either column the multiplier is
\[
                 L(Z)=(A+d_1 B_4)+B_1Z+B_2Z^2+B_3Z^3+B_4Z^4,
                      \quad d_1=20/132 .
\]
Its pencil is \(\lambda L_\lambda+\mu L_\mu\).

Use the [verified \(1,2,2\) marker splitting](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-binary-cubic-rank-criterion/README.md#3-descent-and-bidegrees-for-the-actual-47-chart), with \(\theta^2=-6\) in \(\mathbb F_{47^2}\). In forward \(Z\) the ordered markers are
\[
           z_1=\tfrac12,\quad z_2,z_3=-4\pm\theta/4,\quad
                                      z_4,z_5=5\pm\theta/4 .
\]
Check distinctness, the original \(D_5\) evaluations, and the permutation under \(\theta\mapsto-\theta\). In the split extension algebra evaluate the five linear forms \(l_i=\lambda L_\lambda(z_i)+\mu L_\mu(z_i)\). For each \(I_m=\{1,2,3,m\}\) construct the signed \(C_m\) by its original divided-difference weights \(1/\prod_{j\in I_m\setminus\{i\}}(z_i-z_j)\). Independently compute both and check that conjugation interchanges \(C_4,C_5\). Use the exact descended \(C_+=C_4+C_5\), \(C_-=(C_4-C_5)/\theta\); the basis change determinant is \(-2/\theta\ne0\). The denominator quintic \(\delta=\prod_i l_i\) has zero imaginary part and is equivalently \(l_1\operatorname{Norm}(l_2)\operatorname{Norm}(l_4)\); check both expressions. Cubic and quintic coefficient vectors use ascending \(\lambda\) exponent and their respective homogeneous degrees three and five. The conceptual \(S\) in the accepted rank criterion has three monomial-shift columns per \(C_+,C_-\), in order \(\mu^2,\lambda\mu,\lambda^2\) and row degrees \(0,\ldots,5\) in \(\lambda\). No such \(6\times6\) matrix need be formed. The whole trace descent depends only on the fixed constant marker extension, not on the parity of any actual residue field.

## 2. A small determinant, including drops in degree

Write \(f=C_+(X,1)\), \(g=C_-(X,1)\). In ordinary ascending powers \(X^iY^j\), \(0\le i,j\le2\), construct the \(3\times3\) Bezout coefficient matrix \(B\) of
\[
                         \frac{f(X)g(Y)-g(X)f(Y)}{X-Y}.
\]
For \(i>j\) the coefficient \(f_i g_j-g_i f_j\) multiplies \(\sum_{k=0}^{i-j-1}X^{i-1-k}Y^{j+k}\). This is exact polynomial division before evaluation, or bihomogeneous \((2,2)\) division by the corresponding projective bracket. Use no evaluated leading coefficient. The exact signed identity is
\[
                \det B=-\operatorname{Res}(C_+,C_-)=\det S
\]
with the standard product convention \(\operatorname{Res}(C_+,C_-)=f_3^3\prod_i g(x_i)\) and the stated ascending \(S\) order. First work over the generic splitting field where \(f\) has nonzero leader \(f_3\) and three distinct roots \(x_i\). The Vandermonde sandwich \(VBV^{\mathsf T}\) is diagonal with \(f'(x_i)g(x_i)\), so \(\det B=-f_3^3\prod_i g(x_i)\). Independently, in the temporary basis \(1,X,X^2,f,Xf,X^2f\) of polynomials through degree five, the first block of \(S\) lands in the second three coordinates, and the upper-right block is multiplication by \(g\) modulo \(f\). Exchanging the two row blocks contributes \((-1)^9\), and the temporary basis has determinant \(f_3^3\) in the original ascending basis. Thus \(\det S=-f_3^3\prod_i g(x_i)\) with its stated exact orientation. Only its zero locus is used. Polynomial identity extends the formula through degree drops, zero cubics, multiple roots, and the point at infinity; it is not an affine specialization argument at a missing leader.

Use also the single collision polynomial
\[
              \Xi=[l_1,l_2]\,[l_1,l_3]\,[l_2,l_3]\,[l_4,l_5],
       \qquad [l_i,l_j]=l_{i,\lambda}l_{j,\mu}-l_{i,\mu}l_{j,\lambda}.
\]
Conjugation swaps \(2,3\) in the first product (sign minus), and \(4,5\) in the last bracket (sign minus), so \(\Xi\) is defined over the base field. If \(\Xi\ne0\), no \(l_i\) is identically zero, and at any projective pole at most one form of the shared triple and at most one outside it vanish. A common pole of the two four-slot cubics would need the vanishing forms either to include two shared slots or at least three slots in total: with a single zero in one interpolation set that cubic has its one nonzero omitted-slot term. Neither possibility occurs at \(\Xi\ne0\). Thus \(\det B=0\) there guarantees a **geometric** common zero away from all poles. This is existence of a unit inverse line in the candidate plane, not a lift, reverse compatibility or any actual stage determination.

## 3. Exact partitions in the nonreduced triangular blocks

In a block \(R[r]/J\) with \(R=\mathbb F_{47}[T]/q\) squarefree and monic \(J\) of degree \(d_R\le5\), use on any monic inherited divisor \(G\mid J\)
\[
                        G_{u=0}=\gcd(G,u^{d_R}),\qquad
                        G_{u\ne0}=G/G_{u=0}.
\]
The exponent is at least the multiplicity of every irreducible factor of \(G\) in each field component of \(R\). Hence each split keeps the entire original multiplicity at each geometric root, whether or not the test value \(u\) is nilpotent in the block. Check monic exact quotient, multiply-back and coprimality. If an \(r\)-Euclidean leading coefficient is a zero divisor, make the exact coprime scale decomposition by the same previously checked \(\gcd(q,c(T))\) rule and apply the same fixed read to the smaller coefficient blocks, not individual geometric fibres. Reuse only the old coefficient/monic arithmetic helper definitions; no old preprocessing top-level loop runs. The six \(\delta\) coefficients are tested by consecutive zero-intersection splits. The final classes are disjoint:

| Class | Geometric condition | Meaning |
|---|---|---|
| DET-UNIT | \(\det B\ne0\) | No common cubic zero, hence no unit inverse. |
| QUINTIC-ZERO | \(\det B=0,\ \delta\equiv0\) in the pencil | No invertible line, independent of ranks. |
| GEOMETRIC | \(\det B=0,\ \delta\not\equiv0,\ \Xi\ne0\) | A unit inverse line exists over the algebraic closure; still only a candidate. |
| OPEN-POLES | \(\det B=0,\ \delta\not\equiv0,\ \Xi=0\) | Common poles may account for the vanishing. The exact membership test has **not** been done. |

Require recombination of each \(J\) and every initial scale block, even for missing classes. Report dimensions and geometric counts separately (a derivative gcd in \(r\), where \(d_R<47\), gives the latter), and pin all input cubic/quintic coefficients by their block digests. Output the exact triangular support in the GEOMETRIC and OPEN-POLES classes; in OPEN-POLES also emit the explicitly restricted cubic/quintic coefficient payload for an independently reviewed later step. No sparse rank, real tableau lift, full membership, reverse orientation or \(h_{13}\) test is performed.

Use only the fixed five input TRI blocks. Caps: at most 24 strict coefficient splits, \(160\,000\) counted modular coefficient products, 40 seconds internal, hard 45 seconds external, 3 GiB memory, 128 KiB file/64 KiB stdout. An unexpected guard, split, size or identity stops OPEN, with no rescue scan or solver. The receipt finishes with a READY digest of coefficient pins, the class summary and retained blocks only after all guarded checks. To reproduce:

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout --signal=TERM --kill-after=2s 45s python -B replay.py

## 4. Observed result and the one unresolved pole check

The bounded run rejected 1,707 quotient dimensions (1,673 geometric
points) by the nonzero determinant. It found one certified eligible
geometric point and left one possible common-pole case. The former is
(T,r)=(9,23), from scale polynomial T+38 and fibre polynomial r+24,
with residues taken modulo 47.

For the possible common-pole case (T,r)=(5,0), the receipt gives the
following exact affine polynomials in ascending coefficients over F47.
The cubics f,g and quintic δ are each divisible by X+15; their
quotient coefficient lists are respectively (6,35,10), (45,32,28),
and (44,33,2,16,31). Moreover
`(36+8X)f + (37+24X)g = X+15`.
Thus the only common cubic root is X=32 and it is a pole. The
nonzero cubic leading coefficients 10 and 28 rule out a common
root at infinity. This rules out that one case without the general
membership matrix. The sole remaining point is only a geometric
candidate: no real lift or reverse-clock compatibility is claimed.
