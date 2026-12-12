# No nonmidpoint host admits the nonzero raw pair after a clean seventh

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\), suppose the nonzero affine terminal marker shares one of the four nonmidpoint interior fixed hosts. Then physical7 cannot be clean with both physical8 and physical9 raw at distinct nonzero abscissae. Together with the [midpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-midpoint-clean-seven-two-nonzero-raw-exit/README.md), this closes that two-nonzero-raw chronology at all five hosts. The origin-eighth coincident clean-tenth chronology is not part of this theorem. Unrestricted real ERK12 remains **19–20**. The certificate uses exact arithmetic and the original tableau, not native Lean.

## 1. Work in the common quartic field

Set \(\alpha=66\eta-33\), so the coefficient field is the irreducible quartic \(\alpha^4-990\alpha^2+179685=0\). All four real hosts give embeddings of the same field. Use the three true conditions \(K=R_1=M=0\) and guarded rational reconstruction of the two actual raw clocks established in the preceding packets. Here \(t=c_3,\ S=X_6=X_7,\ y=X_{10}\), and \(M\) is the original, undivided marker on the raw pair. The midpoint proof gives the scalar projection scheme and the geometric support of the content removed from \(M\).

The replay first works in the rational quartic coefficient field, with no prime specialization. It verifies exact divisibility of the quartic \(t\)-pseudoremainder of \(M\) by the **same** content polynomial as at the midpoint. Every factor of this content is already guarded on the actual reconstructed pair, except \(S-4\), treated separately before using that quotient. This yields \(M_{\mathrm{red}}\). Then the exact \(t\)-resultants
\[
 D=\operatorname{Res}_t(K,R_1),\qquad
 E=\frac{\operatorname{Res}_t(K,M_{\mathrm{red}})}{(S-4)^3 S^6}
\]
are necessary. The division in \(E\) is exact. Their \((y,S)\)-degrees are \((12,20)\) and \((12,36)\).

## 2. Calculate the exact outer resultant, not a fitted modular polynomial

After multiplying \(D,E\) by fixed nonzero rational scalars to give primitive coefficient arrays in \(\mathbb Z[\alpha]\), form their \(12\times12\) Bézout matrix in \(y\). Its determinant is, up to a fixed nonzero scalar, \(\operatorname{Res}_y(D,E)\). The degree in \(S\) of each entry is at most \(20+36=56\). Hence the determinant has degree **at most 672**, before any calculation. Evaluate the determinant exactly in the degree-four integer coefficient algebra at all 673 values \(S=0,1,\ldots,672\), using fraction-free elimination with exact divisions at nonzero pivots. A zero pivot column in the remaining matrix certifies zero determinant. Reconstruct each of the four coefficient polynomials by its forward differences divided by the factorials in the falling-factorial basis. These 673 exact evaluations determine the whole polynomial under the verified degree bound; two further exact evaluations are cross-checks.

The result has exact degree 656. Its verified exact divisor is
\[
 S^{80}(S-1)^3(S-2)^{16}(S-3)^{16}(S-4)^7(3S-5)^{16}
 (9S^2-46S+60)^{16}(3S^2-6S-4)^3,
\]
of degree 176, leaving degree 480. At the chosen place above 1697 with \(\eta\mapsto216\), the replay independently calculates the direct residue resultant of the two \(t\)-projections. It agrees up to a unit with the reduction of the exact degree-656 determinant. In particular its true leading coefficient is a unit, so \(S\) is integral. The reduction of the exact residual factor retains degree 480, is square-free, and is disjoint from the exact artifact factors. We use one place of the abstract host field because the real hosts are conjugate; it extends to the proposed algebraic tableau coefficients.

## 3. Handle the actual artifact strata and the ordinary original rows

The conditions \(S=0,1,2\) and \(9S^2-46S+60=0\) violate the real guards. At \(S=4\) the exact \(K\) has degree three in \(t\). The two exact resultants with the **unstripped** \(R_1,M\) have respective \(y\)-degrees 9 and 54. A full-degree reduction and constant gcd at the chosen place exclude any common finite \(y\); no assumption of its integrality precedes the unit leading coefficient.

At \(S=3\) and \(S=5/3\), the monic factors \((y-4)^4,y^4\) respectively divide both exact \(D,E\); the checks in the residue show these are the entire common factors, with a unit leader. Therefore the actual \(y\) is \(4\) or \(0\) respectively, violating \(B_*\ne0\) or freshness. For \(3S^2-6S-4=0\), the exact monic cubic \(Y\) from the midpoint proof likewise divides both projections, and the originals vanish at its exact \(t=0\) witness. Both roots \(S\mapsto818,881\) over 1697 are checked. In each case a degree-12 unit leader in \(y\) and the residue gcd identify the exact \(Y\). At all six resulting \(y\) residues, \(K\) has its unit quartic leader and the original \(K,R_1,M\) have gcd \(t\). An exact \(t\ne0\) could not coexist with the exact \(t=0\) witness: both would be integral and their monic quadratic divisor would reduce to a divisor of the degree-one gcd. Thus the real inlet guard excludes the entire quadratic scale branch.

At all **480** ordinary residue conjugates, one projected \(y\)-polynomial has unit degree-12 leader and their gcd is linear. This makes \(y\) integral with the checked residue. In all cases \(K\) has a unit quartic leader. On 372 of the conjugates, the original three \(t\)-conditions have constant gcd, excluding them immediately. On the remaining 108 the original residue \(t\)-gcd is linear. The slope and both raw-pair coordinates are recovered with actual unit denominators. The replay checks the undivided raw marker and the original clean10 compatibility, then reconstructs the quadratic for the two further clean clocks from the four earlier ones. On all 108 the exact same original clean11 determinant construction as in the midpoint proof has constant gcd with that quadratic. It requires integrality of the clocks, not integrality of any unknown tap. The contradiction excludes the final ordinary cases.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
