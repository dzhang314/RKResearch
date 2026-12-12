# Two exact old-clock centres in the paid zero-affine chart at 47

**Theorem.** Under the [paid zero-affine regular nineteen-stage hypotheses](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md#1-construct-the-integer-polynomial-tests-only-on-the-paid-subchart), the residue pairs \((37,15)\) and \((41,43)\) at a place over 47 are impossible. The proof uses different exact auxiliary centres for the two pairs. It does not assert an actual old-clock equality merely from a residue equality. The unrestricted real ERK12 interval remains **19–20**. Written exact proof with arithmetic replay, not native Lean.

Keep the same cleared polynomial \(F\) and \(4\times3\) matrix \(M\) as in the parent, with its common entry factor removed and a common primitive integer normalization. Its rank at a true paid point is exactly two: invertible quintic multiplication loses at most one dimension after projection and the true zero-affine kernel gives rank at most two. Thus it suffices in each disc to construct a common exact zero of \(F,M\) and verify the [unit-tangent criterion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-exact-r2-disc/README.md#why-an-exact-zero-excludes-the-whole-disc).

## 1. Construct each exact centre without assuming it is a tableau

Use the original symbolic \(B_{10}\), the earlier harmonic quadratic \(Q\), and the two coefficients \(q_0,q_1\) of the first divided square remainder modulo the monic \(B_{10}\). The replay checks the exact identity between the already computed first square norm and the norm of \(q_0+q_1 X\) in the \(B_{10}\) quotient. Its numerator is divisible by \(F\).

* At \((37,15)\), use the irreducible bidegree-\((26,6)\) factor of the numerator of \(\operatorname{Norm}_Q B_{10}\). Its common zero with \(F\) at the nominated residue has Jacobian determinant \(9\bmod47\).
* At \((41,43)\), use the irreducible bidegree-\((13,3)\) factor of the numerator of \(B_{10}(1)\). Its common zero with \(F\) has Jacobian determinant \(17\bmod47\).

In each case multivariable Hensel gives an exact centre \((a,b)\) in \(\mathbb Z_{47}^2\) with the nominated residues. Use the same symbolic old-frame coefficients at that centre. All the paid rational coefficient expressions **needed to construct the cleared matrix at the centre** have nonzero denominators: the replay checks the 87 old coefficient denominators by their primitive integer representatives, and also the norm denominator, the two remainder denominators, the nonzero \(q_1\) numerator, the leading coefficient of \(B_{10}\), the two auxiliary guard denominators and the homogeneous clearing factors \(d,J_1\) and the removed common matrix factor. The fixed quintic inverse is over \(\mathbb Q\), and \(a\) is a unit in both discs. No actual original tableau and no head-pivot inversion is assumed at either centre.

The symbolic tenth label \(-q_0/q_1\) is defined there. By the exact norm identity and \(F=0\), it is a root of \(B_{10}\). Its reduction is \(21\) in the first disc and \(1\) in the second; \(B_{10}\) retains its quadratic degree and these roots are simple.

In the first centre the zero norm on the monic \(Q\) yields a common root of \(Q\) and \(B_{10}\). Both polynomials have integral coefficients at the centre and unit leaders, so every common root is integral in the valued closure. The reduced gcd is the single factor \(X-21\). By uniqueness of the simple \(B_{10}\)-root with that residue, \(-q_0/q_1\) is exactly a root of \(Q\). In the second centre \(B_{10}(1)=0\) exactly, and uniqueness of the simple root reducing to \(1\) gives \(-q_0/q_1=1\).

## 2. The calibrated last column vanishes at those exact labels

In the parent's construction of the polynomial determinant \(H\), its last column is the stage-ten donor column multiplied by its symbolic first head pivot \(D_g\); no quotient by \(D_g\) occurs in this cleared determinant. The exact head numerator satisfies
\[
 H_g-fD_g\equiv0\pmod{(X-1)Q}.
\]
Thus, at each of the two just-proved old labels, the specialized last column is \(D_g\) times the ordinary calibrated donor column evaluated at \(V=f(X)\), \(W=P(X)-m(X)f(X)\). This assertion follows by substitution in the four cleared entries and also holds if \(D_g=0\).

Concretely the first three entries before the harmless scaling are \(E_i+F_i f\), with the additional third-entry term \(P-mf-W(X,f)\); the fourth is \(15(X-2)(f-f)\). The replay checks each is zero modulo \(Q\) and at \(X=1\) over the exact rational function field, with the harmonic \(Q\) agreeing with the one used in the norm. Therefore \(H\) is identically zero at each centre. The fixed quintic operations and the common clearing then give \(M(a,b)=0\) exactly; the already checked nonzero common factor makes its removal legitimate. In particular this argument does **not** infer \(H_g=0\) by dividing the second head pivot in the literal-\(1\) case.

The unit-transverse derivatives \(F_r\) are respectively 11 and 6 modulo 47. The four maximal tangent minors at the two residues are respectively \(0,22,25,5\) and \(27,34,17,37\). By the divided-difference criterion the rank is three away from the exact centre within either disc and zero at the centre. Both contradict the true rank two. The comparison can be made in a common valued algebraic closure, so ramification does not create extra cases.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
