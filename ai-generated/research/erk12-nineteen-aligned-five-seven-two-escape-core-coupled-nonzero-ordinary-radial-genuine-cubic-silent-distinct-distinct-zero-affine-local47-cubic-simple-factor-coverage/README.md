# Simple-factor coverage at both cubic coefficient places over 47

**Theorem.** In the [paid zero-affine regular nineteen-stage chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-centre-disc/README.md), the cubic common-zero construction excludes **37 geometric residue pairs** over 47 arising from the simple factors listed below. One of these, \((37,18)\), is already excluded in the parent, so there are **36 additional** pairs. This packet does not include the doubled \(r=11\) factor, the distinct \((37,15)\) chart, or arbitrary affine-quotient branches. The unrestricted real ERK12 interval remains **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the parent's exact cubic coefficient field, the monic degree-13 common gcd \(G(r)\) of \(F\) and all twelve normalized matrix entries in that field, and the paid fact that the true matrix has rank exactly two. The \(t\)-polynomial of the field modulo 47 factors into \(t+10\) and \(t^2+7t+38\), both simple. At an arbitrary root of either factor choose its simple lift \(a\) to an unramified extension of \(\mathbb Q_{47}\). This embeds the abstract cubic coefficient field in that extension, so the **same exact divisibility by \(G\)** is available in either case. The actual \(t\) reducing to the same root need not be \(a\) or belong to that field.

At both places the evaluated \(r\)-leader of \(F(a,r)\) is a unit and its degree stays 36. Hence \(G\), a monic divisor, has integral coefficients there: all roots of \(F\) are integral and the coefficients of \(G\) are their elementary symmetric functions with multiplicities. Reduction keeps the monic degree of \(G\) and preserves divisibility. The replay computes this reduction by lifting the abstract \(t\)-root to as many digits as the exact coefficient denominators require, working in the unramified quotient for the quadratic factor, not in \(\mathbb F_{47}\) alone.

The factor arithmetic verifies irreducibility by finite-field Frobenius and gcd tests and checks the products recover the complete reductions. The simple \(r\)-factor degrees and the counts of geometric pairs are:

| Residue polynomial for \(t\) | Simple degrees for \(r\) over its residue field | Geometric pairs |
|---|---|---:|
| \(t+10\) | \(1,2,3,5\) | 11 |
| \(t^2+7t+38\) | \(1,1,2,2,3,4\) | 26 |

For a factor of degree \(e\) over the \(t\)-residue field, each of the \(d\) roots of the degree-\(d\) \(t\)-factor has \(e\) distinct \(r\)-roots in the fixed algebraic closure of the residue field. Each simple \(r\)-root lifts by Hensel to a zero \(b\) of the **exact** \(G\), so \(F(a,b)=0\) and all twelve entries of \(M(a,b)\) are zero exactly. This does not infer characteristic-zero vanishing from a residue matrix. The one repeated linear \(r\)-factor at \(t=37\) is not used in this proof.

For each listed \(r\)-factor the replay checks in the actual residue field of that factor that \(F_r\ne0\) and a maximal minor of
\[
                      F_r M_t-F_t M_r
\]
is nonzero. The nonzero check in the field applies to every conjugate of that factor. The positive rank calculation ignores the repeated factor. At any characteristic-zero point in a covered disc, the divided-difference identity of the parent, in a common valued algebraic closure with the centre \((a,b)\), now gives rank three away from the exact centre and rank zero at it. The rank-three test for the displayed matrix is equivalent to the parent tangent test because \(F_r\) is a unit. Thus no point in a covered disc has the required rank two. No additional assumptions on ramification or coincidence of other clocks are imposed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
