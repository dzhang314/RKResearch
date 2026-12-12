# Exact exclusion of the \((3,2)\) zero-affine residue disc at 47

**Theorem.** In the [paid zero-affine regular nineteen-stage chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md#1-construct-the-integer-polynomial-tests-only-on-the-paid-subchart), no actual real point can have \(t\equiv3,\ r\equiv2\) in the same place over 47. The entire disc is excluded, including ramified algebraic extensions. This does not exclude other residues or settle the regular \(F\) curve. The unrestricted real ERK12 interval remains **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the primitive integer \(F\) and the \(4\times3\) cleared matrix \(M\) with the common entry factor removed and one common primitive integer normalization. An actual point has \(F(t,r)=0\) and \(M(t,r)\) of rank **exactly two**. The lower rank inequality is already earned in the parent: multiplication by the actual \(L\) is invertible in the fixed quintic algebra, and deleting the constant coefficient can lose at most one of the three independent directions. The zero-affine kernel gives rank at most two. We do not infer either inequality from any reduced minor. The parent also proves \(t\) integral, and the evaluated \(r\)-leader of \(F\) here is \(29\bmod47\), so \(r\) is integral in this residue chart.

## Why an exact zero excludes the whole disc

Suppose a centre \((a,b)\) in a valued field has \(F(a,b)=0\), \(M(a,b)=0\), with \(F_r(a,b)\) a unit. Assume also that the reduction of \(M_t-(F_t/F_r)M_r\) at the centre has rank three. For any point \((t,r)\) with the same residues and \(F(t,r)=0\), polynomial divided differences give
\[
 0=F(t,r)-F(a,b)=(t-a)\,\widetilde F_t+(r-b)\,\widetilde F_r .
\]
These quotients are polynomials, including at a coincident coordinate; their reductions are the corresponding partial derivatives at the common residue. In particular \(\widetilde F_r\) is a unit in every extension under consideration. The same identity entrywise for \(M\) therefore gives
\[
 M(t,r)=(t-a)\left(
    \widetilde M_t-\frac{\widetilde F_t}{\widetilde F_r}\,\widetilde M_r
              \right).
\]
The matrix in parentheses reduces to the rank-three tangent matrix. A nonzero reduced \(3\times3\) minor is a unit throughout the disc. If \(t\ne a\), its scalar multiple certifies that \(M(t,r)\) has rank three. If \(t=a\), the first identity forces \(r=b\) and \(M(t,r)\) has rank zero. Neither possibility has rank two. No convergence, restriction on ramification, or division by \(t-a\) is needed.

## This exact centre

The replay evaluates the already cleared polynomial matrix, after removal of its common factor, at the rational point
\[
 (a,b)=\left(\frac7{300},\,2\right).
\]
It gives \(F(a,b)=0\) and zero for all twelve entries of \(M(a,b)\) **over \(\mathbb Q\)**. We do not specialize any original tableau denominator at this point or assert that it is an admissible tableau. The centre reduces to \((3,2)\); modulo 47 the partials are \(F_t=30,\ F_r=5\) and the four tangent maximal minors, in increasing row-triple order, are \(21,28,5,3\). Thus the exact-centre argument applies to every actual point of the stated disc.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
