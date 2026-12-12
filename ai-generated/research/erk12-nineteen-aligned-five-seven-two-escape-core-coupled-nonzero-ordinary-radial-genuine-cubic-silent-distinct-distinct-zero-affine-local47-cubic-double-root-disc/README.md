# Double-factor exclusion of the \((37,11)\) zero-affine residue disc

**Theorem.** In the same paid zero-affine regular nineteen-stage chart as the [cubic-centre proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-cubic-centre-disc/README.md), no actual point has \(t\equiv37,\ r\equiv11\) at one place over 47. The argument includes ramified extensions and does not assume two exact lifting roots are distinct. It is separate from all simple \(r\)-factors. It does not change the unrestricted real ERK12 interval **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the cubic place \(a\equiv37\), the monic exact common gcd \(G\) of \(F(a,r)\) and the twelve entries of \(M(a,r)\), and the same common integer matrix as in the parent. Actual points in the paid chart have rank **exactly two** by that proof and the original rank projection. The unit \(r\)-leader of \(F(a,r)\) also gives integrality of the roots of its monic divisor \(G\).

This time \(r-11\) has multiplicity exactly two in \(\overline G\). Indeed, in a valued algebraic closure the monic polynomial \(G\) splits into linear factors with integral roots, so reduction gives exactly two factors whose root reduces to \(11\), counted with multiplicity. Write their product as \(Q_b(r)\). Even if both roots are the same, this monic quadratic divides both \(F(a,r)\) and all entries of \(M(a,r)\) in characteristic zero. Their quotients by \(Q_b\) are integral by monic division, and reduce to division by \((r-11)^2\). This uses all the factors of the exact monic gcd, not Hensel lifting of an assumed simple root of \(\overline G\).

Consider an actual point with the nominated residues, placing it and these roots in a common valued algebraic closure of \(\mathbb Q_{47}\). The exact polynomial identity
\[
 0=F(t,r)=F(a,r)+(t-a)\widetilde F_t(t,a,r)
\]
has \(\widetilde F_t\) a unit throughout the disc, since it reduces to \(F_t(37,11)=31\). Apply the same divided difference in \(t\) to \(M\), without dividing by the possible zero \(Q_b(r)\) at the actual point. This gives
\[
 M(t,r)=Q_b(r)\left[
 \left(M(a,\cdot)/Q_b\right)(r)
 -\left(F(a,\cdot)/Q_b\right)(r)\,
                 \frac{\widetilde M_t(t,a,r)}{\widetilde F_t(t,a,r)}
 \right].
\]
The quotients in brackets are **polynomial** quotients. The replay computes them at \(r=11\bmod47\) by monic division, checks the reduced \(F\)-quotient is 27, and checks the four maximal minors of the bracket multiplied by \(F_t\bmod47\) are \(23,4,37,28\). Thus the bracket always has rank three on this residue disc. If \(Q_b(r)\ne0\) the matrix has rank three, while if \(Q_b(r)=0\) it is zero. Both contradict rank two.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
