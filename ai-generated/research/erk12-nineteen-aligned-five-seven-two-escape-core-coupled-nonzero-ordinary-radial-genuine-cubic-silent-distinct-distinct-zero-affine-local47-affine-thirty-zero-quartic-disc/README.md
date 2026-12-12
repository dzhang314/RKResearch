# The existing quartic also excludes the affine \((30,0)\) disc

**Theorem.** In the same paid real nineteen-stage regular zero-affine \(F\) chart as the [exact resultant proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), with the genuine whole-middle identity and its original guards, there is no true point with **both \(t,r\) integral** and reducing to \((30,0)\) at a place over 47. The evaluated \(r\)-leader of \(F\) vanishes at this residue, so the assertion is only about the integral \(r\) subchart. It is not the projective \((\bar t,\overline{1/r})=(30,0)\) case. The unrestricted real ERK12 interval remains **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the same primitive integer \(F\) and common primitive \(4\times3\) matrix \(M\) as in the [fourth-order proof at \(t=5\)](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc/README.md). A true paid point has \(F=0\) and \(M\) of rank exactly two. In particular removing the earlier common polynomial factor is allowed for the same reason as in the exact resultant proof; no new division at the changed residue is assumed.

### The characteristic-zero identities do not depend on the chosen place

Let \(a\) denote the abstract root of
\[
                    5808T^4-4224T^3+960T^2-72T+1 .
\]
The earlier proof computed the exact coefficients of \(\tau(R)=a+c_1R+\cdots+c_4R^4\) in \(\mathbb Q(a)\). In that field, independently of specialization,
\[
       F(\tau(R),R)\equiv0\pmod{R^5},\qquad
       M(\tau(R),R)\equiv R^4 M_4\pmod{R^5}.
\]
Use those same identities at the place where \(a\) reduces to \(30\). The quartic has a simple root there, with derivative residue 11. The original \(F_t(a,0)\) is a unit, reducing to 31. The recurrence in the earlier proof therefore also proves integrality of all four \(c_i\) at this place. Computing the same recurrence in residue gives \(c_i\) reducing successively to \(16,16,0,45\). At this place the fourth coefficient matrix reduces to
\[
  \overline{M_4}=
   \begin{pmatrix}
   4&30&39\\45&39&21\\9&28&38\\15&23&15
   \end{pmatrix}.
\]
Its maximal minors are \(24,14,13,5\) in increasing row-triple order. The replay checks these new reductions from the primitive polynomials and the exact pinned older jet; it does not infer exact lower-order vanishing from reduced coefficients.

### Apply the same finite divided difference

Put the actual point and the chosen simple lift of \(a\) in a common valued extension. The exact polynomial divided difference in \(t\) has unit value at \((t,\tau(r),r)\), reducing to 31. Since \(F(t,r)=0\), the exact fifth-order identity puts \(t-\tau(r)\) in \(r^5\) times the valuation ring. The polynomial divided differences for the integral entries of \(M\) then put \(M(t,r)-M(\tau(r),r)\) in \(r^5\) times the integral matrix ring. This applies with any ramification index; it only uses the positivity of \(v(r)\) for a nonzero \(r\) in this affine disc. Divide by \(r^4\) to obtain the full-rank matrix above, contradicting genuine rank two. If \(r=0\), the same unit divided difference forces \(t=a\), and \(M(a,0)=0\) is also incompatible with rank two.

The zero evaluated \(r\)-leader is not used to earn \(r\)-integrality, nor does the new rank argument cover nonintegral \(r\) at \(t\equiv30\). The earlier projective calculation and this theorem concern different points.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    timeout 120s python -B replay.py | diff -u replay.expected.txt -
