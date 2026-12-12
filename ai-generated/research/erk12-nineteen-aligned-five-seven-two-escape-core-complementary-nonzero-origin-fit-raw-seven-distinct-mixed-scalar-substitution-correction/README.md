# Corrected scalar substitution in the distinct mixed raw-seventh census

**Correction, same theorem and same scope.** The [historical distinct mixed packet](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-origin-fit-raw-seven-distinct-mixed-exit/README.md) correctly computes the exact guarded scale projection, lifts its exceptional factors, and recovers the unique ordinary clean and raw clock residues. Its four scalar calculations for the remaining ordinary factors had an extraction error. The corrected full replay excludes all 97 ordinary degrees again, so the original stated \(\lambda=0\) exclusion is restored. No additional chronology, coefficient domain, or unrestricted RK stage bound is asserted. The historical packet is kept byte-for-byte unchanged.

In the historical §4 replay the expression \(\texttt{at}(w,2,a_0,b_0)[0]\) preserves the third indeterminate \(b\) as the output axis: it returns the coefficient of \(b^0\), not the value after substituting \(b=b_0\). Multiplying all nonconstant coefficients by the appropriate powers inside that helper did not change the meaning of the coefficient selected by \([0]\). Thus all four residue values used for \(\alpha,h_n,e_n,q_n\) in that section were wrong.

This correction evaluates each polynomial by the explicit scalar map
\[
    \sum_{i,j,\ell} c_{ij\ell} t^i a^j b^\ell
       \ \longmapsto\ \sum_{i,j,\ell}\overline c_{ij\ell}\,t_0^i a_0^j b_0^\ell .
\]
It checks this against separate Horner evaluation in \(b_0\) with coefficients first evaluated in \(t_0,a_0\). The old values are checked independently as the \(b\)-constant coefficients in that Horner array. The corrected values also agree with using the historical helper with the unused fourth variable as output axis, so no active clock remains an output indeterminate. The four actual scalar evaluations differ from their constant coefficients in all 97 ordinary residue degrees (38 and 59). The checks include the original \(q(2)=4-2e+h\) and raw \(V_b=f(b)-4(b-1)q(b)/q(2)\) identities, and all required denominators remain units. Thus the reconstructed physical cubic is the one actually earned by the two original slope equations; the subsequent distinct clean-root guard, reflected pair constraint and all four ordinary hull minors are checked with that corrected cubic. Their joint gcd stays constant at every ordinary place.

No projection, exceptional-factor lift, or chronology in the earlier written proof is changed. The replay validates the hash of the old exact source and replaces the faulty scalar calculation only in its in-memory execution. This includes all the original exact checks, not just a new spot check on the four numbers.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
