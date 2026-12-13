# Bounded F131 gate for the two forward norms

**Status: source-only; not executed.** This kernel implements the two exact polynomials defined and proved in the [two-mask norm design](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-early-proper-two-mask-norm-design/README.md), not guessed modular substitutes. That theorem pays the actual explicit row, both genuine moments, the \(H^{10}\) cancellation and exact degree-120 leaders. Its literal geometric scope is the hidden-cubic, \(f_5=3,\ \dim U=0\) zero-\(\xi\)-pool double at rank tuple \((12,14,15,16,18,19,20)\), with the weighted literal origin and two proper cleans, \(\Lambda\ne0\), and the first proper clean physically before **both** pole raws. The surviving named placement is the last-proper straddle. No overall DIRK14 bound or other placement is tested.

The sole invocation is
\[
                 \texttt{bash replay.sh REPO\_ROOT}.
\]
It verifies its own file hashes and all three pinned manifests and payloads, and uses one standard-library Python process with a 20-second cap. The first 121 allowable ground residues are interpolation points; the next four are independent held-out points. Allowable here means only \(H(Z)\ne0\) for evaluating the *formula* at that point, not a rejection of possible solutions specializing to a zero of \(H\). The degree-six \(H\) has at most six zeros, so all 125 values exist in \(\mathbb F_{131}\) without extending the field. Each evaluates the two size-15 determinants representing all unordered pairs of six eigenvalue indices; repeated eigenvalues remain included. No other prime, extension field, role filter, or guard division is part of the source.

The primary values use scalar synthetic division for \(Q\), entrywise wedge-minor matrices, matrix synthetic division for the complementary quartic, direct powers in the integral, and pivoted row elimination for determinants. At each held-out parameter, the independent construction uses coefficient divided differences (and the full numerator multiply-back) for \(Q\), literal wedge actions on columns, the expansion
\[
     \frac1{1-S/X+T/X^2}=\sum_{n\ge0}h_n X^{-n},\qquad
     h_0=1,\ h_1=S,\ h_n=Sh_{n-1}-Th_{n-2}
\]
for the quartic quotient, Horner integration weights, and the Newton trace identities through dimension 15 for determinants. All integers divided by are units at 131. These four paired values are compared with evaluation of the interpolated polynomials, not used during interpolation. The two leaders are checked against the exact formula \(\ell^{10}/(j+5)^{15}\), all 121 fit values are evaluated back, and the earned nonzero constant check is included. No arithmetic at an omitted \(H\)-zero is presumed; the interpolation gives the full coefficient arrays, including their evaluations anywhere.

The receipt contains the complete coefficient arrays, the exact size and paired value checks with a digest tying all 125 evaluated rows, and the full monic \(\mathbb F_{131}\) gcd with verified polynomial divisibility and a multiplied-back Bezout identity. Because the characteristic-zero leaders are units, a gcd of one would prove absence of any characteristic-zero common root and exclude the named placement under its exact premises. A nontrivial gcd is left whole; it is not erased if it happens to reduce to any guard factor or contain multiplicities. A failure of an ingress check or timeout is a diagnostic, not mathematical evidence. This packet does not report an outcome.
