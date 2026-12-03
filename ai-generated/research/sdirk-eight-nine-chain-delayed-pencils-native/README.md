# Exact three-hop coupling and both delayed-site pencils on a genuine nine-edge chain

Let a lower triangular Runge–Kutta tableau over a characteristic-zero field have ordinary order at least eight, at most ten stages and common diagonal \(g\ne0\). Assume **there is** a nine-edge strict walk ending at a nonzero individual weight. This packet does not reuse an extra-row cover from the mutually exclusive exact-depth-eight case. It formalizes the physical part of the [short delayed-head exclusion](../sdirk-eight-depth-nine-delayed-head-single-rank-pencil/README.md), not its special-ratio calculation or the conclusion that neither head is delayed.

The graph theorem identifies all ten nodes with their chronological indices \(0,\ldots,9\). The nine consecutive taps and \(b_9\) are nonzero. Skipping taps and silent interior output weights are permitted. The actual order equations give the original ordinary/signed opening shifts, both first and second clocks in each orientation, nonzero \(b_8\), and the supports of the genuine accelerated quadratic column \(H\) and row \(R\), without dividing by a starting weight.

In original chronology \(H\) starts at 3 and \(R\) ends at 6. With \(N=A-gI\), the paid scalar model in this homogeneous normalization satisfies
\[
 W(N^3)=R_6\,N_{65}N_{54}N_{43}\,H_3 .
\]
This equality requires neither head to be visible. The read vanishes **if and only if** \(R_6=0\) or \(H_3=0\): a sum of multiple paths cannot cancel at this particular read.

If \(H_3=0\), it starts at 4, the opposite genuine cubic signatures end at 6, and \(NH,N^2H,CNH\) start at 5 or later. Their \(3\times3\) determinant vanishes through exactly the two allowed singleton stages 5 and 6. If \(R_6=0\), exchange directions using the actual unnormalized \(b\) and reflected clock; the common sites are 3 and 4. Both implications and the vanishing equivalence hold on the same physical frame in `RKResearch.Certified.Graded.DepthNine.Frame.original_delayed_pencils`. The packet does not rule out depth nine or even one of the four head-visibility masks under HasOrder by itself.

The fresh consumer requests eight native endpoints. The independent integer controls evaluate both genuine heads and the full nine-edge matrix product in 360 fixtures and check both allowed rank cuts. All four masks occur; these graph/word fixtures need not satisfy full order eight.
~~~
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~
