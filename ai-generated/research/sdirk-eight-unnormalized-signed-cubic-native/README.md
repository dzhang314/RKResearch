# True signed cubic and terminal geometry at width ten

For ordinary order eight, at most ten stages, a lower triangular tableau over a characteristic-zero field and a common nonzero diagonal, the original unnormalized output column satisfies a global signed cubic. Put
```
M = (A−gI)ᵀ,     Y = I−diag(c),     H = Y−gI,     z = b.
```
Then Mz = Hz and **2M H²z = M²Hz + H M Hz**. No sign, nonzero individual-weight, distinct-clock, graph-depth or other tableau-order assumption is made. In particular this is not an application of order to a tableau obtained by dividing by the output weights.

The original strict graph has one sink, of clock 1−g and nonzero weight. Every stage j whose only strict receiver is this sink has nonzero individual weight and shifted clock hⱼ=1−g−cⱼ. Two different such stages always have different clocks. With D=Aᵀ and d=2DYz−Y²z, each such j gives a second global vector identity
```
g² H d = (g²+2g hⱼ−hⱼ²) M d .
```
The final and penultimate chronological rows always form a sink and sole-neighbor pair, so the cubic result has no implicit existence condition. If a pair of different sole-neighbors is given, both identities hold with the actual weight at each position.

## Why the two local reads suffice

The literal signed words are paired with every affordable **original** normalized tree, not merely with clock monomials. The original grade-six, five, four, three tree-space dimension lower bounds give annihilator dimensions 0, ≤1, ≤2, ≤4. The degree-two defect d annihilates the grade-five space. Md and the cubic residual annihilate the grade-four space. At the true sink t and its sole-neighbor j the columns d,Md have invertible triangular readout: dₜ=g²bₜ, (Md)ₜ=0 and (Md)ⱼ=Aₜⱼg²bₜ. Both claimed residuals vanish at those same two original rows, and so vanish everywhere.

Why the terminal reads are physical: tight ordinary Volterra descent shows that a Volterra eigenvector killed by all original weighted clock probes is zero. A sink coordinate is an eigenvector, so its weight is live; ordinary D₁ fixes its clock. Two sinks would yield an invisible eigenvector. Similarly, for sole-neighbors i,j with equal clocks, D₁ gives bⱼAₜᵢ=bᵢAₜⱼ using only the nonzero sink weight. Consequently bⱼeᵢ−bᵢeⱼ is both a Volterra eigenvector and invisible. This proves distinctness without any transposed-tableau order claim.

## Replay

From this packet in a merged checkout:
```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```
The Python control builds literal chronological matrices and reconstructs their actual row-sum clocks. Its fixtures test signed terminal identities and silent receiver cases, not full order. The unconditional statements above are Lean theorems on the original reviewed HasOrder. This packet does not exclude any remaining full height layout on its own.
