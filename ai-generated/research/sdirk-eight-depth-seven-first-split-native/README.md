# At depth seven the first interior height must split

Let a lower triangular tableau over a characteristic-zero field have at most ten stages, a common nonzero diagonal, and ordinary order eight. If no eight-edge dependency path ends at a nonzero individual output weight, the first true forward height contains two stages with **distinct actual clocks**. Exactly one further interior height, among 2, 3, 4, 5, 6, also consists of two stages with distinct clocks; all remaining levels from 0 through 7 are singletons. This is necessary, not an existence result or a complete native exclusion of depth seven. No individual support, positivity or reflected-tableau assumption appears.

The previously proved [five-singleton obstruction](../sdirk-eight-five-singleton-degree-forty-two-exclusion-native/README.md) had already reduced a singleton first height to the two doubled sets {4,5} and {4,6}. The goal now is to turn each into an admissible five-singleton cover, without treating relabeled heights as actual longest path lengths. Two new signed clock laws supply the missing edges.

1. Write M=(A−gI)ᵀ, H=diag(1−g−c), and z=b. These are literal operators on the original weights. At a terminal singleton and a sole penultimate singleton, the [actual unnormalized signed cubic](../sdirk-eight-unnormalized-signed-cubic-native/README.md) gives hᵢ=2h₆ for each height-five stage i with a nonzero tap into height six. Indeed its cubic residual is the physical tap times h₆b₆(2h₆−hᵢ), and h₆b₆≠0 by original D₁. Thus two distinct-clock height-five stages cannot both feed the height-six singleton. Raise the nonfeeding one from label five to six. No edge or weight changes, including skipped edges. This reduces {4,5} to a fixed {4,6} cover.
2. In such a {4,6} cover, call the original terminal z₀, the two height-six stages u,v, and the height-five singleton k. Both u and v feed the terminal alone. Their individual weights and shifts are nonzero and their physical clocks are distinct, including after retiming: two equal clocks would make a genuine Volterra eigenvector invisible to all original clock probes. Some tap from k into u or v is nonzero because a true seven-edge live path crosses every level of the fixed cover.
3. To determine the clocks of stages feeding k, four original signed coordinates suffice. Put T=(M²b)ₖ and Q=(MH²b)ₖ. The signed cubic gives 2Q=hₖT. If T=0, both T and Q vanish; the two-by-two weighted Vandermonde in hᵤ,hᵥ would force both taps from k to vanish. Thus T≠0, even if bₖ=0 or hₖ=0. The four graded rows b, Hb, (H−hᵤI)Hb, M²b have triangular nonzero evaluations at z₀,u,v,k. The transpose Volterra operator YD−DY−D² (Y=I−diag(c), D=Aᵀ) preserves these pivots with diagonal −g² and sends the four rows into the original grade-three annihilator. Its dimension is at most four, so these coordinates determine every member.
4. The genuine signed quartic 2MH M²b−M²H Mb−HM³b belongs to that annihilator by ordinary order eight. Its three strict hops make every term zero at those four nodes, hence it is globally zero. On any height-four row i with edge e into k the residual is e((2hₖ−hᵢ)T−Q). Therefore 2hᵢ=3hₖ. The physical weight at i is irrelevant. Distinct-clock height-four stages cannot both feed k. Raise the nonfeeding one from four to five; the original degree-42 five-singleton obstruction now applies using the original unchanged first and second height data.

This proof uses a real graph path, not a noncancellation assumption for a sum of paths. The numerical witnesses and original-field polynomial certificate needed by the five-singleton obstruction are inherited through its native theorem; no new elimination or modular lift occurs here.

## Replay

Work in this packet in a merged checkout:
```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B replay.py plan | diff -u closure.txt -
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```
The native replay rebuilds the complete project source closure starting with no RK project objects. The sole grandfathered diagnostic is the exact upstream GradedProducts simp deprecation already present in the five-singleton replay; all new sources and the independent public consumer are warning-free. The Python control builds genuine small triangular matrices with the original row-sum clocks and checks the two-donor determinant and the quartic dot-products, including zero-weight carrier/receiver, absent-tap and zero-carrier-shift examples. It separately checks original edges survive both relabelings in 800 graphs. These fixtures are not asserted to be order-eight tableaux; the mathematical conclusion follows from native HasOrder.
