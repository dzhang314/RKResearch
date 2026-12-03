# Two genuine five-operation flags on one depth-eight spine

Let \(A,b\) have rooted-tree order eight over a characteristic-zero field. Suppose \(A\) is lower triangular with common nonzero diagonal \(g\), the tableau has at most ten stages, and there is no strict nine-edge path to an individual nonzero weight. The theorem `physical_trilinears` supplies an actual eight-edge spine with **two homogeneous determinant equations at each attained placement 3 or 5** of its additional stage. Both orientations refer to the same spine, the same measured clocks, and the same unnormalized physical weights.

The more general `actual_flags` gives the two flags for every attained placement \(m=3,4,5\). In an honest height profile, take any singleton cut \(k\ne m\), any set of earlier singleton clock marks and any set of later singleton clock marks. Advancing the true grade-two input feature or retreating the signed output feature leaves a five-operation interval. At the cut, any column/row straddling it overlaps on at most the singleton stage. Its four evaluations therefore have zero determinant. This works for all feasible cuts of each five-operation interval, including a vanishing feature or skipping edges.

For the explicit trilinears, orient a side starting at label 3. Its first available singleton is \(a=4\) in the short shape or \(a=3\) in the long shape. Cut at the other singleton, \(5\) or \(4\), respectively. The early mark occupies slot \(a-3\); the two late marks occupy slots 2 and 3. At original placement 3 the ordinary direction is short; at original placement 5 the signed direction is short. The latter begins with the original row of weights. Theorems `marks3` and `marks5` derive the reflected equations using \(I-C\), reversal of the word and the exact sign for each marked word, without division by a weight.

In original orientation let \(D\) be the two-ended two-hop read, \(P\) its first uncentered insertion and \(Q\) its last. The earlier [native clock equations](../sdirk-eight-depth-eight-three-polarized-marked-gates-native/README.md) give \(P=c_a D\) and \(Q=c_b D\). After reflection the first numerator is \(D-Q=(1-c_b)D\). In either direction the homogeneous flag equals \(D\) times the actual flag, including when \(D=P=Q=0\). No assumption about the two clocks at the doubled height is used. No rooted word exceeds the order-eight budget.

This packet proves the physical and scalar identities natively; it does not itself eliminate opening ratios. The [separate original integer proof](../sdirk-eight-depth-eight-short-head-direct-trilinears/README.md) excludes short ratios 1 and 2. Neither an exclusion for the opposite end nor a nine-edge assertion follows here.

## Replay

~~~
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -B replay.py run --repo "$REPO" --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$NEW_EMPTY_DIR" > actual.txt
cmp actual.txt native-exact.txt
~~~
The independent checks multiply actual matrices in both directions, enumerate the five-slot clock masks across attainable singleton cuts, and integrate ordinary monomial coefficients over the rationals to check the reflected model and its degree-two head. They are controls on the formulas, not assumptions of the Lean theorem.
