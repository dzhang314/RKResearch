# Native non-loss of the depth-eight accelerated profiles

Let A be lower triangular with one common nonzero diagonal g over a characteristic-zero field. Suppose its ordinary rooted-tree order is at least eight, there are at most ten original stages, and no increasing nine-edge dependency path ends at a nonzero output weight. Then for every admissible height-eight cover D and every trial scalar t:

* an active original coordinate at a level at most 3 has U(t) nonzero;
* an active original coordinate at a level at least 5 has W(t) nonzero.

Here U is the ordinary degree-two accelerated input and W is the signed accelerated output built from the **original b**, as in [the preceding physical proof](../sdirk-eight-depth-eight-six-mark-cleared-loss-native/README.md). The two trials can of course be chosen independently. The universal statement is not restricted to the physical opening value. For the actual opening, if the first three levels in a direction are singleton, its acceleration has already been shown to vanish on them. It is therefore nonzero at a physical row of its third level, i.e. at level 3 for the forward and 5 for the signed direction in the fixed ordinary labeling. In a central doubled-level-4 placement both of these are the actual singleton spine coordinates. At a doubled frontier only existence of a live member is asserted.

This proof does not assume all output weights are nonzero. It does not forbid cancellation between the two paths through a doubled level, exclude the central layout, or address the nine-edge layout. The previously established source-level sharp real stage count is unchanged.

## Original arithmetic and its link to the stages

Take a putative loss on either side. The preceding native theorem gives T5=0 and two third-degree homogeneous relations S(T)=R(T)=0 for the five true tall readings T1 through T5. Let x=t/g. The five grade-correct word calculations in this packet identify 80640 Tj with g³Wj(g,x), j=1,…,5; the rescaling proves the same three vanishings for the Wj. The following are literal primitive integer polynomials:
~~~
L = W5/2
P = (W1 W4² − 2 W2 W3 W4 + W3³)/28672
Q = (−W3 W4² + 2g W3²W4 + 2g²W3³ − 3g²W2 W3 W4 − 4g W2 W4²)/28672 .
~~~
Their bidegrees in (g,x) are (7,3), (13,9), (15,9). For each of P,Q an **unlocalized** integer identity U L + V P = rP, respectively U L + V Q = rQ, has U of x-degree at most eight, V of x-degree at most two, and a univariate right-hand side. Each combined row of the product is verified as an integer polynomial in g before evaluating either variable. Finally the kernel verifies
~~~
a(g) rP(g) + b(g) rQ(g) = M g^12
~~~
for a nonzero positive integer M. The multiplier degrees are 71 and 62, with M having 1,728 bits. Thus L,P,Q have no common zero with g nonzero in any characteristic-zero field. The proof divides by no specialized leading coefficient, determinant, clock difference, physical output weight, or reading.

For identification, rP and rQ are nonzero constant rational multiples of the full padded resultants in x. Their degrees are 75 and 84; their primitive gcd is exactly g^12. The certificate needs only the three integer identities, so even a drop of either original x-degree at a special g is harmless. The CPU-independent written arithmetic is distinct from the physical implication; here **both** are also checked inside the end-to-end native theorem.

## Replay

From this packet, with S the canonical ai-generated/lean/RKCert/ReviewedNative directory:
~~~
python3 -B arithmetic.py | cmp - arithmetic-exact.txt
python3 -B generate.py --check "$S" | cmp - generation-exact.txt
python3 -B direct.py --sources "$S" | cmp - direct-exact.txt
python3 -B replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -B replay.py run --repo "$REPO" --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$NEW_EMPTY_DIR" > actual.txt
cmp actual.txt native-exact.txt
~~~
The builder uses python-flint, and the independent direct reconstruction uses SymPy, literal rooted-word recursions, integer convolution and fraction-free determinants. That independent route checks 103 and 109 diagonal evaluations of the **fixed** original Sylvester matrices, covering their degree bounds, and parses the actual frozen Lean integer vectors. In particular none of the tested rational points is assumed to be the physical g. The source manifest includes the parent packet and each new proof source. No prebuilt project artifact is a premise of the replay; the bounded first-check receipt records per-module size and runtime. The known inherited warning and tactic hint are recorded in native-exact; all new modules and the separate 13-theorem consumer are warning-free and use only standard axioms.
