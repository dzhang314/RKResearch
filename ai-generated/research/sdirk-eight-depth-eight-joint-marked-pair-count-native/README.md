# Fifty-four joint opening pairs at an attained middle placement

Fix a nonzero diagonal \(g\) in a characteristic-zero field. For each middle placement \(m=3,4,5\), the common finite solutions \((x,y)\) to the two [original marked equations](../sdirk-eight-depth-eight-three-polarized-marked-gates-native/README.md) form an explicit finite set of **at most 54 ordered pairs**. Both the joint count and its physical application are now Lean theorems. This is not the product of separate root-count estimates.

For a lower-triangular order-eight tableau with at most ten stages, common diagonal \(g\), and no nine-edge path to an individually nonzero weight, there is one physical eight-edge spine whose left and right openings belong to this set at **every attained** middle placement. Here \(x=(c_1-g)/g,\ y=(1-g-c_7)/g\) use the clocks at the indicated spine levels. Neither a nine-edge path nor a layout whose attainable interval misses the middle levels is constrained by this result. The set consists of necessary scalar solutions, not necessarily tableaux. No diagonal, central-clock pairing, or stage count is eliminated here.

## How the multiplicity is paid

The [fixed-diagonal projection](../sdirk-eight-depth-eight-marked-projection-sections-native/README.md) supplies the nonzero padded determinant \(P(X)\), of degree at most 54. At \(x\), let \(S\) be the distinct values of \(y\) satisfying both original equations. The earlier opposing cubic bounds \(|S|\) by three, so these values can be extended to twelve distinct field elements. Use all twelve as evaluation nodes of a constant Vandermonde matrix \(V\). It is invertible, independently of the physical clocks and of the two specialized degrees.

Write \(A(X)\) for the original padded Sylvester matrix. In \(A(x)\), a column shifted by \(j\) evaluates at \(y\) to \(y^j\) times its input polynomial's value. Thus for \(y\in S\) the whole corresponding row of \(V A(x)\) is zero. Every entry in that polynomial row of \(V A(X)\) is divisible by \(X-x\). Factor out one such factor for each distinct \(y\); multiplication by the constant unit \(\det V\) does not affect divisibility. Therefore \((X-x)^{|S|}\mid P(X)\). Summing over the first-coordinate roots now uses the **single** root multiset of \(P\), giving the joint bound. The proof does not assume transversality, simple roots, equal input degrees after specialization, or noncancellation at infinity.

## Replay

~~~
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -B replay.py run --repo "$REPO" --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$NEW_EMPTY_DIR" >actual.txt
cmp actual.txt native-exact.txt
~~~
The independent standard-library check constructs 120 integer polynomial matrices of sizes including the actual 12, evaluates literal padded determinants by fraction-free elimination, reconstructs their coefficients by exact Newton interpolation with the determinant degree bound, and tests the root multiplicities at both designated fibres. It includes simultaneous degree drops and identically singular controls. The characteristic-zero theorem itself is checked by the Lean kernel, with no arithmetic input from these fixtures.
