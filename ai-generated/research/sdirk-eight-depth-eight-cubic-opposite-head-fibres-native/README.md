# Depth eight: a cubic with at most three opposite-end ratios

For any strict \(g\) in any characteristic-zero field \(K\), and any specified first ratio \(x\in K\), we construct an explicit set \(S_g(x)\subset K\) with at most three members. For a width-at-most-ten lower triangular ordinary order-eight tableau of common diagonal \(g\) and true depth eight, choose a full physical spine as in the [two-ended word theorem](../sdirk-eight-depth-eight-all-middle-two-ended-words-native/README.md). If the extra row admits **any** doubled placement at 3, 4 or 5, then its two actual spine ratios \(x=(c_{i_1}-g)/g,\ y=(1-g-c_{i_7})/g\) satisfy
\[
y\in S_g(x),\qquad x\in S_g(y).
\]
This is a finite fibre for **fixed** \(g,x\), not finiteness of the joint curve, a bound on the total number of diagonals, or a tableau count. A terminal-only interval need not satisfy it, and depth nine is not addressed. No leading coefficient, clock difference, or interior stage weight is assumed nonzero. The field may already be an algebraic closure, so the same upper bound applies there.

## A degree-nine exceptional determinant, handled without specializing the tableau

Let \(p_g(x)=(2g^2x^2(x-1),-2gx(2x-1)(x-2),(x-1)^2(x-2))^\top\), the coefficients of twice the normalized acceleration. For \(i,j\in\{0,1,2\}\) define the symmetric matrix
\[
B_{ij}(g)=10080\sum_{k=0}^3 {3\choose k}(-g)^{3-k}\frac{i!j!}{(i+j+k+1)!},
\qquad M(g,x,y)=p_g(y)^\top B(g)p_g(x).
\]
Four native word identities expand the original unmarked read (two opening slots, three strict middle hops, two signed closing slots). They give exactly \(40320\,\mathrm{trace}(g,gx,gy)=g^6M(g,x,y)\). The physical zero therefore gives the scalar equation without removing any fibre except \(g=0\), excluded by strictness.

To show this polynomial in \(y\) is not identically zero at *any* \(g\ne0,x\), note that ratios 0, 1 and 2 give the three separate coefficient axes: \((0,0,-2),(0,2g,0),(8g^2,0,0)\). Also \(p=p_g(x)\) itself is nonzero (check \(x=0,1\), then use its constant coefficient). It is enough to rule out \(Bp=0\).

For a triple \((a,b,c)\) put \((X,Y,Z)=(a,gb,g^2c)\) and
\[
F_g(a,b,c)=2Y^2Z-8XZ^2+6XYZ+12X^2Z+X^2Y.
\]
Direct substitution proves \(F_g(p)=0\), and \(F_g\) is homogeneous of degree three. If \(Bp=0\), the cross product \(V\) of rows 0 and 1 is proportional to \(p\), **including** \(V=0\). This follows by taking a nonzero coordinate of \(p\) and using the three two-coordinate proportionality identities; it does not use independence of the two rows. Then \(\det B=0\) and \(F_g(V)=0\). The original identities are
\[
\det B=56\,D(g),\qquad F_g(V)=2107392\,E(g),\qquad
U(g)D(g)+T(g)E(g)=22664691 .
\]
The integer polynomials \(D,E\) have degrees 9 and 22, and the Bézout multipliers degrees 21 and 8. All coefficients and the identity are checked in Lean over the original characteristic-zero field. Thus even at a singular matrix \(Bp\ne0\). At least one of the three axis evaluations is nonzero, so \(S_g(x)\) is the root set of a **nonzero** polynomial of degree at most three. The degree may drop physically. Symmetry gives the same assertion after exchanging \(x,y\).

This replaces the six original pairwise resultants needed for the cubic part of an [earlier central-carrier calculation](../sdirk-eight-depth-eight-central-carriers-and-finite-clocks/README.md). The present native implication applies to every attainable middle placement, without incorporating that earlier note's separate degree-126 one-sided constraint or rank conditions.

## Replay

Run from this directory. The generator uses SymPy 1.14.0; the independent script uses only Python's standard library.
~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
python3 -Bu generate.py --check ../../lean/RKCert/ReviewedNative | cmp - generation-exact.txt
python3 -Bu direct.py | cmp - direct-exact.txt
python3 -Bu replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -Bu replay.py run --repo "$REPO" --lean "$LEAN436" \
  --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output >actual.txt
cmp actual.txt native-exact.txt
~~~
The generator reproduces seven arithmetic proof sources byte-for-byte. Independently, the discrete rooted reader and the three axis samples reconstruct all nine matrix entries by interpolation at four distinct nonzero diagonal values (their degree is at most three). The full \(14\times4\times4\) grid then checks the original scalar identity at its full degree bounds \((13,3,3)\), inherited from the prior word trace. Another polynomial implementation forms the two original controls and computes the Bézout multipliers with exact fractions; the two full coefficient digests agree. These arithmetic checks are independent of the native proof of the physical implication.

The Lean 4.36.0 closure comprises 982 source modules: 968 match the preceding verified closure, 13 new proof modules and a fresh 14-theorem consumer. All new sources were checked warning-free, serially within 30 seconds per file. The clean overall run retains the single pinned inherited GradedProducts warning and the inherited tactic suggestion; all audited endpoints use only standard axioms.
