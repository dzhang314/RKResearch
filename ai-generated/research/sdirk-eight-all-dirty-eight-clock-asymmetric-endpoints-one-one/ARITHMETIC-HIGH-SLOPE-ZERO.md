# The exceptional zero-slope branch on the high singular arithmetic curve is excluded

**Result (2026-11-28).** In the high \((53,53)\) singular arithmetic projection of the different-visible-D, all-dirty, eight-clock strict ten-stage SDIRK order-eight chart, the actual affine \(h\)-line slope \(B(p,q)\) cannot vanish over any characteristic-zero field. Both literal rear placements of the other doubled label are included. Consequently every remaining high candidate has \(B\ne0\) and the genuine rational \(h=-A/B\) reconstruction. The regular curve point equations remain open, and this does not touch the independent reflected-star high/high branch.

## Exact finite slope-zero projection

The [rank-safe affine-line packet](ARITHMETIC-HIGH-AFFINE-LINE.md) showed \(A+hB=0\) using two genuine determinant minors, excluded simultaneous \(h^6\) leading loss, and proved that \(B=0\) implies
\[
 A=B=0,\qquad W=W_p=W_q=0 .
\]
These are necessary equations even when physical clock values at a reduced residue collide. The derivatives use that the exact original \(h\)-resultant is proportional to \((p-q-1)^3 I W\), with both external factors nonzero by the prior exact guards. We do not assume the high curve \(W\) is smooth.

The normalized line coefficients \(A,B\) both have bidegree \((47,46)\). The replay uses their exact \(q\)-resultant after removing only a proven common factor before forming the line and then only genuine univariate guards. Its \(p\)-degree is 2196 and the eleven factors have degrees with multiplicities
\[
 159,\ 754,\ 1019,\ 3^9,\ 3^9,\ 3^9,\ 3^{24},\
 1^{20},\ 1^{26},\ 1^{30},\ 1^{35}.
\]
Repeated degree designations can be different irreducible polynomials. For ten factors, original necessary rows \(A,B,W,W_p,W_q\) either yield a unit residue \(q\)-gcd at a simple stable coefficient-field place or an exact forbidden guard line/coefficient gcd in characteristic zero. For the finite checks, at least one primitive \(q\)-row retains its full nominal degree, making the actual \(q\) integral after extending the place. For exact guard checks, an exact characteristic-zero factor is verified rather than a zero of its residue alone.

## The degree-1019 factor: actual graph, scale, and trace

The remaining irreducible factor has a simple prime-13 place at \(\bar p=3\). The five necessary primitive \(q\)-rows retain at least one full degree and have joint gcd \(q+1\) in \(\mathbb F_{13}[q]\), so \(\bar q=12\) is the only possible residue. The two physical reciprocals \(r,s\) are integral roots of the monic \(X^2-pX+q\). Its reduction is \((X-8)^2\), hence both reciprocal orientations reduce to \(\bar r=\bar s=8\). This is not used as an exact exclusion: distinct actual reciprocals are allowed to coalesce here, and no true guard is inverted in the residue field.

Both original folded \(h\)-sextics retain degree six at \((\bar p,\bar q)=(3,12)\), and their pure joint \(h\)-gcd is \(h^2+7h+12\). Add the [actual graph, cleared scale and true normalized trace](ARITHMETIC-HIGH-REGULAR-ROWS.md) for each of the two literal reflected positions of the other double. Those three rows come from the original rank-two fit and do **not** require the affine line slope to be nonzero. Their nominal \(h\)-degrees are \(19,25,25\); the reduced degrees are \(19,23,25\) in both cases. The joint \(h\)-gcd of all five original necessary rows is one in both A2 and A3. The retained degree six makes \(h\) integral in an algebraic extension of the simple place, and the unit gcd rules out its residue even over the algebraic closure. No sign, order, or positive weight hypothesis is used.

Thus this closes the entire zero-slope branch, not just its both-leading-loss or smooth subset. The [regular row packet](ARITHMETIC-HIGH-REGULAR-ROWS.md) gives the remaining exact point conditions on \(W=0\) using the common true reciprocal orientation and actual graph/scale/trace. That packet does not exclude the remaining regular high curve.

## Replay

Python 3, SymPy 1.14 and python-flint 0.8 with the checked optional `RK_MP_LIB` for efficient coefficient-bound CRT:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_high_slope_zero.py

The exact resultant is reconstructed from source and not read from an intermediate cache. The previously verified affine-line and graph/trace native scalar modules remain applicable and have both been stock-checked across **4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1**. The degree-2196 projection and coefficient-field checks remain exact source/replay arguments, not purported Lean theorem statements about unrestricted stage order.
