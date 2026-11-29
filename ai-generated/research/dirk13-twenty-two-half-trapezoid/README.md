# A documented 22-stage exact order-thirteen ordinary DIRK

This recovers the rational [odd trapezoid construction previously recorded](../../lower-bounds/characteristic-zero/central_commutator_and_odd_dirk_20261122.md). The tableau has exact order thirteen over the rationals, and more generally over every nonzero commutative ring inverting \(13!\). The [literal coefficients](tableau.json) have a [standalone integer replay](replay.py) of all **20,299** rooted conditions through thirteen. This is not the unlinked eighteen-stage value in the original archive table.

## Construction

For \(m=0,\ldots,6\) use \(h_m=2/(2m+1)\) and let \(\lambda_m\) be the Lagrange weight for evaluation at zero on the seven distinct nodes \(h_m^2\). All branches share the single zero row. In branch \(m\), append \(m\) consecutive trapezoid stages at \(jh_m\) for \(1\le j\le m\): the tap from the shared zero stage is \(h_m/2\), all earlier same-branch taps are \(h_m\), and the diagonal is \(h_m/2\). Cross-branch taps vanish. The output has weight \(\lambda_m h_m\) at each appended row in branch \(m\); the shared initial weight is \(\sum_m\lambda_m h_m/2\). The order conditions can be checked over the localization \(\mathbb Z[1/13!]\) since all literal denominators divide \(12752938598400=2^{21}3^5 5^2 7\cdot11\cdot13\).

For another proof of the order, let \(T_h f\) be the unique polynomial vanishing at zero satisfying
\[
 (T_h f)(X)-(T_h f)(X-h)=h[f(X)+f(X-h)]/2.
\]
For a monomial of degree \(j\) this is homogeneous of total degree \(j+1\) in \(X,h\), polynomial over the rationals, and even in \(h\) by the same difference equation after replacing \(h\) by \(-h\). At the literal branch nodes it is exactly the trapezoid advance. The branch output on \(f\) is \(Q_h f=(T_h f)(1-h/2)+(h/2)f(1-h/2)\). The difference equation at \(1+h/2\) shows \(Q_{-h}f=Q_h f\). For \(f=X^j\) it is therefore a polynomial in \(h^2\) of degree at most \(\lfloor(j+1)/2\rfloor\), with constant term \(\int_0^1X^j\,dX\). This also applies to the \(m=0\) branch, where the output reads only the shared origin. Multiplication and \(T_h\) in the rooted recursion show that the stage profile for a tree of order \(n\) is homogeneous of total degree \(n-1\) in \(X,h\) and even in \(h\). Its branch output is then a polynomial in \(h^2\) of degree at most \(\lfloor n/2\rfloor\) and constant term \(1/t!\). This is paid by the seven-node extrapolation for \(n\le13\).

## Exact failure at fourteen

Writing \(C=\operatorname{diag}(c)\), put \(g_0=c\) and \(g_{k+1}=6A(Cg_k)-2C^2g_k\). The exact trapezoid identity \(6A c^2-2c^3=h^2c\) on each branch gives \(g_k=h^{2k}c\), including the shared zero row. The scalar model of \(g_1\) is zero, and \(g_6\) is a pure rooted combination of grade 13. The identities \(Q_h X=1/2-h^2/8\) and interpolation give
\[
 b^{\mathsf T}g_6=-\tfrac18\prod_{m=0}^6 h_m^2=-2048/18261468225.
\]
This value is a unit in any nonzero coefficient ring inverting \(13!\), so order fourteen fails there. Over the rationals the separate order-fourteen bush defect is \(-5461/36522936450\).

Run `python3 -B replay.py` with assertions enabled. The replay enumerates every unordered rooted tree once by canonical leaf insertion and checks the equations with a single integer denominator. The mathematical construction and exact replay are not yet an end-to-end Lean theorem.
