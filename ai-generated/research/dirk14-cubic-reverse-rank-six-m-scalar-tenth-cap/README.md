# Exact next-row obstruction for the scalar-height rank-six ninth

This excludes the \(m=\mu P(e)\) branch of a ninth old
row in the **fully disjoint degree-eight \(13+7\) fold**
on the fixed
[cubic-reverse seed](../dirk14-order-six-cubic-reverse-rank-four-old/README.md),
with first reverse origin and six distinct proper new clocks.
The positive
[literal ninth at \(e=14/15\)](../dirk14-cubic-reverse-rank-six-polar-ninth/README.md)
remains a correct rank-preserving partial construction.
The obstruction concerns its next marked pure row, not the
existence of that ninth or other new support geometries.

Let \(h,F_6,F_7,P,Q,U,J,\Theta,e,m,\delta\) be the actual
objects of the
[original ninth compatibility](../dirk14-cubic-reverse-rank-six-m-zero-tenth-cap/README.md).
In particular \(e\) is the ninth old clock in unscaled units,
\(m\) its \(h\) value, and \(\delta\) the actual \(U\) defect
coordinate. This branch has \(m=\mu P(e)\), including
\(m=0\) if \(P(e)=0\). The first of the two common original
compatibilities is
\[
       (7/6-5e/4)(\delta-U(e))=0
\]
in this branch. If \(\delta=U(e)\), both actual \(Q,U\)
relations extend unchanged. The pure ninth exclusion's
[determinant](../dirk14-cubic-reverse-rank-four-first-clean-veto/README.md)
applies to the next pure clock as well, since those
two original \(F_6\) inputs still coincide with their
scalar inputs on every preceding row. This covers
\(e=0,1\) directly; the coefficient \(7/6-5e/4\)
is live there.

If \(\delta\ne U(e)\), then \(e=14/15\)
and the second original comparison gives actual self
\(d_9=1/6-e/4=-1/15\). There is no restriction to
the displayed example's particular \(\delta=0\).
Each of the three scalar inputs
\[
                      Q,\quad TQ,\quad (T-e)U
\]
has degree at most six and zero continuous integral,
and coincides on the earlier physical rows with
its true \(F_7\) vector. At the ninth the first two
match because \(m=\mu P(e)\); the third has scalar
and deviation values zero because its \(U,CU\)
coordinates are \(\delta,e\delta\).

For a tenth measured copy pure through size seven,
the same original
[degree-eight marked transfer](../dirk14-degree-eight-inactive-fixed-mark-cap/README.md)
forces all size-eight deviations to share the
emitter's proportionality factor. The emitter's live
\(\varepsilon=\beta C^6-1/7\) fixes that factor \(k\).
In particular the true \(F_7\) inputs have tenth
actions \(k\beta\) times their earlier values. The
scalar action on the three displayed inputs must be
\(Jp(t)+k\varepsilon[T^6]p\), by the actual low
primitives and the proportional sixth print.
Their earlier \(F_7\) matching, including the actual
ninth value, and the zero tenth deviation given by
purity give the scalar action
\(k\varepsilon[T^6]p+d_{10}p(t)\).
Thus \(d_{10}p(t)=Jp(t)\) for each original input.

The first two comparisons yield
\(J^2 Q(t)=0\). Its exact factor is
\(\tfrac23 t^3(t-1)^3(5t-4)\); a distinct measured
copy therefore requires \(t=4/5\).
The first input is live there, giving exact self
\(-2/45\). The remaining **actual** \((T-e)U\)
comparison then differs by
\[
          J[(T-e)U](4/5)-(-2/45)((4/5-e)U(4/5))
                      =1024/2109375\ne0.
\]
The different numerical clocks \(4/5\) and \(14/15\)
are earned by their own literal equations.
This excludes only the scalar-height rank-six ninth
branch; it retains independent rank and clock-support
alternatives outside the stated fold.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
