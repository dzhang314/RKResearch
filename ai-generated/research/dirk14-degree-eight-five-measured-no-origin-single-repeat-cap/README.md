# No first two live off rows in the five-measured no-origin single-repeat fold

This is a scoped obstruction for the literal **five-measured
degree-eight** \(13+7\) fold, with true \(BP_3\subset Z_9\)
as in the
[old inlet](../dirk14-degree-eight-five-measured-supported-old/README.md).
The five old measured sites are distinct, include the
physical old origin \(X=1\), and support all old weights.
All seven new physical rows are off the old hull \(B\).
There are six different new numerical labels, all nonzero,
with exactly one repeated pair at \(s\).
Numerical order need not follow physical order. We allow
all real individual and pooled weights, including zero.

The literal first two live proper off receivers already
conflict. This does not cover a new numerical origin,
another repeated pair, or a shared old/new site.

## A full off cofactor from the actual repeated pair

Write \(M=N^\top\) in physical lower triangular reverse
order and \(W_j=Z_j^\perp\). The proof of the
[degree-eight transfer](../dirk14-degree-eight-seven-new-filter-transfer/README.md)
uses the new \(BP_3\) instead of \(BP_2\) at \(Z_9\):
the measured hull is now degree five, so the same
clock remainders of degree at most nine are in
\(BP_4\), and the unary remainders of degree at
most eight in \(BP_3\). The true ordinary
\(BP_j\subset Z_{j+6}\) for \(j\ge3\) follows by
adjoining the genuine higher scalar corollas.
The scalar adjoint degree budget depends on the
decoder degree eight, not on the number of
measured sites, so
\[
 D_j=M(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}
                           \qquad(0\le j\le4)
\]
is the same actual order-fourteen statement.

Let \(K\) be the line spanned by \(H=e_{s_1}-e_{s_2}\)
on the two literal physical positions of the repeat.
Because \(BP_5\) is onto the six numerical labels,
\(D_0,D_1,D_2\) belong to \(K\).
Scalar degree thirteen forces at least two live off
sites outside the repeated label: with at most one
there would be at most seven live numerical sites
overall; square the hull for at most six, or use the
square of the other six nodes' hull times \(1-X\)
if seven are live (then the actual old origin is
included). The polynomial has positive integral
and zero weighted evaluation in either case.

The first physically live new row must have label \(s\),
since at any such proper live row the original
\(D_2-XD_1=w_iX_i^3/6\ne0\), with all earlier
weights zero, so its original low defects cannot
both vanish. This also gives \(K\subset W_{11}\).
Put \(G=MH\in W_{10}\). If \(G\in K\),
the numeric pooling quotient inherits \(M\) by
invariance and inherits both \(D_1,D_2=0\).
It is causal in the order of the **last reverse**
representatives of the numerical labels:
the projected tap into an earlier pooled row
uses the last chronological donor representative,
and all actual receiver positions are earlier
than it if that donor is later. Thus at the first
live effective row the same undivided primitive
difference is nonzero. There is such a row by
the already forced live off weights. This
contradiction uses only scalar transport and does
not claim rooted transport through pooling.

Therefore the pool of \(G\) on the six numerical
labels is nonzero. It annihilates \(BP_4\), so
it is a full Vandermonde cofactor across all six
nonzero \(B\) evaluations. In particular its
literal entries at all five singleton off rows
are nonzero. The dual \(W_{10}\) is two-dimensional,
exactly \(\langle H,G\rangle\): \(BP_4\) has
rank five on seven physical rows and these two
members are independent. Thus the true \(D_3/G\)
ratio is constant on the singleton off rows.

## Actual first two live off labels and both return timings

Let \(y,z\) be the first two live singleton off
receivers in actual reverse order. The live
proper inputs to the \(y\) row use only numerical
labels \(s,y\), whether or not the second physical
\(s\) copy has arrived. Input \((T-s)(T-y)\)
and \(D_0,D_1,D_2=0\) at \(y\) give
\(y^2(3s-y)/6=0\), so \(y=3s\).
For the second receiver use its actual live inputs
on \(s,3s,z\). These are the only possible nonzero
weighted contributions even if earlier zero-weight
physical rows have nonzero coefficients. The
true \(P_2\) primitive gives the numerical taps
uniquely in both rows, after dividing by the
two guarded individual **receiver** weights.

If the second \(s\) copy is later than \(z\), then
\(G_i=M_{i,s_1}\) on both off rows by causality.
The first \(s\) copy has a live weight, so \(G_i/w_i\)
is proportional to the actual normalized numerical
\(s\) tap by the same factor in both rows.

If the second \(s\) copy is earlier than \(z\), use
the input \((T-s)(T-y)\) again, now at both actual
\(s\) rows. It kills all earlier live numerical
donors in those rows, including any actual first
off \(y\) tap if available. The pooled \(D_0,D_1,D_2\)
give \(m_s Jp(s)=0\), whereas
\(Jp(s)=4s^3/3\ne0\). Thus the repeated pool is
zero, even if one allowed an individual zero in
advance. Since a live physical \(s\) has already
been earned, both physical weights are now nonzero
and opposite. Consequently \(G_i/w_i\) is again
proportional to the **sum** of their actual
normalized taps into the numerical \(s\) input,
by the same factor in both rows. No statement
that the two physical rows are identical is used.

In either timing the \(D_3/G\) comparison reduces
to the same original scalar-tap determinant.
Scale by \(s\ne0\) and write \(Z=z/s\).
At \(y/s=3\), the two normalized scalar taps on
\(1,3\) are \(9/4,3/4\); the cubic primitive
defect divided by its tap at \(1\) is exactly \(1\).
At \(Z\) solve the unique \(P_2\) primitive on
the distinct \(1,3,Z\). The required cubic
printer-versus-tap difference is exactly
\[
                      \frac{Z^2(Z-3)^3}{12(Z-1)} .
\]
It cannot vanish at the actual distinct nonzero
second off label. Hence no such two live off
rows exist, contrary to the scalar count.
The old-only verified grade-nine bank is
independent of this obstruction.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
