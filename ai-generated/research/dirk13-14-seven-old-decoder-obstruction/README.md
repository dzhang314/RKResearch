# Seven slots cannot supply the degree-five old decoder used by the DIRK13–14 folds

This is a scoped obstruction to shrinking the
[eight-row forward bank](../dirk13-two-free-copy-eight-bank/README.md),
not a stage lower bound for unconditional Runge–Kutta order.
Retain its two decoder duties: recover all scalar polynomials of
degree at most five and decode the exact monomial of every actual
normalized elementary stage profile through size five. A causal
real tableau with at least two distinct nonzero clocks needs at
least eight physical rows to do both. Neither global \(C(2)\),
nonnegative clocks, distinct physical clocks, nor any weights
are assumed. In particular deleting an old stage instead of a
new filler will not by itself turn the
[width-21 thirteen-new-row fold](../dirk14-twenty-one-restored/README.md)
into a width-20 method.

## Six vectors in the decoder's kernel

Write \(A\) for the old causal matrix, \(\mathbf c=A\mathbf 1\) for its
clock vector, and \(C\) for the diagonal matrix with diagonal
\(\mathbf c\). Recovering all polynomials in \(P_5\) means that
\(D(p(\mathbf c))=p\) for every \(p\in P_5\), so the decoder \(D\)
has rank six. If there are at most seven stages, then
\(\dim\ker D\le 1\). Define
\[
 \mathbf d\coloneqq A\mathbf c-\mathbf c^{\odot 2}/2,\qquad
 \mathbf h\coloneqq A\mathbf c^{\odot 2}-\mathbf c^{\odot 3}/3.
 \tag{1}
\]
The rooted-tree decoding through order five gives
\[
 \mathbf d,\ C\mathbf d,\ A\mathbf d,\ \mathbf h,\ C\mathbf h,\
 A\mathbf h\in\ker D .
\]
The primitive stage profiles \(A\mathbf c\) and
\(A\mathbf c^{\odot 2}\) decode to \(X^2/2\) and \(X^3/3\).
Adding a leaf at the root multiplies their profiles by \(C\);
extension applies \(A\). The comparison terms
\(A\mathbf c^{\odot 2}/2\) and \(A\mathbf c^{\odot 3}/3\)
are themselves primitive bush profiles through order five.
These identities are unchanged by a nonzero normalization
of the individual rooted-tree profiles.

## The first departure to a second nonzero clock

Let \(a\ne0\) be the first nonzero clock, and let \(b\ne0,a\)
be the first different nonzero clock in chronology. All clocks
before the first \(b\)-row are \(0\) or \(a\). At each such \(a\)-row
the available columns satisfy \(c_j^2=a c_j\), so
\(h_i=a d_i+a^3/6\).

If \(\mathbf d\ne0\), then \(C\mathbf d=\lambda\mathbf d\)
because the kernel is one-dimensional. Thus \(\mathbf d\) is
supported at a single clock, and both \(\mathbf h\) and
\(A\mathbf d\) are multiples of \(\mathbf d\). At the first
\(a\)-row, \(d_i=0\) would force \(h_i=0\), contrary to
\(h_i=a^3/6\). Its support clock is therefore \(a\). Writing
\(\mathbf h=\theta\mathbf d\), each preceding \(a\)-row has
\((\theta-a)d_i=a^3/6\), so all those entries of \(\mathbf d\)
are the same nonzero scalar. At the first \(b\)-row,
\((A\mathbf d)_i=0\) forces the sum of its taps on the earlier
\(a\)-rows to vanish. Then \(d_i=0\) gives diagonal entry \(b/2\)
and hence \(h_i=b^3/6\ne0\), contradicting
\(\mathbf h\in\operatorname{span}\{\mathbf d\}\).

If \(\mathbf d=0\), then each preceding \(a\)-row has
\(h_i=a^3/6\ne0\). Both \(C\mathbf h\) and \(A\mathbf h\)
are multiples of \(\mathbf h\), so \(\mathbf h\) is supported
only at \(a\). At the first \(b\)-row, \((A\mathbf h)_i=0\)
again forces zero aggregate tap on the \(a\)-rows. The same
diagonal entry \(b/2\) gives \(h_i=b^3/6\), contradicting that
support. No step divides by an output weight. Repeated and
zero old clocks are allowed.

This does not rule out a smaller old bank with a genuinely
different decoder or a hybrid forward-reverse interface that
does not have these six true low readout vectors in its
kernel. The original eight-old-row system has a two-dimensional
decoder kernel and is not excluded.
