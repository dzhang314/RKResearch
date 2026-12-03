# Origin placements in the disjoint five-measured single-repeat fold

This extends the
[no-origin single-repeat case](../dirk14-degree-eight-five-measured-no-origin-single-repeat-cap/README.md)
of the literal five-measured degree-eight \(13+7\) fold.
All new numerical labels are disjoint from the old
five-site measured hull. There are six new numerical
labels on seven actual reverse rows, one of them
zero, with exactly one pair. Neither the position nor
the individual liveness of the origin is assumed.
Physical weights and pooled sums may be signed or
zero. No physical row is deleted. Together with
the separate no-origin proof, this closes just
the **disjoint single-repeat** geometry.

## Actual dual ranks and earliest physical selection

As in the no-origin case, \(D_0,D_1,D_2\) are in the
vertical line \(K\) of the sole repeated label:
\(BP_5\subset Z_{11}\) is onto the six distinct
numerical labels. There is at least one live proper
singleton off row outside the repeated group.
Indeed, with none the supported scalar rule would
use at most the five old measured sites, one
new proper pool, and the numerical origin:
at most seven nodes, and if seven live then the
physical old endpoint is among them. The squared
hull or endpoint-modified squared hull has degree
at most thirteen and positive integral, a
contradiction as before.

For the first live proper row the actual difference
\(D_2-XD_1=w_i X_i^3/6\ne0\), because all earlier
proper weights are zero and the origin factors are
zero. If the repeated label is zero, \(D_1,D_2\)
are supported on its two physical origin copies,
contradicting that first live proper row. Hence
the repeat must be at a proper label \(s\), and
the first live proper row must have label \(s\).

In fact the **first physical** \(s\) copy has
nonzero weight. If not, its \(D_1,D_2\) entries
are both zero: there is no earlier live proper
row, and even any earlier live origin contributes
zero. Their vertical-line property then makes
both entries at the second \(s\) zero too,
contradicting the first live proper row.
Thus the earliest live proper row is the first
physical \(s\) copy, regardless of intervening
zero weights.

Put \(H=e_{s_1}-e_{s_2}\in W_{11}\) and
\(G=MH\in W_{10}\). If \(G\in K\), pool by
the last physical reverse representations as
in the no-origin case. The actual reduced scalar
\(D_1,D_2\) are zero. Its first **proper** live
row still gives the contradiction, ignoring any
earlier retained origin contribution. Thus the
projection of \(G\) is a nonzero cofactor on
the six labels, by \(BP_4\). In particular
its entry \(G_o\) at the actual singleton origin
row is nonzero. As before \(W_{10}=\langle H,G\rangle\)
and the actual \(D_3/G\) ratio is common on all
singleton rows.

## A zero or late origin does not repair the first two off reads

If the singleton origin weight is zero, there
must be at least two live proper singleton off
rows by the same positive scalar support count:
the five old, the repeated label, and only one
other proper would give at most seven and include
the endpoint if seven live. The literal \(P_2\)
and \(D_3/G\) argument for the first two live off
receivers in the no-origin proof then applies
unchanged. An earlier physical origin with
weight zero contributes nothing to those scalar
inputs, including at the repeated return; its
nonzero raw entries are not erased.

If the origin is live but later than the second
live proper off row, the same two-row argument
applies before its position. Hence a live
singleton origin must occur before the second
live proper off row **if that row exists**.
If only one live proper off row exists, no such
second position is assumed. In either situation
there is at most one earlier live proper off
label when one reaches the physical origin.

## The actual at-origin equations

The origin row has \(D_1=D_2=0\) (it is not
the repeated label). Its target scalar terms
are zero, so its actual weighted taps into
earlier nonzero labels satisfy the two
homogeneous moment equations on \(X,X^2\).
Among earlier live proper donors there is only
\(s\), possibly with the first live proper off
label \(y\). If both labels occur, their
two-node coefficient determinant is
\(sy(y-s)\ne0\); if only \(s\) occurs, just the
first equation suffices. Thus the numerical
weighted tap sum into \(s\) is zero.

The actual \(G_o=M_{o,s_1}-M_{o,s_2}\ne0\)
forces the second \(s\) copy to be earlier
than the origin: otherwise the zero weighted
tap and the live first \(s\) make its sole
possible tap zero. Both actual \(s\) rows
therefore precede the origin.

If no proper off \(y\) occurs before the
origin, both \(s\) rows can see only the
live numerical \(s\) label. Apply the actual
pooled \(D_0,D_1\) comparison to \(T-s\);
its primitive at \(s\) is \(-s^2/2\ne0\),
forcing the repeated pool zero. If \(y\)
does occur before the origin, the true first
off \(P_2\) primitive before any live
numerical origin gives \(y=3s\). The pooled
\(D_0,D_1,D_2\) comparison at the two \(s\)
rows on \((T-s)(T-y)\) yields \(m_s=0\)
again, since its primitive at \(s\) is
\(4s^3/3\ne0\). This includes the case of
exactly one live proper off row: a second
is not needed for this actual origin test.

Since the first physical \(s\) is live,
zero pool forces the two individual weights
to be nonzero and opposite. Then \(w_{s_1}G_o\)
is exactly the numerical weighted tap sum into
\(s\) at the origin. It has already been
proved zero, contradicting \(G_o\ne0\).
This final comparison is on the two original
physical columns, not a purported equality
of the two stage rows.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
