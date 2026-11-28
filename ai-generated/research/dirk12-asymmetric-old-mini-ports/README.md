# A non-reflected paid old bank for two DIRK12 copies

This exact ten-row **old prefix**, not a full Runge–Kutta
method, shows that the two-copy rank-three architecture can
release the reflection condition at its old mini ports. Its
particular normalized shape cannot be extended by the
eleven-scalar-site architecture over \(\mathbb Z[1/12!]\),
as proved below. It does not change any stage bound.

Normalize the first actual mini clock to one. The old
chronology and the literal Lagrange donor supports are
\[
\begin{array}{c|cccccccccc}
i&0&1&2&3&4&5&6&7&8&9\\
c_i&0&a/4&a/2&a&d&1&t&s&Z&U
\end{array}
\]
with
\[
 d=(3-5a)/(5-10a),\qquad
 \varnothing,\ (0,1),\ (0,1,2),\ (0,2,3),\
 (0,2,3,4),\ (0,3,4,5),\ (0,3,4,5,6),\
 (0,3,4,5,7),\ (0,5,6,7,8),\ (0,5,6,7,8,9).
\]
Each row is the integral to its own clock of the indicated
cardinal row. The early two actual donors \(a,d\) are pure
through size five; the six decoder ports at indices
\(0,5,6,7,8,9\) are pure through size six. These are the
same lower requirements as the regular symmetric opening.

At a mini clock \(v\in\{1,t,s\}\), only three unnormalized
size-seven residual reads can occur: the degree-five
primitive discrepancy and the actual two taps to donors
\(a,d\). As in the existing rank-three opening, one uses
that those two donors are the only potential size-six
errors on the mini donor stencil. For a literal proof of
the determinant test, put
\[
\begin{split}
C_5(v)&=[2v^3-3(a+d+1)v^2+5(ad+a+d)v-10ad](a-v)(d-v),\\
C_a(v)&=[-3v^2+5(d+1)v-10d](d-v),\\
C_d(v)&=[-3v^2+5(a+1)v-10a](a-v).
\end{split}
\]
These are the three actual columns after multiplying row
\(v\) by \((a-v)(d-v)/v^3\) and each column by a
nonzero constant. At \(v=1\) use the already-paid fifth
moment to allow the coalesced factor in the integral of
the donor cardinals, whose individual denominators here
do not vanish. The determinant on \(v=1,t,s\), after
substituting \(d\) and clearing its denominator, is
\[
-300(a-1)(5a-2)(s-1)^3(s-t)(t-1)^3
 (10a^2-10a+3)[-5a^2+3a+(2a-1)(s+t)].
\]
In the regular chart the only available vanishing factor
is the last one, so \(S=t+s=(5a^2-3a)/(2a-1)\).
A nonzero two-by-two tap minor gives actual mini residual
rank two; the nonzero old star residual then makes the
full old rank three. All rank and literal purity tests
for the example below are checked directly, independently
of the determinant expression.

The size-seven purity of the old port at \(Z\) requires
the one additional primitive of the five-node stencil:
\[
 J\bigl[X(X-1)(X-t)(X-s)(X-Z)\bigr](Z)=0 .
\]
Its exact expression is
\[
 -\frac{Z^3}{60}
 \{(5Z-10)st+(-3Z^2+5Z)S+2Z^3-3Z^2\}.
\]
If \(Z=2\) this forces \(S=2\), hence \(a=1\) or \(2/5\);
one of donors \(a,d\) then hits clock one. Thus the regular
branch is
\[
 st=\frac{Z[-2Z^2+3(S+1)Z-5S]}{5(Z-2)}.
\]
Neither equation forces \(Z=2t\) or \(s=2t-1\).
To get an explicit rational additional family, consider
\(5(Z-2)\) times the desired root difference. Its square
is the quartic
\[
 D(Z)=5(Z-2)[8Z^3-12(S+1)Z^2+(5S^2+20S)Z-10S^2].
\]
The quadratic
\(10S-5(S+2)Z+(6S+1)Z^2/S\) has contact of order three
at \(Z=0\) with this square relation. Their square
difference is exactly
\[
 \frac{Z^3}{S^2}[(4S^2-12S-1)Z-10S^2+20S].
\]
Thus the rational branch
\(Z=10S(S-2)/(4S^2-12S-1)\) supplies an explicit
noncanonical split whenever its displayed denominators,
distinctness and tap guards hold. As with the symmetric
branch, this does not guarantee paid final bank entries.

## Literal opening and a local obstruction for this shape

Take
\((a,d,t,s,Z,U)=(4/5,1/3,-4/15,8/5,-1/2,-25/3)\).
The two mini clocks and the copy are genuinely
non-reflected. Uniformly multiply the normalized matrix
and clock vector by \(-19/32\). This gives the literal
\(\mathtt{old\mbox{-}asym\mbox{-}paid\mbox{-}example.json}\),
with common coefficient denominator
\(531116974080000\), whose prime factors are only
\(2,3,5,7,11\). The two physical old copies are at
\(19/64,475/96\). Exact replay verifies all 85 old rooted
vectors through size seven, port purity through size six,
both final copy ports through size seven, actual old
residual rank three, and that the earlier copy row equals
the full integrated six-port row, including its zero tap
to the future port.

There is a genuine denominator obstruction for using
*these normalized clocks* as a universal full width-18
tableau with six paid body clocks and 11 total scalar
sites. Before rescaling, the literal diagonal \(A_{77}\)
is \(84/475\). Thus every paid scaling of this prefix has
\(v_{19}(\mathrm{scale})\ge1\). As \(Z=-1/2\) is
19-integral and a unit at 19, its physical body clock
reduces to zero. Reducing the weight of the offset
quadrature, the quantity at body \(c\) is \(c\Delta_c\),
so a zero body label contributes nothing. The complete
[combined scalar/offset support census](../dirk12-two-copy-nonsymmetric-heads/README.md)
at 19 allows no joint anchored configuration with a
nonzero offset support of at most five and only three
additional head sites. In particular no choice of the
final port or of head clocks can use this exact
normalized prefix in that regular universal route.
This is not an exclusion of other asymmetric prefixes.

Run \(\mathtt{python3\ -B\ free\mbox{-}mini\mbox{-}compact.py}\)
for the determinant and primitive identities, and
\(\mathtt{python3\ -B\ construct.py}\) for the literal
prefix and independently enumerated exact flags. This
packet is mathematical and exact-arithmetic; it does not
claim a separate native Lean proof of the old prefix.
