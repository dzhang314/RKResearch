# Exact scalar attachment to a genuinely zero-pooled vertical six

This is a positive **six-reverse-row** construction for the
[quadratic vertical rank-four route](../dirk14-three-copy-forced-vertical-quadratic/README.md).
The two physical copies of \(Y=1\) have strictly nonzero
opposite weights and unequal literal rows. Their normalized
\(g\) values agree and both \(h\) values are zero. This is
the zero scalar pool case left outside the
[one-between unequal-height cap](../dirk14-three-copy-vertical-quadratic-one-between-cap/README.md).
It includes the actual three-copy old bank and an original
degree-thirteen scalar rule, not a seventh or a twenty-stage
ordinary tableau. There is no improved DIRK14 upper bound.

## The exact rational original reverse rows

Use
\[
  (Y_i)=(0,1,r,1,u,z),\quad
  (r,u,z)=(4/3,3/5,348/239),\quad
  g=(0,\tfrac16,0,\tfrac16,0,0).
\]
The two copies of \(1\) have total numerical taps \(1/2\)
at their own label and \(1/2\) at \(0\); choose the
second one's literal self as \(1/5\). Its tap \(3/10\)
to the earlier physical copy is not suppressed. The
\(r\) row has the usual two proper taps
\(6h_r,r/2-6h_r/r\), with
\(h_r=r^3/[36(r-1)]\), and the cubic coefficient is
\(\lambda=3(r-1)(r-2)\).
With this setup the original input \(g\) is a scalar
function of the numerical labels on the whole prefix.
The true \(g\) action on a later row of height \(h\)
fixes its numerical tap at \(1\) to \(6h\).
There is **no division by a height difference between
the copies**.

At \(u\), the scalar moment square at the three
nonzero labels gives
\[
 h_u=\frac{u^3(2r-u)}{36(r-1)(2u-r)}
\]
by the original \(g\) action. The actual degree-four
scalar and \(h\)-read ratios at \(r,u\) fit the affine
\(P,Q\). At \(z\) its first four proper scalar
moments and original \(g\) test give
\[
 h_z=-\frac{z^3(2r-u)(10ru-5rz-5uz+3z^2)}
 {36(r-1)(r^2u+4r^2z+ru^2-13ruz+4u^2z)} .
\]
For the indicated rational parameters,
\(h_z=431735760/3262808641\) and every divisor is live.
The original \(h\) comparison is checked at the
literal taps. The actual fifth scalar and \(Yh\)
ratios now fit the required quadratics \(C,R\)
on the three distinct live labels \(r,u,z\).
No subsequent action is fitted or assumed.
The replay checks all **54** weighted original
comparisons exactly on these six causal rows.

## Exact 13-active-label scalar attachment

Use physical \(X=\eta Y=1-c\) with \(\eta=1/3\).
The repeated label \(X=\eta\) will have zero scalar
pool, so the scalar construction uses the 13
distinct active labels **without** it. Let \(L_3\)
be the monic hull of the three prescribed proper
labels \(X_i=\eta r,\eta u,\eta z\), and put
\[
 \mu(f)=\int_0^1 X(1-X) f(X)\,dX,\qquad
 d_i=\frac{X_i}{h_i L_3'(X_i)} .
\]
For the monic shifted Jacobi polynomials \(J_j\)
of this positive density, match the three
moments \(\mu(T J_j)=\sum_i d_i J_j(X_i)\),
\(j=0,1,2\), by the positive diagonal norms.
Choose the coefficient of \(J_3\) so
\(\mu(T L_3)=0\), using
\(\mu(J_3 L_3)=\mu(J_3^2)>0\).
Take the coefficient of \(J_8\) to be
\(\gamma=10^{12}\), and the other higher
coefficients zero. Exact rational arithmetic
proves the three signed contacts and the
degree-thirteen hull equation.

There are eight simple distinct real roots
of \(T\) in \((0,1)\), verified by exact
rational isolating intervals with opposite
endpoint signs. The two smallest are the
physical reflected old copy sites \(a,b\),
and the six others are the remaining proper
new labels. The old reflected copy at \(1\)
is unchanged. The actual forward old ratio
\((1-b)/(1-a)\) is on the non-polar domain of
the [literal three-copy old bank](../dirk13-two-free-copy-eight-bank/README.md);
every displayed pole factor is strictly
guarded. Only its actual copy stages receive
scalar output weights. There are twelve
physical new slots in this attachment, of
which the first six reverse rows are the
ones just constructed.

For the active hull put
\[
 \Omega=X(X-1)L_3 T/\gamma,\qquad
 I(x)=\int_0^1\frac{\Omega(X)-\Omega(x)}{X-x}\,dX.
\]
The polynomial interpretation of \(I\) is
used even in interval evaluation. At an
actual active root the scalar weight is
\(w(x)=I(x)/\Omega'(x)\). This cardinal rule
is exact through degree twelve, and also
in degree thirteen since \(\int\Omega=
-\mu(L_3T)/\gamma=0\). Reinsert the two
physical masses \(1/2,-1/2\) at \(X=\eta\),
which changes no scalar moment. Both
are individually live, and the two
original \(g\) entries give nonzero opposite
physical \(G=wg\) components. All active
weights and all numerical root separations
are strictly guarded; the exact scalar test
in degree fourteen fails, since
\[
 \sum_i w_i X_i^{14}-1/15=-\int_0^1 X\Omega(X)\,dX\ne0 .
\]

## True weighted marked pools and scope

Testing the density against the three
degree-two polynomials \(L_3/(X-X_i)\)
gives \(I(X_i)h_i=-X_i/\gamma\) exactly.
Set the remaining proper heights to
\(-X_i/(\gamma I(X_i))\), with all these
denominators live. Thus for
\(B=(X-1)(X-a)(X-b)\) and the nine-label
proper active hull \(L_9\),
\[
                    (wh) B = -\frac1{\gamma L_9'}
\]
at all nine actual nonzero proper labels.
With the ten-label proper hull
\(L_{10}=(X-\eta)L_9\), the true marked
pools therefore have numerator
\(-(X-\eta)/\gamma\); at \(\eta\) both
individual \(h\) coordinates are zero.
The two physical rows were not pooled
when forming the actual weighted transpose.

Equality of the 54 reads on these attached
weights follows from the exact rational
normalized rows and the signed diagonal
transfer. Their raw entries, scalar
moments, individual live weights, and
marked identities are also independently
enclosed on the real isolating intervals.
No future forward restore, seventh
compatibility, or complete ordinary
order fourteen follows from this attachment.

## Replay

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
