# Five paid residue characteristics in the scoped width-25 rank-zero remainder

Use the hypotheses and original coordinates of the
[width-25 full codimension-two band](../erk16-width25-codim-two-rank-zero/README.md).
All positive fit ranks and every other rank-zero branch are
already excluded. This packet concerns **only** its remaining:
fifth-fit rank zero, \(h=6,\ f_5=5,\ f_6=7\), sixteen physical
quadratic-seed rows, and exactly two original contrast rows,
the origin and one nonorigin row \(i_a\) with reflected clock \(a\).
No general existence or impossibility is claimed for this
remaining chart in one of the five characteristics below.

## Exact arithmetic of the remaining two true stops

Let \(D\) be the fixed monic degree-seven Jacobi polynomial
from the rank-zero proof. All its roots are simple in every
paid field; neither unit endpoint is a root. At the true
internal contrast the nonzero polynomial \(Q\) is proportional
to \(D(Y)/(Y-a)\). The actual stopped tests are precisely
\[
              \int_0^a YQ(Y)\,dY=0,\qquad
              \int_a^1 (Y-1)Q(Y)\,dY=0 .                       \tag{1}
\]
No extra reverse multiplier is assumed.

The two signed-orbit cases for \(a\) are the midpoint and a
sextic root. In the usual rank-48 monic Jacobi tower, the
paid-stripped gcd of the two norm numerators is, respectively,
\[
                  5053^{48},\qquad 21498727^{16}.
\]
The integer bases factor as \(31\cdot163\) and
\(17\cdot953\cdot1327\). Specializing an actual joint zero
makes both norms zero, so these five primes are the entire
remaining characteristic list.

In each candidate characteristic the replay takes the actual
monic common factor of \(D(Z)\) and the two stopped polynomials
formed using the **literal divided difference**
\((D(Y)-D(Z))/(Y-Z)\); no division by a different root is
required. It gives the following exact possible geometric
labels, in arbitrary extensions of the prime field:

| Characteristic | Monic necessary polynomial for \(a\) |
|---:|:---|
| 17 | \(X^2-X+2\) |
| 31 | \(X-16\) |
| 163 | \(X-82\) |
| 953 | \(X^2-X+138\) |
| 1327 | \(X^2-X+307=(X-659)(X-669)\) |

The quadratics at 17 and 953 are irreducible over their prime
fields; they may split in the original field. These labels
satisfy the two scalar equations (1) in their splitting field.
They are not stage tableaux. Any solution of the scoped
original tableau chart must land in this table, but no
further original order condition is certified by this check.

## Two earned properties of the remaining tableau

The original weights at the two contrasts and terminal are the
fixed nine-node quadrature weights there:
\[
             b_o=\omega_1=1/72,\quad
             b_{i_a}=\omega_a,\quad b_t=\omega_0=1/72 .
\]
Indeed the two true \(V\) moments with \(R=1,Y\) exactly
isolate each contrast, since their coefficients \(Q(1)\)
and \(aQ(a)\) are nonzero, the endpoints/missed roots of the
fixed quadrature contribute just the same two terms,
and \(1\ne a\). This gives \(b_o=\omega_1,\ b_{i_a}=\omega_a\)
without assuming any sign or pooling repeated rows.
The actual compensated \(\theta\in E_6\) is supported on the
two contrasts and terminal, with values exactly \(Q(y_i)\)
there. At the terminal this is because \(w,g\in F_6\) both
vanish at the live zero-seed coordinate. Its genuine ordinary
mass is \(\int_0^1 Q\); subtract the same quadrature formula
and use \(Q(0)\ne0\) to get \(b_t=\omega_0\).
The two exact endpoint weights follow from the rational
nine-node cardinal polynomial check and have paid denominators.

There are either 8, 15 or 16 distinct seed clocks. Indeed
if \(|S|\le14\), every signed seed pool is zero and
\(16=m\ge2|S|\), so \(|S|=8\), with two original seed rows
per label. Otherwise the physical count permits only 15 or
16 labels. In the eight-label case the original pooled
\(yb,d\) argument forces at least six common seed roots of
both \(Q\) and \(P\) in the sextic/quintic fit. Hence \(P=0\)
and the six roots of \(Q\) are exactly six physical seed
clock classes. At the remaining two seed labels \(Q\ne0\),
the actual first/second fit equations give \(y_i b_i=0\)
individually. Neither the 15- nor the 16-label case is
assumed to have this additional property.

Run with python-flint and the pinned sibling Jacobi replay:

    python3 replay.py
