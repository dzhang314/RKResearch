# Full-band rank two: a fourth-grade mask without a seventh-grade rank guard

Assume the actual width-24 tableau and full original band hypotheses
(1) of the [reflected-rank reduction](../erk16-paid-reflected-rank-small-band-jacobi/README.md).
Suppose its true fifth-grade reflected fit rank is two. This case
is impossible over every field with ordinary order sixteen paid.
There is no assumption on exact \(F_6\) or \(F_7\) ranks, on a
one-head strip, on numerical stage ordering, or on signs. In
particular no characteristic-zero-only scalar exclusion is used.
This is a written scoped theorem, not an unconditional lower bound.

## 1. Admission at grade four

The nonzero degree-four/three pair supplied by the rank-two
reduction has at least four numerical contrast labels. Exactly
four is excluded by its genuine weak-four packet. Because
the blind rank is at least three and there are at least fifteen
physical seed rows, only five actual contrast rows can remain.
In the five-label case there are therefore exactly five such rows,
with distinct clocks, exactly fifteen seed rows, and blind rank
three. All physical rows are accounted for by these sets and the
terminal. The fifteen seed labels also follow because at most
fourteen labels would require at least sixteen seed rows by the
signed seed census.

Every genuine \(F_3\) vector has degree-three/two traces by the
direct paid trace fits. The same cubic two-stop exit makes it
blind, so \(F_3\subseteq\mathcal H\). Suppose \(\dim F_4=3\).
The paid growth from a nonzero quadratic defect gives
\(\dim F_3=2\). Outgoing Hermite at grade three excludes
clock invariance of \(F_3\), since it costs two at the genuine
\(F_3\to F_4\) step. The measured step is one, so
\(F_4=F_3+CF_3\subseteq\mathcal H\); since the blind rank is
three it is exactly \(\mathcal H\). Its clock invariance
now charges two **incoming** directions at the same step,
again impossible. Thus \(\dim F_4=4\), by strict growth to
\(\dim F_5=5\).

On the actual \(F_4\), both polynomial fits already have degrees
at most four and three. The kernel is \(F_4\cap\mathcal H\).
The cross products of any two such pairs have degree at most
seven and vanish on all actual nonzero seed labels; at least
eight labels are present. Therefore every nonzero pair has
a common reduced ratio, and the same one-top-coefficient
cancellation as in the rank reduction would, in dimension
at least two, give a nonzero degree-three/two pair. The paid
cubic exit excludes this. Hence the visible fit rank of \(F_4\)
is exactly one and \(\mathcal H\subseteq F_4\).

Choose an actual \(w\in F_4\setminus\mathcal H\), with its
genuinely paid degree-four/three fits \(Q,P\).
Use the contrast \(V\) of this same \(w\) from now on; it need
not be the earlier \(F_5\) fit. Its numerical contrast floor
is four, and four is again excluded by the weak-four packet.
Hence it has exactly five distinct physical contrast rows,
necessarily the complement of the same seed, blind and
terminal sets. This makes all support counts independent of
any arbitrary representative of the original fit.

## 2. Exact grade-seven visibility from the masked column

Put \(q(X)=Q(1-X)\). Choose \(g\in\mathcal H\) prescribing
\(q(c)-w\) at all three blind rows by terminal compensation.
Then
\[
                         \theta\coloneqq q(c)-w-g
\]
is a true grade-four column with scalar model \(q\).
It is zero at every seed row by the actual fit and at
every blind row by construction. At a contrast row,
\(w_i=0\) follows from the true nonzero contrast and its
two fits, and \(g_i=0\) by support. Thus
\(\theta_i=q(c_i)\ne0\) there, with \(b_i\ne0\).
Only the original terminal can have an additional support
value.

The full annihilator support and \(d_t=0\) give \(e_t\in E_8\)
by double annihilator duality. For every actual \(\psi\in F_7\)
the paid product with \(e_t\) yields \(b_t\psi_t=0\), so
\(\psi_t=0\). For any polynomial \(S\) of degree at most four,
\(\theta\odot S(c)\in E_8\). Testing its actual product with
\(\psi\) gives
\[
                         \sum_i b_i\psi_i\theta_i S(c_i)=0,
\]
again at precise ordinary cost \(7+8+1=16\).
The terminal term is zero. Only the five distinct contrast
clocks remain. A degree-four isolator at each of these
actual clocks makes \(b_i\psi_i\theta_i=0\) individually.
Hence **all** actual \(F_7\) columns vanish on the five contrast
rows, without assuming their full shape or their rank.
The only product rule used is the genuine paid
\(F_7\odot E_8\subseteq F_{15}\) and the original pure output
test, not a numerical model at a physical stage.

## 3. The actual origin, and every scalar input

For any \(R\) of degree at most two, the genuine
\(A(R(c)\odot\theta)\) has scalar model \(J(Rq)\), with its
correction in \(F_7\). At a contrast row the correction is
therefore zero. If the multiplier kills the earlier contrast
clocks, the actual advance is zero by strictness: there are
no other possible predecessors from the support of \(\theta\).

If the original physical origin were not a contrast row,
then \(\theta_o=0\) and \(w_o=g_o=0\) as genuine grade-four
pure vectors. Thus \(q(0)=0\), so \(q=XL\) for a nonzero
\(L\) of degree at most three. The first two original contrast
clocks would then both be nonzero and distinct because
\(q(c_i)\ne0\). At the first, all multipliers of degree at most
two give the first three cubic primitive tests. At the second
the true first-clock mask times any degree-at-most-one
polynomial gives the other two tests. The paid field-general
cubic gate in §4 of the
[physical ingress](../erk16-paid-physical-weak-ingress/README.md)
excludes \(L\ne0\). Therefore the origin is the first contrast.

Write \(u,a,h,z\) for the four subsequent forward clocks in
physical order. They are distinct, not zero (the origin is a
separate clock), and not one (all contrasts have \(y_i\ne0\)).
Moreover \(q(u),q(z)\ne0\) by the actual nonzero contrast.
The genuine forward multiplicative masks \(X,X^2\) kill the
origin at \(u\), giving the two left outer tests. At \(z\),
the genuine reverse port on \(Q\) for \(R(Y)=1,Y\) reads zero
by chronology. Its two separate costs are \(8+4+1+3=16\)
and \(8+3+1+4=16\). Literal reflection gives the two
right outer tests with multipliers \(1-X,(1-X)^2\).
The degree-two forward mask \(X(X-u)\) at \(a\) kills the
origin and \(u\) and pays the actual first inner test.
The reverse mask \(Y-(1-z)\) at \(h\) kills the only later
contrast \(z\) at the same degree-one port cost; reflection
gives the actual second inner test. No other chronology or
interior condition is assumed.

Write \(Z=(X-u)(X-a)(X-h)(X-z)\). The genuine signed contrast
moments for the multipliers \(XZ X^j\), \(0\le j\le5\), all
zero on the five actual labels, give
\[
            \int_0^1 X(1-X)q(X)Z(X)X^j\,dX=0
                               \qquad (0\le j\le5).
\]
The multiplier degrees are at most ten, so the two separate
contrast budget ceilings are \(4+10+2=16\) and \(3+10+3=16\).
All integrals denote formal primitives, with no positivity.

These are exactly the all-paid weak-five scalar hypotheses.
The [low-degree](../erk16-paid-low-degree-weak-ports/README.md)
and [cubic](../erk16-paid-weak-five-cubic-reflected-exit/README.md)
exclusions cover degrees through two and degree three.
In degree four, the
[paid projection](../erk16-paid-weak-five-quartic-projection/README.md)
and [integer hull](../erk16-paid-weak-five-quartic-parameter-hull/README.md)
exclude the generic hull, while the two earned interior
tests feed the [three-prime exit](../erk16-paid-weak-five-quartic-exceptional-primes/README.md)
for the exact exceptional characteristics. The older
characteristic-zero/103 projective calculation is used only
for its original polynomial construction, whose paid content
and specialization are independently checked in the paid
projection; no char-zero-only exit is imported. Thus rank
two is impossible in every paid characteristic.

This proof is separate from the two small-band **rank-one**
origin exclusions. The full-band rank-one chart with at least
fifteen distinct numerical seed sites is not excluded here.
