# Both chronological orders of the exceptional doubled fourth proper reverse clock

Continue the [homogeneous fourth-gate reduction](../dirk13-real-nonc2-fourth-polar-homogeneous/README.md).
On its sole remaining nonmonomial chart W₆=0, put k=a/d−t,
e=k²+3k+1, d=5/(6e), x=1−k. Here the four independent scalar
clocks 0,1,t,u are distinct; the new x is distinct from all four.
Earlier head samples on 0,1,t,u are values of the actual cubic

    p(Y)=d Y(Y²−xY+x²/5).

At x two linearly independent signed pairs are physically possible.
A lower-triangular same-clock subtraction makes the second pure
without changing the chronological causal degree constraints.
We examine BOTH orders: first scalar then vertical; or first
vertical then a pure scalar. In the latter the possible scalar
is not discarded: it really satisfies all nine reads. This excludes
these two true local entrances, not every method of the stage count.

Let B=5tk+5t+3k²−k−2, j=5t²+5tk−5t+k²−2k+1. The earlier source
gives 3e²F=−(k−1)²B and 6e g_t=t j, so B,j≠0 on the remaining
nonmonomial three-stage initialization. Also k≠0,1 by x≠1,0.
All earlier distinct gaps, initial heads and the regular source
third-time divisor are nonzero.

## The physically retained second observation

*Scalar first.* The ordinary source quadratic has a double root.
Its constant is nonzero and a finite row exists, so K(x)≠0 and
the ordinary fourth Newton slope β=−l/(2K) is justified. Determine
the physical scalar fourth taps and all global T,Q reads from that
actual row. A genuinely independent additional vertical at x uses
T applied to each of the five ordinary scalar cardinal functions,
evaluated at x. T vanishes on the five-site hull there, so these
taps pay all six scalar inputs. Its own independent diagonal pays
the constant head read, and the two remaining head reads are
checked explicitly. No earlier or later horizontal tap was inferred
from a zero combined mass.

*Vertical first.* In source notation the earlier quadratic
coefficient at x is −M(t,k)²/(10 B j), with

    M = (15k²+30k+5)t² + (20k³+15k²−30k−5)t
        + 6k⁴−4k³−9k²+6k+1.

The vertical necessarily has this coefficient zero, so M=0.
The actual vertical uses the earlier T-cardinal taps on 0,1,t,u;
its own diagonal and actual other two head reads are checked
without division by a fourth scalar value. The second direction
at x can be sheared to scalar 1, head 0: use the ordinary
integration cardinals at 0,1,t,u,x and the necessary additional
tap to the earlier vertical. The resulting six scalar and three
head moments check independently in head-first.py. The singular
curve did not make the second physical observation redundant.

## A common sixth-site gate

The input pair G=(P,Q)=(−(Y−x)p,Y−x) annihilates every observation
of this prefix, including both independent pairs at x. Define

    R=Y JP−J(YP),   B₁=T(YP)−YT(P)+U(YQ)−YU(Q),   L=T P+U Q,
    S=Y(Y−1)(Y−t)(Y−u)(Y−x),   K=T S.

U(Y^m)=Q_m as before. Any candidate scalar/head (v,h) at Y satisfies
vR=hB₁ by the cancellation between G and YG, and its diagonal on
the scalar hull and G obeys e vS=v JS+hK and
e(vP+hQ)=v JP+hL. Consequently

    W=(JS·B₁+R K)(P B₁+R Q)−S[(JP) B₁²+R L B₁]

is necessary at every new scalar: eliminate h/v without dividing by
B₁ (if B₁=0 then R=0 and W=0). A new vertical instead necessarily
has K=B₁=0 and hence W=0 as well. In both physical orders the true
result is

    W=c · Y⁴(Y−1)²(Y−t)²(Y−u)²(Y−x)⁶.

The nonzero leading factors are different:
* scalar first: c=−(k−1)² B/[432 j e²];
* vertical first: c=(k−1)(3k²+6k+1)/[432 k e²].

For the latter the only new possible zero 3k²+6k+1=0 and M=0
forces 5t+6k−1=0 and B=0 by exact polynomial reduction, which
contradicts F≠0. Thus no fresh clock is possible even on the
leading-degree-drop fiber.

At a prospective new vertical at a previously ordinary proper
z∈{1,t,u}, use (Y−z)G, still within the actual five/two degree
budgets. This pair vanishes before and at the new row and at the
previous regular visit to z, so comparing the two directions there
forces J_z[(Y−z)(Y−x)p]=0. But exactly

    (30/d) J_z[(Y−z)(Y−x)p]=−z³(z−x)³ ≠0.

At the origin a new vertical would require K(0)=B₁(0)=0.
Since S,P vanish at zero, JS,JP vanish at least quadratically
and R cubically there. In the displayed expression for W these
two extra zeros raise its multiplicity at 0 to at least five;
the proved factorization has multiplicity exactly four. At x
the whole physical two-dimensional observation plane is already
occupied. This closes every further independent observation.
The first five scalar labels cannot carry the required scalar
quadrature through degree 12.

## Exact quotient audit

Run `python3 -B head-first.py; python3 -B scalar-first.py;
python3 -B guards.py` with python-flint, SymPy and the sibling
ordered-obstruction library. The first script uses the quadratic
extension Q(k)[t]/M; the second uses the unreduced Q(t,k) finite-row
formulas. The discriminant of M as a polynomial in t is
5(k−1)²(8k⁴+40k³+57k²+14k+1), where the quartic is squarefree;
M is primitive over Q[k] and irreducible over Q(k). A zero identity
in this field, after clearing the denominators of the *original
physical expressions*, implies divisibility of its polynomial
numerator by M over Q[k,t] (Gauss). Thus a spurious zero denominator
from conjugating t in polefield.py excludes no physical solution.
The leading-factor degree-drop check is separate, not implicit
division by the t² coefficient. The true denominators in the original
reads are explicit nonzero interpolation gaps, earlier nonzero heads,
B,j,e and the indicated time/slope guards.
