# A strict real degree-eight decoder on fifteen old stages

This packet gives **fifteen original strict distinct
real rows** with a degree-eight decoder and nine
literal arbitrary-column evaluation sites. The three
later physical horizons \(e,z,w\) are each actual
primitives of that same final decoder. The early
horizon \(h\) is genuinely rough, including on the
original safe size-seven inputs. The actual safe
discrepancy is zero through size nine and advances
first at size ten. This is an old-head construction
without an output row; it does not assert any
ordinary order or stage upper bound.

## 1. Exact causal horizons

Let \(I_t f=\int_0^t f(X)\,dX\) and
\(K_5(X)=X L_4(X)\). Normalize the first new
horizon to \(h=1\) and fix \(e=1/2\) in these
coordinates. The four new degree-eight cardinals are
those of \(h,e,z,w\) in the nine old labels.
For \(e,z,w\) to be true primitives, their own
and all future cardinals must have zero primitive
there. The relevant source spaces are exactly
\((X-1)K_5\mathcal P_2\),
\((X-1)(X-e)K_5\mathcal P_1\), and
\(\operatorname{span}((X-1)(X-e)(X-z)K_5)\):
the cardinal sets in question are bases of these
spaces by distinctness and evaluation.
Thus the original conditions are
\[
 \begin{split}
 I_e((X-1)K_5 X^j)&=0,\qquad j=0,1,2,\\
 I_z((X-1)(X-e)K_5 X^j)&=0,\qquad j=0,1,\\
 I_w((X-1)(X-e)(X-z)K_5)&=0.
 \end{split}
\]
The first three solve exactly for the coefficients
of \(1,X,X^2\) in monic \(L_4\) in terms of
its cubic coefficient. The ordinary rational
coefficient determinant (with the checker’s
column order) is \(1/516096000\). The next two
equations are affine in the cubic coefficient.
After removing \(z^2(2z-1)^2\) from each, the
two-row determinant is a nonzero rational
multiple of
\[
 z^2(2z-1)^2(2016z^4-6510z^3+7143z^2-3108z+475).
\]
Take the smaller real root of the quartic,
in \((1.053,1.054)\). The original first
affine coefficient is nonzero, and the exact
quotient-field check substitutes the solved
coefficient into **both** original equations,
rather than using the projected determinant
alone. There are four disjoint rational sign
isolators for the four roots of \(L_4\).
The last original primitive has the exact
factor \(w^2(w-e)^2(w-z)^2\): the \(e,z\)
values are zero by the already solved moments,
and the derivative zeros follow from the
literal factors. The exact remainder check
independently verifies the division modulo
the quartic. Take the simple residual-cubic
root in \((.187,.188)\), isolated by outward
signs and a nonzero derivative over the
whole initial bracket.

Dilate all clocks by \(4/5\). The physical
\(h,e,z,w\) are about
\((.8,.4,.8428356342,.1500680702)\), in that
**chronological** order. The four earlier
rough clocks are the four dilated roots in
increasing order. The nine literal values
and the independent raw-clock reference \(1\)
are separated by more than .021. No two
physical rows are fused.

## 2. Literal strict old rows

Use the original
[free-\(\sigma\) degree-five eleven-stage decoder](../erk12-f13-two-simultaneous-horizons-ten)
with \(\Theta=5/2\), using the new four actual
rough clocks, the same normalized F8 opening
and nonzero pivots. This yields \(D_{11}\),
true on rooted inputs through six, and the
five old literal sites \(0\) and the four
rough nodes. The script instantiates its
two true lower corrections and checks the
actual inverse guards and decoder identities.

For a new horizon \(s\) write \(P_s\) for its
degree-eight cardinal and
\(q_s=e_s^{\mathsf T}-\operatorname{ev}_sD_{11}\)
for its actual padded contrast. Define
\[
 D=D_{11}+\sum_{s\in\{h,e,z,w\}}P_s q_s,\qquad
 A_s=I_sD_{11}+\sum_{u\ {\rm earlier\ new}}(I_sP_u)q_u.
\]
At \(e,z,w\) the just-proved causal equalities
give \(A_s=I_sD\) on arbitrary columns.
The immediate earlier tap in each of those
three rows is live. At \(h\) the missing
primitive coefficients are genuinely nonzero.
The actual difference \(I_sD-A_s\) at every
literal evaluation is expressed in the two
original lower contrasts and the four new
ones. The checker verifies all nine
coordinate functionals and all original
padded row identities. The helper also permits
two strict lower taps at \(h\) and one at the
old \(y\)-row; the rank and profile statements
here are for those three taps set to zero.

## 3. True onset and exact ranks

The four new contrasts kill every true
weight vector through size six: their
defining comparisons use \(D_{11}\) on
smaller true profiles, and the earlier
new contrasts already vanish there.
Consequently \(D\) is still true through
six, and adding these sites cannot increase
the rank at size five or six because their
actual coordinates are evaluations of the
original degree-five decoder on that entire
space. The two original tree recursions give
matching lower rank pivots and hence ranks
\(8,11,15\) through sizes \(5,6,7\).
The last rank is full physical rank.

Call a tree safe when every root child has
size at most five. At each old evaluation
all correction modes vanish on those children,
so each safe profile takes its exact monomial
values on the nine sites, regardless of the
nonliteral old coordinates. The resulting
degree-eight discrepancy is identically zero
through size nine. At size ten the monomial
minus its interpolant is a nonzero multiple
of the degree-nine old nodal polynomial.
All 142 original safe inputs of size ten are
checked by both recursions.

On safe inputs the four new contrast values
are evaluations of \(K_5\mathcal P_{n-6}\)
at sizes \(n=7,8,9\). They have exact
cumulative ranks \(2,3,4\) respectively:
these are structural upper bounds by the
degree-five \(D_{11}\) interpolant, and
the original pivots certify equality.
All actual size-seven inputs, not just the
safe ones, already give four independent
new contrast reads. The actual \(h\)
safe primitive is nonzero at that grade.
The original eligible discrepancy ranks
when all children are through six are
\(2,4\) through seven/eight; the upper
span is the lower primitive pair and its
first interpolated \(X\)-marks. These
literal data do not in themselves solve
any outer order conditions.

## Replay

Python 3, SymPy, python-flint. Set RK_RESEARCH_DIR
to the original research directory for replay
out of tree. Interval checks confirm signs,
pivots, and literal realizations; the causal
zero equalities come from the exact
polynomial identities and the row formulas.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B geometry.py | cmp - geometry.log
    python3 -B front.py | cmp - front.log
    python3 -B profiles.py | cmp - profiles.log
