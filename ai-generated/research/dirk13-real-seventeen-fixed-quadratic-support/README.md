# No quadratic signed flag when all observations lie on the seven reflected Radau nodes

A normalized real 17-stage order-13 DIRK candidate cannot have all
nonzero pairs (v_i,d_i) of its true [quadratic adjoint flag](../dirk13-real-seventeen-quadratic-adjoint-flag/README.md)
on the seven positive reflected left-Radau numbers. In particular
this excludes the full (r,n)=(6,1) and (7,0) cases, r counting
distinct quadratic-defect clocks and n clean physical atoms.
It also excludes the all-grid portions of (6,2),(7,1). The latter
two can still have one off-grid *head-only* label; r≥12 has not
been excluded. The proof allows signed weights, repeats, any
chronological order and genuine zero-weight nonzero-head rows.

Write Y=1−c in reverse chronology, N the reversed Aᵀ. In the
hypothesis the true scalar/head identities are

    N(vP)=v JP + d T(P),              deg P≤5,
    N(dQ)=d U(Q),                      deg Q≤3,

T(1)=0,T(Y)=1, deg T(Y^k)≤k−1 for 2≤k≤5, deg U(Y^m)≤m+1.
The first physical row has a nonzero scalar and clock h≠0, with
d/v=h²/2 and diagonal h. Normalize Y↦Y/h,N↦N/h,d↦d/h².
Representatives are chosen only in this ten-read system. At one
label retain the first pair line and its next independent direction
if any; taps to other lines there can be replaced by linear
combinations of earlier representatives because their evaluations
on ALL vP+dQ agree. A causal same-clock shear turns a second
nonparallel line into a vertical if the earlier scalar was nonzero.
No pooled scalar weights are divided by. Original, not folded,
data supply the exact quadrature and the zero sum of d.

**Two directions at a fixed site require at least six distinct
scalar labels in their prefix.** Before the second direction at
x, include all numerical labels of rows with nonzero scalar on the
prefix through this direction; they include x if we consider a
completed scalar/head plane. If there are ≤5 such labels take
their monic hull S. Every input vS is physically zero on the whole
prefix. Comparing its two independent output directions at x
forces JS(x)=0. Every such fixed-grid integral is NONZERO by
fixed.py. The assertion is scale-invariant. A fresh first vertical
after just the first scalar clock is impossible by P=Y−1, T(P)=1.
Thus the first two independent sites are scalar, at 1,t. Their
heads are nonzero: more generally until there are >4 distinct
earlier nonzero-head labels, a fresh scalar with head zero and no
earlier scalar-only site would isolate its earlier head taps by the
nested moment reads. With no remaining scalar inputs except own
its diagonal would have to equal both x and x/2 at a nonzero x.
Before the first plane all earlier same-site proportional input
directions may be folded in this assertion.

### First vertical after exactly two scalar labels

Write g₁=1/2, g₂=1/2+a(t−1), J=1+2a(t−1). The second true
diagonal is a+(t−1)/2, its incoming scalar is t minus that value.
The next vertical at u cannot complete a plane; u is a new fixed
label. For S=(Y−1)(Y−t), its scalar hull read forces TS(u)=0.
Explicitly

    3J TS(u)=(u−t)(6t−2)a+u(t−1)²−t(t+1).

Thus a is uniquely fixed on each ordered triple. The actual vertical
has incoming taps −1/(t−1),1/(t−1), its own diagonal pays the
constant-head read, and this fixes T(Y³), U(Y) at its third head
sample. There is no further independent vertical before a fresh
scalar because TS has only the one root u. It cannot be identically
zero: at 1 it equals (1−3t)/3, nonzero by the fixed gate.

At a subsequent scalar x outside the three numbers define

    K=TS, H=T(YS)−Y K, C=Y JS−J(YS),
    P=linear interpolant of (Y−u)g on 1,t, L=U(Y)−u U(1)−TP.

The scalar hull, its Y multiple and the null input d(Y−u)−vP
give, for scalar-normalized head G and diagonal e,

    eS=JS+G K,   G H=C,   e[G(Y−u)−P]=G L−JP.

Consequently at x one must have

    (JS H+C K)[(Y−u)C−P H]−S[C L H−(JP)H²]=0.

This consequence does not divide by H or G. fixed.py checks all
840 fixed quadruples: the necessary integer-residue expression is
NEVER zero (and g₂,J and every introduced fixed divisor are units).
Therefore this entrance is impossible. There is no need to test
a scalar reentry at u or elsewhere on these three numbers, as
such a finished plane is already excluded.

### Three regular scalar sites and the homogeneous fourth test

Suppose the third label u is regular. Its scalar-normalized
head is p(u)+dₙS(u), with p=1/2+a(Y−1), S=(Y−1)(Y−t).
Use d below as the *scalar Newton slope* dₙ, not the physical head.
Set

    A=2td−2a+1,  H=td−a+d,  B=6tad+td−6a²−2ad+3a+d,
    F=t²d+6tad−ta−2td−6a²−2ad+7a+d−2,
    P=t²d²−2tad−6td²+a²+6ad+d²−4d,   W_j=jP+4dA.

As in straightforward scalar/head interpolation, at a new regular
observation with Newton head increment b times the previous hull S
the basic equations are K b²+D b+E=0 and U_m b=C_m for the
available additional nested reads. quad.py explicitly forms these
from true incoming cardinal taps. In particular at the third site

    2u dF=AB,          4d F² g₃=−J W₃ A²    (on dF≠0).

If d=0 the first identity gives a=0 or 1/2, initializing g=1/2 or
Y/2. If d≠0 and F=0, either A=0 or B=0. In the first case setting
a=td+1/2 gives F=−t(2d−1)²/2. In the second the d-resultant
of F,B is 2(t+1−2a)J and J≠0; a=(t+1)/2 then forces d=1/2
since t≠0 and the fixed t is not 1. Both initialize g=Y²/2.
Any of these three monomial starts propagates at ALL later rows:
δ=d_head−vY^j/2 (j=0,1,2) has Nδ=Yδ/(j+1),
N(Yδ)=Y²δ/(j+2); the coefficient polynomials of respective
degrees ≤1,2 are fixed by the three actual nonzero samples.
A first departure at any nonzero clock forces its diagonal to
two different values. There is no zero clock on this fixed grid.
Restoring the first clock scale, d_head=κ vY^j for κ≠0 contradicts
the original signed scalar moment and sum d_head=0.

On the nonmonomial case d,F,J,A,W₃≠0. For the three-site updated
hull/interpolant S,p (now degrees 3 and 2), fourth normalized
regular slope b needs Kb²+Db+E=0 and U b=C; a vertical needs
K=U=0. The second condition follows by cancelling its own diagonal
between the constant head and its Y-multiple reads after eliminating
its earlier scalar cardinal taps. The exact square is

    48 J W₃² (K C²+D C U+E U²)=Y² (YP+A H)² dF.

Hence a fresh nonzero-clock fourth direction, regular or vertical,
requires x=−AH/P. Indeed P=0 would require A H=0; A≠0 and
H=0 gives P=4d(2d−1), hence the previously treated monomial.
No completed earlier plane is possible at only three scalar sites.
Also 12 J P W₃ C(x)=−d H A F W₅. The exceptional W₅=0 does
not occur on ANY fixed quadruple: with k=a/d−t one would have

    k=1−4x/5,    d=16/(5k²+22k+5),    a=d(t+k),

by W₅=0 and x=−AH/P. Substituting into 2u dF=AB fails at
every ordered four-node assignment. The denominator is verified
nonzero on reduction in each case, not assumed generically.
FourthTime.lean checks the change-of-variables identities.

Thus C(x)≠0 and ε=U(x)/C(x) safely represents a reciprocal fourth
slope (zero if the direction is vertical). Implement the ACTUAL
fourth pair as (ε,S(x)+εp(x)) with nonzero head: a zero head is
excluded by the previous nested-read argument. Its diagonal is
[h(U(1)−Tp)(x)−εJp(x)]/S(x). Its taps to each of the three
ordinary previous cardinal functions l_i are
ε Jl_i(x)+h Tl_i(x)−ε e l_i(x). This makes sense also when ε=0
and uniquely pays the earlier reads. The newly determined T(Y⁴)
and U(Y²) are taken from those actual taps. On the two null pairs

    f₁=(S+εp,−ε),              f₂=(−(Y−x)p,Y−x)

write R_f=Y JP−J(YP), B_f=T(YP)−YT(P)+U(YQ)−YU(Q) for
f=(P,Q). Both pairs and their Y multiples are physical. At any
next observation (v,d_head), diagonal cancellation gives
v R_i=d_head B_i. The exact identity in Q(t,a,d) is

    20 W₃ W₄ (R₁B₂−R₂B₁)
       =−P² Y²(Y−1)(Y−t)(Y−u)(Y−x)³.

The polynomial version needs no advance division by W₄. Physical
expressions specialize at ε=0 via the genuinely constructed finite
fourth row, not a limit which assumes an unproved vertical. Thus
no fresh positive label can occur, and to gain an additional
direction on a prior label would finish a plane before six scalar
labels, already impossible. This closes every fixed-grid chronology:
it cannot reach the seven distinct scalar quadrature atoms.

### Exact verification and scope

Run python3 -B fixed.py (standard library) and python3 -B
exact-flags.py (python-flint, using the sibling ordered-obstruction
calc.py). The former uses all ordered normalized assignments of
the positive seven-node algebraic set. Their reductions give the
seven roots modulo the splitting prime 40849 already certified in
the [Radau taps packet](../dirk13-real-seventeen-fourth-grade-ghosts/README.md).
The checked nonzero algebraic quantities are rational functions of
these fixed roots alone, with every denominator verified a unit,
so the same all-conjugates reduction argument applies. Unknown
a,d were exactly eliminated or specialized by necessary equations
BEFORE reduction, not assumed to lift from a modular search.
