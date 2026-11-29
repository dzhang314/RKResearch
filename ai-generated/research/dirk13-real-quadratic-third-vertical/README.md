# A first head-only third observation cannot complete the arbitrary real quadratic signed flag

Use the ten physical scalar/head reads and the zero-clock line
property of the [three-regular component](../dirk13-real-quadratic-three-regular/README.md).
This companion covers every first vertical after two regular
observations, including an arbitrary zero head-only clock and the
two exceptional real roots of 5t²−22t+5. NO fixed-grid condition
on scalar clocks and no sign condition on weights is used.

In normalized first-occurrence order start at (1;1,1/2),
(t;1,g₂), with t≠1, g₂=1/2+a(t−1)≠0, followed by a genuinely
new head-only pair (u;0,1). The first two scalar observations
are forced: a head-only arrival after only the initial site
violates the scalar polynomial Y−1 (its T-value is 1), including
a same-clock shear to a vertical. A proper previously seen scalar
label cannot acquire a second direction on this prefix, by the
degree-five sign test of the sibling component. The zero label
cannot support two directions at all. Hence u differs from 1,t.

Let S=(Y−1)(Y−t), J=1+2a(t−1). The proposed vertical requires
K(u)=0 where K=TS and

    3J K(Y)=(Y−t)(6t−2)a+Y(t−1)²−t(t+1).

If t=0 this gives K(Y)=Y/3; its only root is an already represented
zero. If t=1/3 it forces u=1. If t=3, since u≠3 it gives a=−1/4
and g₂=0. All are impossible. In the remainder t≠0,1,1/3,3,

    a=[t(t+1)−u(t−1)²]/[(u−t)(6t−2)].

K has its single root u, since K(1)=(1−3t)/3≠0. The literal two
taps to the earlier normalized scalar rows are −1/(t−1),1/(t−1),
and the vertical's diagonal pays the remaining constant-head read.
This supplies the third true head sample at u for T(Y³) and U(Y).
No further independent vertical can occur before another scalar:
the same K then must still vanish. A second line at u coming from
a later scalar is impossible: for u≠0 it would complete a proper
plane with only three scalar labels on the prefix; for u=0 all
pairs there must be proportional. Old scalar returns are covered
by the same sign test.

Consider the next genuinely fresh scalar x, head G and diagonal e,
so x differs from 1,t,u. For p the linear interpolant of
(Y−u)g at 1,t, set

    H=T(YS)−Y K,  C=Y JS−J(YS),  L=U(Y)−u U(1)−Tp.

The scalar hull, its first multiple, and the null pair (−p,Y−u)
give eS=JS+G K, GH=C, e[G(Y−u)−p]=G L−Jp at x. The exact
fourth-scalar gate from the [arbitrary-vertical computation](../dirk13-real-seventeen-radau-scalar-support/README.md)
now reads without any fixed scalar specialization:

    0=x²(x−1)²(u−x)²(x−t)²[x(t²−6t+1)+2t(t+1)]².

Its clearing multiplier 48(u−1)(3t−1)(t−3)² is nonzero.

**A fresh zero scalar is impossible.** If x=0 then u≠0 and
H(0)=ut(t+1)/[6(u−1)(t−3)], C(0)=0. For t≠−1 this forces
G=0, disallowed for a nonzero scalar at Y=0. For t=−1 direct
values give p(0)=L(0)=0, K(0)=−u(3t−1)/[3(u−1)]≠0,
S(0)=t≠0. A nonzero G would have e≠0 by the hull equation
and yet −e u G=0 by its head equation. Therefore x≠0.

**Every actual proper fourth scalar is the same rational row, even
on the apparent discriminant.** Write

    D=t²−6t+1,  V=t²−4t+1,  Z=5t²−22t+5.
    x=−2t(t+1)/D,                   W=D(u−x).

D cannot vanish since the unavoidable 2t(t+1) would then be zero,
and x≠0 gives t≠−1. Distinctness gives W≠0. G≠0 at a proper
site: the three nested zero-head reads otherwise isolate each
earlier d-tap at 1,t,u; just the own scalar cannot pay x and x/2.
Direct evaluations give

    6(u−1)(t−3)D² H(x)=−t(t+1)Z W,
    3D⁴ C(x)=2VZ(t+1)²t³.

If Z≠0 these force
G=−4(u−1)(t−3)(t+1)V t²/(W D²); in particular V≠0. If Z=0
then V≠0 (Z−5V=−2t). In this case H=C=0, so it would be wrong
to divide by H. The actual scalar hull and the one head equation
still give the quadratic q₂ G²+q₁G+q₀=0, where

    q₂=K(x)(x−u), q₁=JS(x)(x−u)−K(x)p(x)−S(x)L(x),
    q₀=S(x)Jp(x)−JS(x)p(x).

The displayed rational candidate G is a root identically;
3(u−1)D² q₂=(3t−1)W²≠0 and
3D⁴(2q₂G+q₁)=−2(t+1)ZWt²(t−1)². Thus on *both* Z=0
embeddings the root is double and unique. There is no unexamined
fourth slope. This is why the same physical interpolation can be
used there without assuming continuity of a divided singular row.

The scalar taps to 1,t use their ordinary cardinals l_i:
Jl_i(x)+G Tl_i(x)−e l_i(x); the additional tap to the earlier
vertical is fixed by the constant head read. polar.py verifies
all scalar reads through degree three and both nested reads at
the physical fourth (and the earlier vertical), then determines
T(Y⁴),U(Y²) from these actual taps. With S₃=(Y−1)(Y−t)(Y−x)
and p₂ the degree-two interpolant of (Y−u)g on 1,t,x, form the
two true null pairs (S₃,0) and (−p₂,Y−u). They and their Y
multiples vanish on all four observations. In the sibling notation
for their commutator primitives R_i,L_i, one has exactly

    80(t−3)(3t−1)V (R₁L₂−R₂L₁)
      =−D² Y²(Y−1)(Y−t)(Y−u)(Y−x)³.

For each subsequent pair (v,d_head), vR_i=d_head L_i, so no new
proper label is possible. If u≠0, a new nonzero head at 0 would
force both L_i(0)=0; since each R_i vanishes at least quadratically,
the determinant would have order ≥3 instead of two there. A pure
scalar at zero is disallowed. If u=0, its single head-only line
cannot split by the zero-clock hypothesis. At the existing three
proper scalar labels an independent second line is impossible by
the real sign test (there are still only three scalar clocks).
At nonzero u the other column would instead make this simple
determinant root multiple. Hence no later independent observation
exists, contrary to the original scalar moment count.

The entire computation needs no modular grid: polar.py works in
Q(t,u), using the sibling polynomial library. Its displayed
identities are cross-multiplied in the original physically
constructed rational row. All denominators in the final row
are nonzero t−1, 3t−1, t−3, u−1, u−t, D,W,V, true g₂,G,
and distinct sample gaps. A numerator inferred over Q(t,u)
therefore specializes on the Z=0 fibers as justified above.
