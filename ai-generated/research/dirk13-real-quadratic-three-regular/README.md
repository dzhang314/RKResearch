# Three regular initial observations are impossible in the real quadratic reverse flag

Use the ten physical signed reads from the [quadratic adjoint
reduction](../dirk13-real-seventeen-quadratic-adjoint-flag/README.md).
Normalize its true first nonzero reflected clock to one and its
first head to d₁/v₁=1/2 by scaling Y,N,d. The only additional
clock restriction needed in this note is the following at Y=0:

    all physical (v,d_head) pairs there lie on ONE line
    containing no nonzero purely scalar vector.

It is automatic for the actual tableau: H(c)∈F₇=F₆+CF₆ implies
bH(c)=d_head R₅(1−c), since b·F₆⊂M₆=d_head P₄.
The [fixed Radau polynomial](../dirk13-real-seventeen-terminal-must-miss-one/README.md)
has H(1)≠0. Hence vH(1)=d_head R₅(0) at every such row even if
R₅(0)=0, giving the asserted line. This does not assert a true
origin row in the reflected chronology. The original total
functional gives zero sums on d_head and Y d_head and true
nonzero scalar moments; at least seven scalar labels are required.

Use reversible same-clock shears or merely compress earlier
proportional feature lines as in the [fixed-pair chronology](../dirk13-real-seventeen-fixed-quadratic-support/README.md).
If the first three independent observations are regular with fresh
distinct clocks 1,t,u, this branch is impossible over the reals,
whether t or u is zero or not. No ordering or grid assumption on
the proper clock numbers is made.

## Zero clock and same-site guards before the fourth

A completed physical plane at a proper z with at most THREE
distinct scalar sample labels on its prefix is impossible. Let
S be its other scalar labels. The actual scalar test
P=(Y−z)∏_{s∈S}(Y−s)² has degree ≤5, input zero everywhere
through the plane. Comparing the two independent outputs gives
JP(z)=0, whereas substitution Y=zv shows a strict constant-sign
integral on (0,1), regardless of the signs of the numerical nodes.
At zero no plane is possible by the displayed line property.
Irrelevant or proportional observations do not count a new line.

At each of the first three regular sites the head is nonzero:
a fresh proper scalar with zero head would have its incoming
taps from the at most two prior nonzero-head sites killed separately
by the nested reads of degrees 0,1. Only its own scalar would
remain, with incompatible diagonals x and x/2 from the first
two scalar reads. A fresh zero with zero head would be purely
scalar and is forbidden. Write the first two slopes
g₁=1/2,g₂=1/2+a(t−1), third g₃=1/2+a(u−1)+d(u−1)(u−t).
Here d denotes this ordinary second Newton slope, NOT the full
quadratic-head column.

Use the prior fixed-pair definitions
J=1+2a(t−1), A=2td−2a+1, H=td−a+d,
B=6tad+td−6a²−2ad+3a+d,
F=t²d+6tad−ta−2td−6a²−2ad+7a+d−2,
P=t²d²−2tad−6td²+a²+6ad+d²−4d, W_j=jP+4dA.
The exact third constraint is 2u dF=AB. With dF≠0 the literal
third head satisfies 4dF²g₃=−J W₃ A², so J,W₃,A are nonzero.
The source proves these identities with numerical earlier clocks
arbitrary. Its displayed finite-grid elimination of exceptional
pivots is NOT used here.

If d=0 then J≠0 and AB=0 give a=0 or 1/2, i.e. an initial
monomial. For d≠0,F=0,t≠0 the same integration gives A=0 or
B=0; substituting a=td+1/2 gives −t(2d−1)²/2 for F; or the
d-resultant of F,B is 2(t+1−2a)J, then F at a=(t+1)/2 equals
2t²(2d−1). Thus it is the Y²/2 initialization. If t=0,
J=A=1−2a≠0 and B=A(3a+d); F=B=0 would give d=−3a and
F=−2A, impossible. These checks also cover third clock u=0;
when u=0 its physical head equals A/2, nonzero.

For a monomial initialization d_head=vY^j/2 on the three
regular clocks, j=0,1,2, interpolation of the degree-one and
degree-two coefficients of Nδ and N(Yδ), δ=d_head−vY^j/2,
gives Nδ=Yδ/(j+1), N(Yδ)=Y²δ/(j+2). Thus a first departure
cannot have a proper clock. If a zero was already seen in the
initialization (necessarily j=0), all later pairs there are
proportional by the line property. If not, a first zero departure
has nonzero head, and the zero input of N(Y²δ) there supplies a
fourth interpolation point for its degree-three coefficient,
forcing N(Y²δ)=Y³δ/(j+3) globally. The last two equations imply
Yδ=0 by the same earliest-coordinate argument. Undoing the
time scale, either sum d_head or sum Yd_head then contradicts a
true nonzero scalar moment (at normalized h, κ=h^(2−j)/2).
This handles negative and repeated clocks and signed zero weights.

## A fourth observation on the nonsingular third initialization

After the three regular samples let S=(Y−1)(Y−t)(Y−u), p the
quadratic head interpolant, and K,D,E,U,C the scalar/cardinal
primitive polynomials in quad.py. A regular fourth Newton slope
β has Kβ²+Dβ+E=0 and Uβ=C; a vertical has K=U=0 (scalar hull
then elimination of its diagonal using two head reads).
The exact fourth square is

    48 J W₃² (K C²+D C U+E U²)=Y²(YP+A H)² dF.

Earlier proper splits are excluded by the degree-five sign test,
and an earlier zero cannot split.

*New zero.* If 0 was not among the three scalar labels, t,u≠0;
AB=2u dF implies B≠0. At X=0, 12 J W₃ U(0)=tHAB and
p(0)U(0)+S(0)C(0)=0. If H≠0 a vertical is impossible and
a regular row's head is p(0)+S(0)C(0)/U(0)=0, forbidden.
On H=0 put a=d(t+1). Then A=1−2d≠0, and
(2td+2d−1)u=−(2d−1)(t+1) shows that t=−1 would force u=0.
The cross-product
3(2td+2d−1)(2t²d−2d+1)K(0)=−8d(2d−1)t²(t+1)²
thus shows K(0)≠0. The ordinary quadratic has discriminant zero
and its sole root is −p(0)/S(0), again giving zero head. These
identities are directly reproduced by zero-fourth.py. All true
coordinates at this clock would therefore be zero or forbidden.

*New proper X.* The fourth square forces X=x=−AH/P. Indeed
P=0 would need H=0 (A≠0), whence P=4d(2d−1); d=1/2 would give
A=0. Thus P,H,x≠0. If W₅≠0 the identity
12 J P W₃ C(x)=−d H A F W₅ makes ε=U(x)/C(x) the safe
reciprocal slope, zero for a true vertical. If W₅=0 set
k=a/d−t, e=5k²+22k+5, d=16/e, x=5(1−k)/4. Put
B₀=40tk+56t+25k²−10k−15, Q₀=32t²+32tk−32t+5k²−10k+5.
Then F e²=−2B₀(k−1)² and 2e g₂=Q₀, so both B₀ and Q₀ are
nonzero. The exact quadratic at x has D²=4KE and
3Q₀e² E=−32B₀(k−1)²≠0. Consequently ε=−D/(2E) works for a
regular finite slope and also for a genuine vertical (K=0
then forces D=0). We never assume K≠0 on this fiber.

Use the actual finite homogeneous fourth pair
(ε,S(x)+εp(x)). Its head is nonzero: at a proper regular row
a zero head would isolate all three earlier head taps by the
three nested reads and leave incompatible x,x/2 on its diagonal.
The former [fixed-pair proof](../dirk13-real-seventeen-fixed-quadratic-support/README.md)
gives the explicit diagonal and incoming taps, without division
by ε. homogeneous.py checks those physical reads and the same
next determinant TWICE, both generically and with the new reciprocal
on W₅=0. For the null pairs f₁=(S+εp,−ε),
f₂=(−(Y−x)p,Y−x) write R_f=Y JM−J(YM),
L_f=T(YM)−Y T(M)+U(YQ)−Y U(Q) for f=(M,Q).
At any next pair vR_f=d_head L_f. Exactly

    20 W₃ W₄ (R₁L₂−R₂L₁)=−P²Y²(Y−1)(Y−t)(Y−u)(Y−x)³.

Every fresh proper label is excluded. If zero has not occurred,
both R_f vanish to order ≥2 at 0; a nonzero head there would
force both L_f(0)=0, raising the determinant multiplicity to at
least three instead of two. A pure scalar at zero is forbidden.
If zero already occurred, it cannot gain a line. The previous
proper labels among 1,t,u are simple determinant roots; a
second independent row would require both matrix columns to
vanish there and hence a multiple root. At x a second line would
force, by comparing the outputs on f₂,Yf₂,Y²f₂ which vanish
on BOTH independent lines and all earlier rows,

    ∫₀ˣ (Y−x)p(Y)Y^j dY=0,     j=0,1,2.

These are scalar degree ≤5 and marked degree ≤3, all genuine.
The interpolating p is nonzero and quadratic or lower; combination
with its own coefficients contradicts the strict sign of
∫₀ˣ(Y−x)p(Y)²dY, valid also for x<0. The extra Y² test is
essential and removes a doubled fourth clock without any grid or
additional eliminant. No further independent direction is possible.
Four labels cannot support the stated quadrature.

Run homogeneous.py and zero-fourth.py with python-flint and the
two sibling interpolation packets. This is the three-regular
chronology component; a first head-only third requires the separate
early-vertical argument.
