# Tilt the live grade-six generator and eliminate the seven-ghost low bank

This is a direct signed-origin real flag. It is not a Hermite
decoder chart, and it does not assert a complete real order-13
tableau. It gives an exact scalar/low-row reduction and an actual
six-physical-row prefix in a useful specialization. Later high
causal conditions remain obligations.

## The shared live generator is allowed to have ghost entries

Keep the nine weighted sites and U from [README](README.md), with
the two-parameter degree-twelve quadrature of [GAMMA](GAMMA.md).
Let h_i=H(c_i) on seven distinct nonzero ghost clocks, with H
quartic or lower and all these values nonzero; set h=0 on weighted
sites and the dirty axis. Put V=U+v, where v is supported only
on ghosts. Replace the previous grade-six space by

    D_6 = span(e_dirty) + h P_2(c) + span(V).

Leave the lower spaces unchanged and keep the same high weighted
and g moment ranges. On ghosts use g_i=1/[H(c_i) B_g'(c_i)],
where B_g is their physical hull, and let g_dirty=0. Require

    g·(V c^k)=0  for k=0,1,2,3.

These are exactly the four g-tests needed for D_6⊂D_7 and C D_6⊂D_7.
The hP_2 terms still pay by barycentric leading-coefficient
annihilation through degree five, and the weighted moment tests
use b V=b U and b U⊥P_6. The dirty component is zero in both
functionals. Adding any hP_2 vector to V changes neither the
space nor these four g-tests.

No nonlinear test is lost. Below grade ten, products involving
V can only be D_3 times D_6; the dirty direction and V have
disjoint support. Products h times V first occur at grade ten,
where there is no g-test and their weighted projection is zero.
Products V² first occur at grade twelve, where only b tests,
and b·V²=b·U²=0. The previous h² and h²c ghost tests at grades
eight and nine are unchanged. Thus the same clock and product
induction remains valid once all actual linear causal actions
and births are paid.

## Fixing the genuine reverse cubic and all four released entries

By the high flag and literal birth conditions the actual reverse
cubic G=Aᵀ[b(1−c)²]−b(1−c)³/3 is nonzero, kills P_9, is zero
at the terminal and on the dirty axis, and is proportional to
g on the seven ghosts; see [ADJOINT](ADJOINT.md). The proof of
the two lower exact adjoints is unaffected by the tilt.

Given the prescribed ghost g entries, there is exactly one
candidate g vector with g_terminal=g_dirty=0 killing P_9,
provided the two scalar equations

    sum_ghost g_i c_i Q(c_i)=0,
    sum_ghost g_i c_i² Q(c_i)=0

hold. Indeed, for each of the eight nonterminal weighted
sites w (origin and the seven roots of Q), set

    g_w = −sum_ghost g_i ell_w(c_i),

where ell_w is the cardinal polynomial at w on those eight
sites (hull XQ, degree eight). This pays P_7. Dividing any
degree-eight or degree-nine test by XQ proves both necessity
and sufficiency of the two displayed remaining equations.
There is no extra arbitrary weighted g, and no use of the
terminal entry as a free parameter. If an eventual tableau
pays the high flag, its actual G equals sigma times this g:
the difference vanishes on ghosts and kills P_9 on at most
nine weighted labels.

At least two proper weighted g values are nonzero. Otherwise
g would be supported on at most seven ghost, one origin and one
proper weighted labels, contradicted by the P_9 Vandermonde
tests. Choose one proper site j different from the prebuilt
anchor to be last proper. Its necessary actual scale is

    sigma = b_j (1−c_j)^3 / (6 g_j).

Here b_j, 1−c_j and g_j are all nonzero on the stated guard.
The upper row assembly must enforce this scale, together
with the two true lower reverse adjoints. Merely computing
the candidate g does not already assert that the actual Aᵀ
equals these rows.

For fixed clocks, H and Q satisfying the two scalar equations,
there is a unique class of ghost releases v modulo hP_2 that
pays the four g·(V c^k) tests. The ghost matrix has four
independent Vandermonde rows (the g_i are live), with kernel
dimension three; hP_2 is in that kernel by barycentric
annihilation. Fix the gauge v=0 on the first three distinct
ghosts. The four remaining entries are then an ordinary
four-by-four Vandermonde solve.

An equivalent compact expression, useful for actual construction,
uses a physical cubic P specified by

    P(c_j)=c_j L(c_j)/H(c_j)       at the first three ghosts,
    P(0)=−B_g(0) sum_ghost g_i Q(c_i)/Q(0).

Then at every ghost put

    v_i = L(c_i) − H(c_i) P(c_i)/c_i.

For powers 1,2,3, the g moments of L−v reduce to the barycentric
moments of P times a polynomial of degree at most two. At
power zero, partial fractions for 1/B_g give
sum_i [P(c_i)/c_i]/B_g'(c_i)=−P(0)/B_g(0). This gives the
third (endpoint) scalar condition against Q/Q(0)−(L−v).
It is equivalent to G·V=0 after using the constructed g's
scalar annihilation. In normalized clocks z=c/a, the same
formula is P_norm(z)=P(a z)/a, B_g is replaced by its normalized
hull, and the normalized ghost g_i are used; the common factor
a^(−6) cancels.

The earlier fixed-U Jacobi divisibility does **not** apply
to this released generator. The first cubic fits X(L−v)/H
as a ghost profile, not X times a fixed degree-six polynomial.
The two XQ and X²Q scalar costs survive. No proof here
excludes another necessary high-action constraint.

## Four exact scalar residuals for the tilted low bank

Retain a normalized early prefix with origin, dirty, two
ghosts, weighted anchor 1 and third ghost. The six-row positive
prefix in [README](README.md) is one option; the factor-H
prefix below is another. Its physical scaling is c=a z and
A=a A_norm. The first three ghost entries of v are set to zero
by gauge. The existing rows provide a constant E4/h, an affine
E5/h, an affine R=Ah/h, and quadratics E6/h=E and A(zh)/h=S
interpolated on those three ghosts. Let lambda and nu be the
normalized anchor E6 and A(zh) values divided by U(a)=L(a).
They are both nonzero on the early guards. In physical units
their coefficients are scaled by a^6 and a² respectively.

At any new ghost, the two allowed reads are

    E6/h = E(z) + lambda v_i/h_i,
    A(zh)/h = S(z) + nu v_i/h_i.

They are coupled by one shared v_i. If not yet selected
by the reverse solve, they amount to just one quadratic
shape for A(zh)−(nu/lambda)E6 after dividing by h.
Compared to the untilted flag this releases one independent
read on each of ghosts 4,5,6,7, exactly four scalar ghost
directions modulo hP_2. The released entries are not two
independent numerical errors at the same site. Once v is fixed
by the high moment equations, both reads must be met by the
actual row.

For an order of operations, choose distinct normalized clocks
z_1,…,z_7 (first three given), and h_4,h_5 to define H_norm by
the first five values. Require H_norm(0), H_norm(1) and all h_i
nonzero, and choose physical anchor a≠0 with L(a)≠0. Write

    T0=(80/21)J_6,   T1=(13/3)J_5,
    Q^j(X)=X Tj(X) − a Tj(a)L(X)/L(a),   j=0,1.

Then Q=Q^0+gamma Q^1 already has the mandatory root a, and
its constant part determines alpha in the normalized Jacobi
family. On the open chart where sum_ghost g_i c_i Q^1(c_i)
is nonzero, solve the XQ equation for gamma. The X²Q
equation is one remaining scalar residual. Do **not** divide by
a zero pivot: if the first linear gamma coefficient vanishes,
test its constant term, and use the second equation as pivot
if available; if both coefficients vanish, both constant
terms must vanish and gamma remains free. In the alternative
unanchored two-by-two alpha/gamma solve, a zero determinant
likewise requires reducing the affine system to its true
rank, not using Cramer's rule. Real simple weighted roots,
distinctness and the live terminal must be checked after
any such scalar reduction.

Recover the four v entries as above. For ghost i≥4 let
m_j (j=1,…,5) be the normalized power reads after subtracting
the known beta z_dirty^j contribution; these come from
C(2), E3=0, the E4 and E5 shapes, and the stated E6/h.
The identity involving z H_norm fixes the unique normalized
anchor tap:

    a_anchor = (sum_(j=1)^5 H_(j−1) m_j − S(z_i) − nu v_i/h_i)/H_norm(1).

After subtracting this coefficient from each m_j, call the result
m'_j. The read Ah/h determines

    m'_0 = (R(z_i)−sum_(j=1)^4 H_j m'_j)/H_norm(0).

All remaining nonzero nodal sources are the i accessible ghost
clocks. With their monic hull B_i, the functional m'_0,…,m'_5
is realizable by actual taps exactly when it annihilates
B_i P_(5−i). This is the polynomial-division/Vandermonde
description of the kernel of evaluation, with no assumption of
a near-zero residual. There are two scalar equations at i=4,
one at i=5, and none at i=6,7. At six ghosts solve the Vandermonde
system; at seven use any six sources and set the remaining tap
to zero, or retain that extra linear direction. The origin
tap fixes the physical row sum. Thus with the single remaining
weighted scalar equation, there are four explicit scalar
equations before a genuine ten-row tilted low bank. This
reduction does not solve the later seven weighted rows.

## A special exact six-row prefix with H dividing Q

If the physical H is a quartic factor of Q, both scalar
equations auto-pay: XQ/H and X²Q/H have degrees four and five,
and the barycentric leading test kills both. The computed g
is exactly the (scaled, if H not monic) barycentric functional
on the seven ghosts plus the four proper weighted roots of H.
On a selected weighted root r of H,

    g_r = 1/[H'(r) B_g(r)].

All other weighted g values are zero, including the origin
and terminal. The endpoint sum of g_i Q(c_i)/Q(0) vanishes too,
as Q/H has degree three. The cubic P has P(0)=0, so the release
simplifies to v_i=L(c_i)−H(c_i) P_2(c_i), with P_2 fixed by the
first three ghosts. In particular no released row value depends
on the last two ghost clock positions in this subchart.

For an actual six-row example take gamma=0 and alpha in
(−6.8420671,−6.8420670). The seven proper roots are uniquely
ordered in the rational brackets checked by tilt_factor_prefix.py.
Use proper root 5 as the physical anchor a, and use roots
1,2,4,6 for H, scaled so H(a u)=1 for the first normalized
Radau clock u. The exact interval replay proves strict opposite
signs of H(a v)−h_v at the two alpha endpoints and all
denominators nonzero on the common intervals. Continuous
simple-root labels and the intermediate value theorem
therefore produce an exact alpha for which the two old
ghost amplitudes agree. No approximate equality is used.

The same exact tests give a third ghost z in (0.11617,0.11619)
with amplitude between −0.41 and −0.38, by the opposite
signs of its actual Ah/h affine read. The dirty and all three
ghost clocks avoid every weighted site. The four power reads
on its four nonzero sources give literal causal taps; the dirty
tap and row sum complete the row. This changes the third clock
and amplitude of the initial positive example but retains
the first two Radau ghosts, the live anchor and their exact
primitive errors. The first three releases are zero in the
above gauge.

The non-anchor sixth proper root lies in (1.073,1.075),
differs from the terminal 1, and is a simple root of H.
It is a valid planned last proper G pivot: b_r is nonzero
by the signed cardinal argument, and g_r is nonzero as long
as each subsequently chosen ghost avoids it (already checked
for the first three). The actual sigma ratio is therefore
well-defined on that remaining distinctness guard. The
particular six-row certificate is not evidence that those
subsequent rows or high actions already extend.

Run `python3 -B tilt_factor_prefix.py` with SymPy after extension.py.
All root and amplitude sign brackets use exact outward rational
arithmetic.
