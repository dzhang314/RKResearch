# Signed origin quadrature and a six-row live-grade-six DIRK13 prefix

This is a constructive real subcertificate, **not a 17-stage order-13
tableau**. It couples exact signed nine-site order-13 scalar quadrature
to six actual causal DIRK rows. The first weighted nonorigin row has a
genuine nonzero grade-six error; an isotropic live direction allows its
square to pass the order-13 output condition. Neither a Hermite decoder
nor a prescribed reflected live slope enters. The unrestricted real
minimum remains 17–18.

## Signed scalar rule with a nonzero isotropic live direction

Let J_n(X)=P_n^(1,1)(2X−1) and use the degree-seven polynomial

    Q = 3(J_7+4J_6−17 J_5/18)
      = 34320 X^7−84084 X^6+57816 X^5+10230 X^4
        −28200 X^3+11700 X²−1768 X+77.

Its seven roots r_1,…,r_7 are unique in the disjoint open intervals

    (−67,−66)/100, (7,8)/100, (22,23)/100, (42,43)/100,
    (63,64)/100, (81,82)/100, (94,95)/100.

Exact signs at their endpoints give seven roots; degree seven makes
them simple and exhaustive. Neither 0 nor 1 is a root. On the nine
clocks 0,r_1,…,r_7,1 set b_i to the integral on [0,1] of its cardinal
Lagrange polynomial. All moments through degree 12 are exact: divide
by X(X−1)Q and integrate the multiple, whose quotient has degree at
most three; the replay checks orthogonality even through degree four.
The origin weight is 1/49 and the terminal weight is 10/637 by direct
cardinal integration. The same origin weight holds in the pencil
J_7+αJ_6+(23/9−7α/8)J_5, provided the nine sites are distinct. The
proof below uses only the displayed isolated α=4 member.

Let

    h(X)=1716 X^6−4752 X^5+4950 X^4−2400 X³+540 X²−48 X+1,
    L(X)=h(1−X)/7.

Then L(0)=1, L(1)=1/7, and quadrature through degree 12 implies

    ∫ L(X) p(X) dX = p(0)/49      (deg p ≤ 6).

Define the physical vector U at nonorigin weighted stages by
U_i=L(c_i); put U_i=0 at the origin and at every nonweighted stage.
Removing just the origin term from the displayed identity gives

    b · (U p(c)) = 0               (deg p ≤ 6),
    b · U² = 0.

The second equality follows by taking p=L in the first. This is a
genuine nonzero vector: U(1)=1/7. To see that all nine weights and all
eight nonorigin values U_i are nonzero, the eight numbers b_i U_i off
the origin annihilate P_6. They are a common multiple of
1/∏_(j≠i)(c_i−c_j) on those eight sites by Lagrange interpolation and
Vandermonde rank. The multiple is nonzero by the explicit terminal
weight and U(1). The signed form diag(b) is positive definite on
the seven-dimensional evaluated P_6 by exact square quadrature. Its
two-dimensional orthogonal complement is nondegenerate and contains
the isotropic U≠0, hence has signature (1,1). Thus the rule has
exactly eight positive and one negative weights. No positivity of an
arbitrary signed RK tableau is inferred.

## Six actual chronological rows

Choose physical anchor a=r_4. The normalized clocks are

    (0, d, u, v, 1, t) =
    (0, −1/4, 3/5−√6/10, 3/5+√6/10, 1, −1/2).

Multiply the six rows and their clocks by a for physical use, retaining
the scalar weights prescribed above. The origin row is zero. The
single dirty row has d/2 in the origin and diagonal columns. It
satisfies C(2) but its grade-three primitive error is d³/6. At the
first two ghost clocks u,v let W be the ordinary degree-four exact
left Radau rule on 0,u,v, and normalize ghost amplitude h_u=1,
h_v=−W_u/W_v. The dirty tap at every ghost row is β h_i, where
β=u³/[6d(u−d)]. On the first two ghost rows solve the first one/two
nonzero-clock moments for their one/two ghost taps, after subtracting
the known dirty column. The origin tap fixes the row sum. The exact
replay verifies the second moment on the first ghost, equality of the
normalized grade-four primitive errors on both, and all asserted
nonzero denominators.

The weighted anchor taps the three Radau columns with W. Its dirty
and self taps are zero. It has C(5), Ah=0, and the following **nonzero**
normalized primitive/ghost-action errors:

    A c^5−c^6/6 = −1/600,     A(ch)=W_u(u−v).

The actual values at the physical anchor are a^6 and a² times these,
respectively. Each is a well-defined, nonzero multiple of U(a).

The third ghost is after that weighted anchor. Let E_j=A c^(j−1)−c^j/j.
Define L_4 to be the common first-two value of E_4/h, L_5 the affine
interpolant of their E_5/h, and R the affine interpolant of their Ah/h.
At t=−1/2 put k=1/h_t. Solving four moments for the **normalized**
taps a_j=A_tj/h_t on (u,v,1,t), namely

    sum a_j x_j^m = k t^(m+1)/(m+1) − β d^m
                   + [m=3] L_4 + [m=4] L_5(t),    m=1,…,4,

gives affine functions of k. The fifth read Ah/h=R(t), multiplied
by k, is C₂ k²+C₁ k+C₀=0, where

    C₂ = 27/368 + 9√6/46,
    C₁ = −259/230,
    C₀ = −33/14375 + 88√6/14375,
    C₁²−4C₂C₀ = 31/25.

Use k=(−C₁+√31/5)/(2C₂)>0. Again the origin tap fixes the row sum.
The replay constructs all six literal lower-triangular rows and
checks these reads by exact arithmetic in Q(√6,√31). In particular
this is a genuine new ghost clock rather than a split copy. Three
ghost values of E_6/h and A(ch)/h each admit quadratic interpolation.
The weighted anchor selects their separate live coefficients of U.
These are causal low-grade conditions on the prefix, not a claim
that the missing rows already meet them.

## Nonlinear and clock closure of the proposed full flag

The intended 17 physical stages are the nine weighted sites (one is
the origin), seven ghosts and one dirty. The six rows above account
for three of the seven ghosts and two of the nine weighted sites.
Use an h supported on ghosts with h_i=H(c_i), where H is a quartic
or lower degree agreeing with the three explicitly prescribed
nonzero amplitudes, and choose the other ghost sites distinct and
away from its zeros. In these formulas physical clocks are used,
including the scaling by a above. Let Q_G be the monic seven-ghost
hull. Take g_i=1/[h_i Q_G'(c_i)] on ghosts, g_dirty=0; on the weighted
support allow any g with g·(U p(c))=0 for deg p≤3. One can always
satisfy that last condition, e.g. by zero weighted components, though
the high causal constraints can demand a more specific choice.

For d≤2 set D_d=0; let e be the dirty coordinate and P_j degree ≤j.
Use the following pure error spaces:

    D_3 = span(e),
    D_4 = span(e) + h P_0(c),
    D_5 = span(e) + h P_1(c),
    D_6 = span(e) + h P_2(c) + span(U).

For 7≤d≤12, D_d consists of vectors vanishing at the origin
annihilated by b c^k for 0≤k≤12−d and g c^k for 0≤k≤9−d (empty
when d≥10). These spaces are increasing and C=c· maps D_d into
D_(d+1). At the only junction that needs checking, d=6, the weighted
tests for U follow from b U perpendicular to P_6; the g tests on U
follow from the choice of g. On ghost terms, g_i h_i is precisely the
leading-coefficient functional of interpolation at the seven sites.
The required moment powers have degree at most five after allowing
the extra factor c. The dirty coordinate is invisible to both rows.

For d+f≤12 the coordinatewise product D_d D_f is in D_(d+f).
Below grade ten, every product involving the dirty direction is
invisible to b,g (D_3² remains in span(e)). The only extra ghost
products are D_4² and D_4 D_5, at grades eight and nine. After the g
test these are the same barycentric leading-coefficient functional
on H times a polynomial of degree at most one, and hence are zero.
All weighted products with one factor of grade at most five vanish
pointwise; all mixed U times dirty or ghost terms also vanish
pointwise. The sole remaining weighted product is D_6² at grade
twelve, where the only test is b and the U² contribution vanishes by
the exact isotropy identity. There is no forgotten g-test at grade
twelve.

To turn this architecture into a full certificate one still needs
an actual causal A on the remaining eleven rows, with A1=c,
E_j∈D_j and A D_j⊂D_(j+1) throughout the relevant range. Given
those, A integrates the leading monomial with a pure error in the
next space, and clock padding and the proven product closure give
the actual normalized rooted stage profiles by induction. The
output moment then gives all ordinary order-13 conditions. The
present prefix pays E_1…E_6 and the low actions e→D_4, h→D_5 and
ch→D_6 on its six rows, with no assertion about the subsequent
causal extension or exact RK order.

Run `python3 -B replay.py` with SymPy.
