# First-five reverse cubic gate, one exact repair, and the next failed scalar test

This is a conditional high-action test of the signed-origin
17-slot flag defined in [README](README.md), not an unrestricted
DIRK13 obstruction. The exact [ten-row low bank](EXTENSION.md)
still passes all of its stated local checks. Its frozen first
five ghosts fail the first high-action gate below, independently
of the remaining ghost clocks. A movable fifth ghost can pay that
first gate exactly, even with all seven ghost clocks real.
The particular repaired branch fails a different scalar test,
so no full order-13 Tableau is claimed.

## The actual reverse cubic is nonzero and has the ghost profile g

Assume all the missing primitive birth and action conditions of
the proposed flag, with distinct nine weighted and seven ghost
clocks. Set y=1−c, W_k=b y^k, and

    G = Aᵀ W_2 − W_3/3.

The order-13 scalar moments and primitive births give
G·c^j=0 for j=0,…,9 by integration by parts. Indeed
A c^j−c^(j+1)/(j+1) belongs to D_(j+1), and W_2
annihilates that space: the low weighted projection is zero except
for U at grade six, and the high weighted moment list includes
degree two up to grade ten.

The last three action requirements give

    Aᵀ W_0 − W_1       ∈ span(b P_1(c), e_origin),
    Aᵀ W_1 − W_2/2     ∈ span(b P_2(c), e_origin),
    G                  ∈ span(b P_3(c), g, e_origin).

For example, A D_9⊂D_10 and W_2 annihilating D_10
force Aᵀ W_2 to annihilate D_9. The first two displayed
reverse errors are zero: each has enough zero scalar moments
by the same primitive-birth calculation. If b p(c)+λ e_origin
annihilates the scalar inputs through degree deg(p)+1,
pair it with c p(c), whose origin value is zero. Exact
quadrature gives ∫₀¹ X p(X)²=0, forcing p=0, then λ=0.
This uses ordinary real positivity of the fixed integral,
not positivity of all physical b_i.

The last nonzero-weight clock has y=0, since its diagonal otherwise
would be both y and y/2 from these two exact identities. Its
diagonal is zero, so G is zero there. Thus the last weighted clock
is the unique terminal 1, regardless of the ordering of the other
weighted rows. At the preceding weighted row, D(2) gives diagonal
y/2 (the terminal contributes zero to W_1). Hence its actual G
entry is b_i y_i³/6≠0. In particular the g coefficient in the
third displayed span is nonzero: otherwise G would be supported
only on the nine weighted clocks and its nine scalar moments
would force G=0 by Vandermonde. Therefore on the seven ghosts
G is a common nonzero multiple of the prescribed g_i, and its
dirty coordinate is zero.

## Scalar gates left after eliminating weighted g values

The third span also gives G·(U c^j)=0 for j=0,…,3. The b P_3
part is killed by b U perpendicular to P_6; g was required to
pay these moments, and U has zero origin component. For j=1,2,3,
subtract these tests from the scalar moments against L(c)c^j.
The two profiles coincide on every nonorigin weighted site and
the origin contribution vanishes by c^j. Thus on the ghost clocks

    sum g_i c_i L(c_i) c_i^k = 0,    k=0,1,2.

Here g_i=1/(H(c_i) Q_G'(c_i)). The leading-coefficient formula
and Vandermonde imply that the seven values c_i L(c_i)/H(c_i)
interpolate a polynomial of degree at most three: the annihilated
space has dimension four, and all cubic values lie in it since
3+2≤5. On the normalized clocks z=c/a this is precisely cubic
interpolation of z L(a z)/H_norm(z) as well.

Independently, XQ and X²Q vanish on all weighted sites except
possibly terminal 1, where G is zero. The scalar moments give

    sum_ghost g_i c_i Q(c_i) = 0,     sum_ghost g_i c_i² Q(c_i) = 0.

One more necessary sum is against Q/Q(0)−L: this polynomial is
zero at the origin and equals −U at each proper weighted site.
The scalar moment and the G·U test therefore give

    sum_ghost g_i [Q(c_i)/Q(0)−L(c_i)] = 0.

All these tests retain actual physical ghost values; no
particular weighted g was assumed.

## Exact frozen failure and an exact repair of the first gate

For the first five ghosts of the ten-row bank, the normalized
fourth divided difference of z L(a z)/H_norm(z) lies in
(−6.893,−6.892). The strict sign uses an exact rational sign
bracket for the anchor and the earlier outward-rounded intervals.
No choices of the final two distinct ghosts or any weighted tail
can repair *this frozen five-row prefix* within the stated flag.

Now keep only the first four ghost rows. Let P be the cubic
interpolant of their z L(a z)/H_norm(z) values and write
J(z)=z L(a z). A movable fifth clock must have inverse amplitude
k=P(z)/J(z). In the notation of the fifth-row construction,
let a0, a1, n be the five-old-site moment solves, let
ell be its action pivot, and write its self tap as
lambda=(C0+k C1)/ell. The remaining Ah read multiplied by k
gives the following exact polynomial after substituting k and
clearing J² ell:

    P ell [J(h·a0−R)+P h·a1] + (J C0+P C1)(P h·n+J).

All these terms are polynomials in the moving z, with already
fixed real algebraic coefficients. The replay checks opposite
strict signs at 0.025465798728 and 0.025465798729, as well as
J,P,ell nonzero throughout the bracket. Hence some real clock
there pays both genuine low reads and the cubic-fit requirement.
No output equality is inferred from an approximate root.
The five resulting amplitudes fix a quartic H_norm. The
polynomial J−H_norm P vanishes at their five distinct clocks
**by construction**, and its quotient by their monic hull is
quadratic. Its discriminant is positive, and the two roots are
in (0.604,0.606) and (1.141,1.142). These are different from the
first five, nonzero, and have nonzero H_norm. Thus all seven
ghost values pay the entire cubic interpolation gate. In this
branch H_norm(0) and H_norm(1) are nonzero, so the last two low
rows can again use the Vandermonde construction.

However, even this branch has the separate sum against XQ
strictly negative (in (−63,−62) using the normalized ghost
barycentric functional). The physical functional changes it only
by the common nonzero scale a^(−6). This branch is still not a
complete high flag. This calculation does not rule out other
fifth branches or variation of the anchor along the signed
Jacobi pencil.

Run `python3 -B adjoint_gate.py` after the first two packets. Its
rounding is exact rational outward arithmetic; it uses no
floating-point root acceptance.
