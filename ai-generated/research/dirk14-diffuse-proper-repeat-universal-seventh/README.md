# No separated seventh after the nonflat proper-repeat four-mark flag

This is a real causal low-flag theorem, with no fixed coefficients
and no scalar weight sign assumption. It applies once the nonflat
repeat has been localized immediately after the fourth proper
clock, both diagonals there zero. It closes the separated
seventh in this chart even though the six-row prefix is
attainable. It does not settle an origin repeat, later repeated
entries, a different flag, or an unrestricted DIRK stage bound.

Use chronological distinct clocks (0,x1,x2,x3,v), with v nonzero,
then a repeat of v with different height. The polynomial
primitive J always vanishes at zero. The given exact equations
on the true rows are

    Ahat p = Jp + h T(p)       (p in P_5)
    Ahat(h X^j) = h R_j        (j=0,1,2).

Here T(1)=T(X)=0,T(X^2)=1; the ratios T(X^i) have degree at most
i-2, and R_j at most j+1. The four first proper heights are live.
The first and second occurrences of v have zero diagonal.
Let M4 be the monic hull of (0,x1,x2,x3), p0 their degree-at-most
three height interpolant, and U=R0-T(p0). The only additional
nondegeneracy needed here is beta!=0 in

    Jp0=p0 U+beta M4.

This is the literal previous marked identity at the four
earlier distinct nodes. In the four-mark positivity argument it
is the branch complementary to the monomial trap. In particular
n=[X^3]p0!=0 and beta=n(1/4-U'). The derivative at zero gives
beta M4'(0)=-p0'(0)U(0), so p0'(0) is also live. No separate
assumption on 1+U' is made.

## The forced shape at the nonflat repeat

Let h_v denote the first height at v. If w0,w1 denote the
ordinary and repeated actual rows with the repeated scalar
v donors pooled, compare them using

    Q=w0-h_v(w1-w0)/(h_repeat-h_v).

The true scalar equations make this quadrature exact through
degree five over [0,v]. Comparing the actual marked reads
makes its h,Xh,X^2h moments zero: the repeated diagonal is
zero, so the change in normalized height exactly cancels the
two rows without a residual self contribution. Let M=(X-v)M4
and p=p0+alpha M4 interpolate all five old scalar heights,
where alpha=[X^4]p. Then

    JM(v)=Jp(v)=J(Xp)(v)=0.

Indeed the first is exactness on the donor hull, and the
other two are the actual marked moments on polynomials of
degrees four and five. These imply J^2 M4(v)=J^2 p(v)=0,
and hence J^2 p0(v)=0.

Define

    U1=R1-T(Xp0-n M4),   W=XU-U1+n T(M4).

The earlier marked reads imply J^2 p0=p0 W+M4 B_b with
B_b affine. At the first v its diagonal is zero, so
the actual h and Xh reads on the earlier scalar donors
give J^2 p0(v)=h_v W(v); here also JM4(v)=-h_v T(M4)(v)
by the true scalar read. We already have J^2 p0(v)=0,
so both W(v)=0 and B_b(v)=0. Factor X-v from the two
polynomials, then use beta M4=Jp0-U p0. This gives

    J^2 p0=(X-v)(p0 ell+k Jp0)

with ell affine and k constant. At zero the X and X^2
coefficients force ell=-k X/2, because p0'(0) and v
are nonzero. Comparing the leading coefficient gives
k=-1/5, and the next two coefficients give the universal
earlier height shape

    p0=n X P2,     P2=X^2-vX+v^2/5.
    W=(X-v)W1,    W1=X/10-U/5.

The derivation did not choose scalar sites or discard a
singular affine slope. The actual repeated height difference
can be any live value; it never enters the next two equations.

## Eliminate the next physical height without a pivot loss

Let Y be a proposed new clock distinct from all roots of M
and H its actual proposed height. Set P_j to the polynomial
remainder of X^j p modulo M, so P_0=p. These fit the marked
inputs at every earlier distinct coordinate. Relative to
P_j, the old repeated donor has surplus v^j times the old
surplus for h, and the new self has surplus H Y^j-P_j(Y).
Subtract v^j times the true unpadded h equation from the
true j-mark; this eliminates the old repeat's tap without
a division. Put V_j=P_j-v^j p, L_j=R_j-v^j R0-T(V_j),
and T_M=T(M). The new diagonal obeys d M=JM+H T_M
by the actual scalar read. The two necessary equations are

    M (H L_j - J V_j)
       - (JM+H T_M) (H(Y^j-v^j)-V_j)=0,    j=1,2,

all polynomials evaluated at Y. In particular the j=1
equation is A H^2+B H+C=0 with, writing q=X-v and V=V_1,

    V=q p0,
    A=-T_M q, B=M L_1-JM q+T_M V, C=JM V-M JV.

The identity V=q p0 follows from P_1=Xp-alpha M. Further
V_2-(X+v)V is a constant multiple of M by remainder
interpolation. Subtracting (Y+v) times the j=1 equation
from j=2 and cancelling M(Y) gives a *linear* equation

    H L(Y)+J^2 V(Y)=0,

where L=R2-(X+v)R1+v X R0-T((X+v)V)+(X+v)T(V).
Indeed J((X+v)V)=(X+v)JV-J^2V; the constant multiple of
M in V_2 cancels against the scalar diagonal terms.
Since J^2V=n X^3(X-v)^3/30, its value is nonzero at
a separated Y. Any solution thus has L(Y)!=0.

For clarity, the exact actual ratios in these equations
are the following short polynomials. Write lambda=1+U',
lambda2=1+2U', and

    Phi=(3X-v)U/10-X^2/15+v X/20.
    L_1=q(6U/5-X/10).
    L=q((2/5)(2X-v)U+X(6v-7X)/30).
    T_M=q[U^2-(lambda q+U)W1+lambda2 Phi]/beta.

To identify L_1, use the earlier actual marked values
p0 L_1=JV at x1,x2,x3 and the replayed division
JV-p0 L_1=(6 beta/5)q M4. Degree two and three distinct
live samples establish equality. L has degree three;
at all four proper sites its actual value has h L=-J^2V
by the same linear combination of true scalar and marked
reads on the five distinct rows. The displayed L meets
these samples: at v both sides vanish, and the check at
x1,x2,x3 uses the replayed division of J^2V+p0 L by M4.

To identify T_M, note on x1,x2,x3 that
JM4=-p0 T(M4), lambda W=U^2-beta T(M4) and
beta J^2 M4=lambda2 J^3 p0-U J^2 p0. The latter
is two primitives of beta M4=Jp0-U p0; the former follows
by one primitive and interpolation of degree two. Also
J^3p0/(p0 q)=Phi at these earlier proper sites, by the
replayed polynomial identity with P2. Then
JM=q JM4-J^2M4 gives the displayed value of T_M there.
At v both the actual T_M and formula are zero (JM(v)=0
and h_v live), so degree three fixes the polynomial.

Finally remove H using the actual linear equation. A
necessary polynomial identity at Y is

    A (J^2 V)^2 - B L (J^2 V) + C L^2 = 0.

Substituting the displayed actual polynomials gives exactly

    -beta M^2 X^2(X-v)^4/30.

This identity is a coefficient calculation in the free
parameters v,n,U(0),U', and is replayed directly from
rational polynomials. It is nonzero at a separated Y by
beta!=0. There is therefore no separated seventh row,
including at a zero quadratic leading coefficient or a
zero proposed new height. The positive sixth does not
contradict this restriction: its clock was already in M.

Replay with Python and SymPy:

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS
