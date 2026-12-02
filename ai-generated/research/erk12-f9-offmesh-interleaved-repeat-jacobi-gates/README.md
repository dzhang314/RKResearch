# Exact Jacobi and penultimate conditions for the unequal interleaved F9 repeat

This is a conditional high completion and an exact reduction, not an
order-twelve tableau. In the [unequal interleaved repeat](../erk12-f9-offmesh-interleaved-repeat-eleven)
with actual quartic cofactor span \(D P_2\), consider the next branch whose
fifth cofactor span is \(P_4\) and which has no pure-old word through five.
An order-twelve tableau in this branch must have its missing forward
contact at one of **five interior Jacobi roots**, regardless of signed
scalar masses. At each such contact the old-trace compatibility can be eliminated by
an additional cardinal equation. The regular problem then has one exact
early-fifth condition, one exact linear moment contact, and one genuine
penultimate condition.
The high conditions are sufficient once the stated original lower
and physical donor ranks are paid.

Here \(P_j\) denotes polynomials of degree at most \(j\). For the high proof,
\(T\) is the physical reflected scalar clock. Write \(a=1-\rho\),
\(k=(1+a)/2\), \(X=1-T\), and
\[
       P(T)=K_\rho(1-T)=2(1-T)(a-T)(k-T).
\]
The real nine-stage forward bank has its literal three contacts
\(X=0,\rho/2,\rho\), its degree-four decoder, and real size-six source
space \(H_6=K_\rho\langle1,(2X/\rho-1)^2\rangle\).
The scalar rule has nine distinct regulars with last two \(v,w\) in
actual reverse chronological order, then terminal \(k,1\).
Its eleven distinct sites exclude \(a\), all cardinal numerators and
weights are nonzero, and it integrates through degree eleven.
There are an equal signed old origin pair and an equal signed old
nonzero pair with \(T=b\) before the genuine scalar mate \(b\). The
mate and retained old row need not have equal profiles. Each pair
has equal original reverse words, so its signed recipient terms
cancel exactly. On each regular \(T_i\) use the genuine normalized
\(\gamma_i\propto g_i(T_i-a)\), where \(g_i\) is its actual cardinal
numerator. The true source weight identity is
\[
 \frac{\lambda_i P(T_i)}{\gamma_i}=
       \frac{\text{one nonzero constant}}{E_9'(T_i)},\qquad
       E_9(Z)=\prod_{i=1}^9(Z-T_i).
\]
All stage and fold assumptions are for these original physical rows,
not abstract replacement sites.

## 1. The two-contact restriction and one actual penultimate test

Assume every original word discrepancy through length \(j\le5\),
multiplied by \(\gamma_i\) on the regulars, is the restriction
of a polynomial in \(P_{j-1}\). At length one all errors vanish.
Assume that the nominal-zero words through length five span \(P_4\)
in this representation, and their actual old \(b\)-value is
\[
                   p\longmapsto \ell p(b)+\nu p(\mu).
\tag{1}
\]
Their old-origin value is zero. Here \(\mu\) is in physical clock
coordinates; (1) is valid even if \(\mu\) happens to meet a site.
The derivation of (1) from the true unequal repeat is below.
For necessity of the high conditions no additional prefix rank
or sign hypothesis is used.

For \(h\in H_6\), let \(\xi_h\) be the actual backward row with
source weights \(\lambda_i h(1-T_i)\), reduced on the equal
old pairs. Its coefficient on the old \(b\) is \(z_h\).
Let \(L_i\in P_8\) be the true Lagrange cardinal of the nine
regulars. Set
\[
 B_i=\gamma_i\bigl(\ell\,{\bf1}_{T_i=b}+\nu L_i(\mu)\bigr).
\]
The top order necessity uses the original size-six bottoms
and six reverse clock/unary contexts, as derived by the
[original tree expansion](../erk12-f9-offmesh-half-terminal-full-fifth-veto).
In particular, on every genuine nominal-zero profile through
five the high backward row is zero. On regulars this forces
\[
       \xi_h(i)=\lambda_i P(T_i)q_h(T_i)-z_h B_i,
                         \qquad q_h\in P_3 .
\tag{2}
\]
Indeed (1) represents the old contribution by exactly these
cardinals. The orthogonal complement of \(P_4\) in the
weighted nine-site pairing is \(P_3\): the displayed leading
coefficient identity kills products of degree at most seven,
and the dimensions agree by distinctness and nonzero weights.

Let \(J_h(T)=\int_0^{1-T}h(X)\,dX\), \(U_h=Pq_h\). Genuine
high testing on the pure powers \(T,T^2,\ldots,T^5\) yields,
for every \(p\in P_4\),
\[
 \int_0^1 T p(T)(U_h-J_h)(T)\,dT
       =z_h \left(\sum_i B_i T_i p(T_i)-b p(b)\right).
\tag{3}
\]
Here the two terminal sites contribute zero to \(U_h\), the
old origin vanishes on those positive powers, and the full
scalar rule is exact for the left pure product degrees
\(3+3+5\le11\) and \(6+5\le11\). Integrating the
true right primitive by Fubini gives \(J_h\) with its stated
sign. Thus (3) uses genuine rooted orders and not presumed
positivity of discrete weights.

With weight \(T(1-T)\), let \(S\in P_4\) be the Riesz
representative of the negative functional in parentheses in
(3). This is unique by positive continuous Gram.
Let \(J\) denote the monic degree-five polynomial orthogonal
to \(P_4\) for the same weight. Both \(U_h\) and \(J_h\)
vanish at 1, and their degrees are at most six. Thus
\[
 U_h-J_h=(T-1)(d_h J+z_h S).
\tag{4}
\]
This statement works with signed discrete weights.

Put \(h_0=K_\rho\), \(h_1=(2X/\rho-1)^2K_\rho\),
\(h_*=h_1-h_0/3\). Direct polynomial integration gives
\[
 J_0(T)=\frac{(1-T)^2(T-a)^2}{2},\qquad
 J_*(T)=\frac{P(T)^2}{3\rho^2}.
\tag{5}
\]
At the two other physical contacts \(a,k\), \(U_h=0\).
For \(h_*\) the two equations on \((d_*,z_*)\) are
homogeneous. Both coefficients cannot vanish: (2) would
make the column of the last regular \(w\) equal to
\(\lambda_w P(w)^2/(3\rho^2)\ne0\), while actual causal
strictness and the zero source weights at \(k,1\) make that
column zero. Therefore the two-row matrix with rows
\((J(a),S(a)),(J(k),S(k))\) is singular. For \(h_0\)
it has a right-hand side zero at \(a\) and nonzero at \(k\);
the nonzero factors \((a-1),(k-1)\) have already been
divided. This is possible only if its entire first row is
zero:
\[
                            J(a)=S(a)=0 .
\tag{6}
\]
Explicitly
\[
 J(T)=\frac{(2T-1)(66T^4-132T^3+84T^2-18T+1)}{132}.
\]
It has five simple roots in \((0,1)\). None has
\(J((1+a)/2)=0\): the exact resultant in the replay is
\(314531/1789771561528190828544\).
In particular the exterior missing contact of the exact
order-eleven control cannot give this route to order twelve.

Under (6), define
\[
 \begin{split}
 U_0^0(T)&=J_0(T)
       -\frac{J_0(k)(T-1)J(T)}{(k-1)J(k)},\quad U_*^0=J_*,\\
 V(T)&=(T-1)\bigl(S(T)-S(k)J(T)/J(k)\bigr),\\
 R_i&=\lambda_i V(T_i)-B_i.
 \end{split}
\]
Then (2) becomes \(\xi_h(i)=\lambda_i U_h^0(T_i)+z_hR_i\)
for \(h=h_0,h_*\). All \(U_h^0,V\) have the three actual
contact factors \(P\). The original terminal read requires
\(R_w\ne0\) (use \(h_*\)), and fixes
\(z_h=-\lambda_w U_h^0(w)/R_w\). In column \(v\) only the
last actual regular \(w\) can transmit, so put
\(\chi_w=(2(1-w)/\rho-1)^2-1/3\). Its original two reads
are compatible precisely when
\[
 \lambda_v\bigl(J_*(v)-\chi_w U_0^0(v)\bigr)R_w
 -\lambda_w\bigl(J_*(w)-\chi_w U_0^0(w)\bigr)R_v=0.
\tag{7}
\]
No order on the numerical values of \(v,w\) is imposed.

### Why this also completes the high order

In addition to the actual lower degree and old-trace
assumptions, require rank seven of the original nonconstant
through-four features on the first **seven actual
nonconstant donor columns**. These are chronologically
before the third-to-last regular \(u\), then \(v,w\);
use the actual positive copy of old \(b\) and treat the
equal old origin as the row-sum compensation column.
Require nonzero \(R_w\) and unequal true ratios
\((2(1-v)/\rho-1)^2\ne(2(1-w)/\rho-1)^2\).
The receiver at \(v\) then has one available through-four
null direction, normalized to 1 in the real column \(u\);
the receiver at \(w\) has this same direction and another
normalized to 1 in the real column \(v\).
They alter no true nonconstant or constant through-four
input and thus no word through five.

If (6) and (7) hold, the desired two covectors constructed
above pay every original through-five input: (2) gives
zero on genuine nominal-zero words, (3) pays the five pure
powers, and the row sum pays the constant. The actual base
covectors already pay all original through-four inputs by
the true cofactor degrees through five and the leading
identity. Their difference from the desired covectors is
therefore in the same two-dimensional null on the nine
nonconstant columns before \(w\). Equation (7) pays its
column \(v\) via one original last-row correction,
simultaneously for both covectors. What remains lies on
the one-dimensional earlier direction, and is paid by
the two last receiver corrections on that direction.
The two receiver weights and ratio difference are live,
so the two-by-two chronological solve is invertible.
All modifications preserve the old equal profiles and
the literal four compensating primal folds. With true
words through five and both size-six source payments,
the original one-large-child expansion is sufficient:
an internal term has \(\ell+m\le5\) and quotient degree
at most \(2+m\); a bottom term with \(\ell\le5\) has
degree at most \(n-4+\ell-1\le7\). The leading rule
kills them. At length six the bottom is exactly \(H_6\),
and nominal Fubini terms use degree at most eleven.
There is at most one child of size at least six at these
ordinary orders. This verifies that the exact completion
would pay all original rooted shapes, not only projected
gates.

## 2. The actual fourth and fifth review of the unequal repeat

Return to normalized \(Y=T/\tau\), with old pair at \(Y=t\),
and first four actual scalar clocks \(1,s,t,r\). The
order of actual nonconstant donor histories is
\(1,s,t_{\rm old},t_{\rm scalar},r\), followed by the
other five regulars. The first two scalar rows precede
both equal old nonzero copies. As in the positive control,
write
\[
 d=LY-Y^2/2,\quad
 Ld=\alpha(Y-1)d,\quad LY^2-Y^3/3=e(Y)d,\quad
 LY^3-Y^4/4=G(Y)d,\quad L(Yd)=H(Y)d .
\]
The affine \(e\) and quadratic \(G,H\) here are prescribed
by the first, second and original old rows. With
\(s,t\) nonzero and distinct from each other and 1, and
\(t\ne2,2s\), subject to the original nonzero word pivots,
the repeated unequal quartic mechanism has
\[
 \alpha=\frac{t}{2(t-2s)},\quad d_1=-1/2,\quad
 d_s=\frac{s(2s-t)}{2(t-2)},\quad
 d_o=\frac{t^2(2s-t)}{2(4st-6s-3t^2+4t)} .
\]
The old row on \(1,s\) is solved from its actual \(Y,Y^2\)
targets and compensated at the old origin; its original
\(Ld\) payment and the two actual quartic readings at the
repeat are checked symbolically in the replay.
On the first four original donor columns let
\[
 Q_d(Z)=\frac{Z(Z-t)(2Z-t)}{2(t-2)},\quad
 F_4(Z)=Z(Z-1)(Z-s)(Z-t),\quad
 N(Y)=(Y-t)d-Q_d(Y).
\]
On these four donors \(N=0\), including both unequal
\(t\)-profiles. The actual next \(r\)-row must therefore
apply \(L\) to \(N=0\) on those donors. The degree-two
coefficient of \(d\) in this read, computed from the
original \(G,H,e\), is
\[
 \mathcal B(Z)=\frac{(Z-t)[st+(st-2s-t^2+t)Z]}
                         {2(2s-t)(t-2)} .
\]
Its nominal part is \(-I Q_d(Z)\), where \(I\) integrates
from 0 to \(Z\). Under the nonzero divisor
\(M(r)=st+(st-2s-t^2+t)r\) and distinct nonzero \(r\),
this demands \(d_r= I Q_d(r)/\mathcal B(r)\) and makes
\[
       N(r)=\frac{t^2\,r(r-s)(r-t)(r-1)}
                        {2(t-2)M(r)}\ne0 .
\]
Together with \(d_t\ne d_o\) this gives the true five
initial donor columns for \(Y,Y^2,d,Y^3,Yd\).

The only new primitive inputs after that frame are
\(Y^4,Y^2d\). It is convenient to remove \(m=[Z^3]Q_d\)
times the first from the second. On the first five donors
the actual aliases are
\[
 \begin{split}
 Y^4&=Y^4-F_4(Y)+g\,N(Y),\qquad
                 g=F_4(r)/N(r),\\
 Y^2d-mY^4&=t^2d+(Y+t)Q_d(Y)-mY^4+(r+t)N(Y).
 \end{split}
\]
The expressions on the right after expansion involve only
the old five inputs; in particular the apparent fourth
power in the second line cancels. Thus the two genuine
length-five discrepancies have known form
\(C_j(Y)+D_j(Y)d\) on the first five actual regular
recipients, including the original pair's clock, with
\(\deg D_j\le2\) and
\[
 C_1=-I F_4-g I Q_d,\qquad C_2=I((Z-r)Q_d).
\tag{8}
\]
On all later input columns the deviations from these two
aliases are the actual original vector
\[
               \bigl(F_4(Y)-gN(Y),(Y-r)N(Y)\bigr).
\tag{9}
\]
This is obtained by subtraction of actual inputs, not a
polynomial surrogate evaluated at a virtual donor.

Let \(\widehat C_j\in P_4\) interpolate the original five
values \(\gamma_i C_j(Y_i)\) at the first five regular
recipients. The actual fitted fifth cofactor is
\(\widehat C_j+D D_j\) since \(D D_j\in P_3\).
Write \(x,y\) for regular recipients five and six.
At \(y\) there is just one extra nonconstant donor \(x\)
beyond the first-five physical frame. Its two genuine
residual inputs are (9) at \(x\); the desired new
right-hand sides are
\(\widehat C_j(y)/\gamma_y-C_j(y)\).
Thus the first exact fifth gate is proportionality of
these two real vectors. If both coordinates of (9) at
\(x\) vanish the zero rank must be checked separately;
rank seven on the first seven donors is exactly
independence of (9) at \(x,y\). This derives the
sixth receiving condition without assuming it
from scalar interpolation.

Let \(\mu_Y\) be the affine root of \(D\) (guard
\(\deg D=1\)); its physical value is \(\mu=\tau\mu_Y\).
The degree-five clock marks of true \(D P_2\) give
\(D P_3\). Their actual old \(t\)-trace is
\(\ell p(t)\), with \(\ell=d_o/D(t)\), assumed live.
At the original old \(t\), the two extra true
discrepancies differ from \(\ell\) times their fitted
regular cofactors by
\[
               (1-\ell\gamma_b)\,C_j(t).
\tag{10}
\]
Indeed the same early five-input aliases apply there and
\(D(t)=\gamma_b d_t\). Although the old histories occur
before their scalar mate, the aliases only read columns
that were actually earlier. The true unequal mate makes
\(1-\ell\gamma_b\ne0\). Furthermore
\(I Q_d(t)=0\) and
\(C_2(t)=-t^5/[120(t-2)]\ne0\). Therefore in the
full-\(P_4\) no-pure-old branch, it is necessary that
\(\widehat C_2(\mu_Y)\ne0\), and the second fifth gate is
\[
    C_2(t)\widehat C_1(\mu_Y)
                   -C_1(t)\widehat C_2(\mu_Y)=0 .
\tag{11}
\]
Conversely (11), the two live factors, and the preceding
actual fifth payments give (1) on the entire genuine
cofactor space. Its second mass is exactly
\(\nu=(1-\ell\gamma_b)C_2(t)/\widehat C_2(\mu_Y)\ne0\).
Neither division by \(C_1(t)\) nor an off-mesh assumption
on \(\mu\) is made.

### Eliminating the old gate by the genuine fifth cardinal

The two pure polynomials in (8) satisfy the exact identity
\[
 C_2(t)C_1(Y)-C_1(t)C_2(Y)
       =\frac{t^3(2s-t)}{120}\,Y^2(Y-r)(Y-t)^2 .
\tag{12}
\]
The nonzero prefactor can be removed. Its true
\(\gamma\)-multiplied five-site interpolant vanishes at
\(r,t\). After stripping both factors its residual
quadratic \(Q\) takes values
\(\gamma_iY_i^2(Y_i-t)\) on the first, second, and
fifth actual regular recipients \(1,s,x\).
The regular old gate (11) is \(Q(\mu_Y)=0\):
\(\mu_Y\ne t,r\) by \(D(t)\ne0\) and \(d_r\ne0\).
Moreover \(\mu_Y\ne x\). If they coincided,
(12) and (11) would give \(x=0\) by distinctness,
and then \(\widehat C_2(\mu_Y)=\gamma_x C_2(0)=0\),
contrary to its original live-old guard. The first
two \(d\)'s are nonzero, so neither can meet \(\mu_Y\).

Write \(Q=(Y-\mu_Y)q\) with \(q\in P_1\). On \(1,s,x\), its
actual values are \(q(Y)=D'Y^2(Y-t)/d\).
The first two values determine the same affine polynomial
\(q(Y)=2D'M(Y)/(2s-t)\) by the exact \(d_1,d_s\) formulas.
At \(x=0\) the actual quotient value would vanish, but
\(M(0)=st\ne0\), so the scalar origin cannot be fifth.
At a distinct nonzero \(x\), \(M(x)\ne0\) is forced,
and the original fifth row has exactly the cardinal law
\[
             d_x=\frac{(2s-t)x^2(x-t)}{2M(x)}.
\tag{13}
\]
This is the same rational function as \(d_r\).
Conversely (13) and the stated guards give equality of
the two degree-at-most-two polynomials on \(1,s,x\),
so imply (11), not just a weakened projection.

Fix \(1,s,t,r,x\) in normalized coordinates. With physical
\(\tau,\tau s,\tau t,\tau r,\tau x,0,k,1\) fixed,
the other three scalar labels are the roots of a monic
cubic. Its three other coefficients solve **three linear
equations**: zero ordinary integral of the full nodal,
and the actual two \(D(r)=\gamma_r d_r\),
\(D(x)=\gamma_x d_x\) cardinal identities. Cross-multiplying
by the one live normalization numerator leaves every
cardinal numerator linear in the unknown coefficients.
The real construction must verify the actual three-by-three
pivot, three simple real roots, all scalar site, mass and
denominator guards, and the literal four-fold chronology.
A singular coefficient matrix is not concluded here.
The one scalar origin is after the first five regulars;
it can take any of the four later chronological positions.

Let \(g(Y)=2(t-2)M(Y)/t^2\), so (8) used \(g(r)\).
On the genuine fifth donor \(x\), (13) gives
\(F_4(x)=g(x)N(x)\); thus the two actual residual inputs
(9) are proportional to \((g',1)\), with the common
factor \((x-r)N(x)\ne0\). The sixth compatibility is
therefore just the one word \(g' C_2-C_1\).
There is an exact cancellation of the parameter \(r\):
\[
 g' C_2-C_1
    =\frac{(2s-t)(t-2)}{t^2}\int_0^Y Z^2(Z-t)^2\,dZ .
\tag{14}
\]
It is this original primitive combination, not a guessed
moment, that is used in the six-site integral below.
Its old value at \(t\) is nonzero, and by (11) its
actual cofactor at \(\mu_Y\) is also nonzero. It may replace
\(C_2,\widehat C_2\) throughout the equivalent trace
formulas. The sixth rank at the actual earlier donor
\(y\), when needed for completion, must still be checked:
(9) at \(x,y\) must be independent. If \(y=0\), this
last check reduces to \(D(0)\ne0\), because the ratios
are \(g'\) at \(x\) and \(g(r)/r\) at \(0\), distinct
by \(g(0)\ne0\).

### Divided conditions without a spurious repeated-label factor

These rational eliminants can be evaluated independently of small
early clock gaps. For the old gate, (11) has a forced root at \(t\)
before evaluating at \(\mu_Y\), since \(t\) is one of the actual
five interpolation labels. Its regular condition is instead
\[
 C_2(t)[t,\mu_Y]\widehat C_1
             -C_1(t)[t,\mu_Y]\widehat C_2=0.
\]
Here \([b,c]\) denotes the polynomial divided difference.
The removed factor \(\mu_Y-t\) is nonzero, by \(D(t)\ne0\).
Indeed \(D(t)=(r-t)(\gamma_r d_r/(r-t)-D')\) by
the actual \(r\) cardinal equation; an unnormalized small old
residual near \(r=t\) is not evidence of a regular root.

For the earliest sixth receiver let \((z_1,z_2)\) be (9)
on \(x\), and set \(f(T)=z_1 C_2(T/\tau)-z_2 C_1(T/\tau)\).
Let \(E_6\) be the nodal of the first six actual regulars,
and \(N_{11}\) the full eleven-site nodal. The first fifth
gate is exactly the scalar integral
\[
                 \int_0^1 (N_{11}/E_6)(T)(T-a)f(T)\,dT=0.
\]
Indeed its unweighted compatibility is the vanishing six-site
divided difference of the values \(\gamma_i f(T_i)\).
Writing \(g_i=\int N_{11}(T)/(T-T_i)\,dT\) and summing
cardinals expresses this as the integral of the remainder
of \((T-a)f\) modulo \(E_6\), divided by the nonzero
normalizing numerator. The removed quotient is constant
because \(\deg((T-a)f)\le6\), and its integral against
\(N_{11}\) vanishes by genuine degree-eleven quadrature.

More generally let \(E\) be any of these subset nodals,
\(W=N_{11}/E\), \(G_0=g_1(T_1-a)\), and
\(f_0(T)\) the remainder of \((T-a)f(T)\) modulo \(E\).
The interpolant of \(\gamma_i f(T_i)\) on that subset is
\[
 \frac1{G_0}\int_0^1 W(Z)
            \frac{E(Z) f_0(T)-E(T)f_0(Z)}{Z-T}\,dZ .
\]
The integrand is a polynomial of degree less than
\(\deg E\) in \(T\), and agrees at the original sites.
This gives independent exact coefficient evaluation of
both early interpolants, or of the corresponding nine-site
interpolant \(J_q\) of \(\gamma_i q(T_i)\) for any pure \(q\)
in (3). In particular
\[
 \sum_i B_i q(T_i)-q(b)=
 \sigma\left\{
        C_2(t)\,\tau[b,\mu]J_q
               -q(b)[t,\mu_Y]\widehat C_2\right\},
 \qquad
 \sigma=\frac{\mu_Y-t+d_o\gamma_b/D'}{\widehat C_2(\mu_Y)} .
\]
The identity follows from (10),
\(J_q(b)=\gamma_b q(b)\), and
\(\sigma=(1-\ell\gamma_b)(\mu_Y-t)/\widehat C_2(\mu_Y)\ne0\).
Thus \(S(a)=0\) can be tested without cancelling two large
nearly identical cardinal values. For \(i\ne b\) one may
also evaluate the actual \(B_i/\lambda_i\) in (7) as
\[
 \sigma C_2(t)\frac{\tau(T_i-a)(T_i-k)(T_i-1)}{G_0}
               \prod_{j\ne i,\ T_j\ne b}(\mu-T_j) .
\]
These are equalities for the distinct physical mesh, even
when \(\mu\) is another mesh point. They do not license
deleting or colliding physical stages.

These two parts of the computation are distinct:
(8)--(11) concern actual fifth-column reconstruction
with the rank assumptions, while (6)--(7) govern the
size-six backward payment on those original columns.
Repeated scalar labels, singular old taps, \(D\) constant,
fifth rank limited to \(D P_3\), pure-old directions, and
ratio-degenerate sufficiency are not concluded here.
This packet asserts no new overall upper or lower bound.

## Replay

Python 3 and SymPy. No numerical optimization, external
tableau downloads, or Lean compilation is used.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
