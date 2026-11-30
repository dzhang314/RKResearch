# The degree-six single-large-branch fold, and the new five-mark budget

This is a sufficient and necessary formulation of a *specified* real
DIRK14 fold with ten old and ten new rows. It does not assert that its
remaining real causal equations have a joint solution. It makes
explicit the additional physical correction needed when all five
old evaluation copies are weighted.

## Actual old assumptions and literal rows

Let D map an old vector to its degree-at-most-six polynomial in c.
It reproduces the seven scalar powers and is exact on all old rooted
stage vectors through size six. There are five distinct old evaluation
copies (including c=0), meaning evaluation of D equals the literal
coordinate for *every* old vector. On their physical old rows suppose

    (A_old v)_i = J_c(D v)(c_i) + delta_i f_6(v),
    f_6(v)=[c^6](D v),

where J_c vanishes at zero. Suppose also that the actual grade-seven
old decoder residuals span the monic five-copy hull times P_1.
These assumptions are transparent algebraic hypotheses, without a
fitted higher-order rooted equation.

Choose ten distinct new clocks disjoint from the five old copies.
Write X=1-c on all scalar sites, B for the monic old-copy hull in X,
and L for the monic hull of the ten new X clocks. Let b be real signed
weights on the fifteen physical scalar sites, exact through degree
thirteen, and assume all new weights are nonzero. Other old rows
have zero output weight. For any full vector v set F=D(v_old) and

    Z(v)=v_new-F(c_new)
    (A v)_new=J_c F(c_new)+N Z(v)+k f_6(v_old),

with N lower triangular in the forward order. These prescribe
literal causal matrix rows. They have the clock row sums because
D reproduces constants and f_6(1)=0. Define the extended real defect
delta^* on the fifteen weighted sites by old delta and new k.

All new and all five old weighted rows are *actually* scalar on
rooted stage vectors through size seven. Induct on the tree: every
child is of size at most six, for which D is exact, Z is zero and
f_6 is zero, so its primitive is literal at every measured row.
For stage-vector size seven this gives Z_7=B P_1, where Z_m denotes
the span of Z(v_t) through size m. For m>=7,

    B P_(m-6) is contained in Z_m.

To see the growth, the scalar bush c^j is a literal tree stage vector
of size j+1. For j>=7 its Z residual has degree j with leading
coefficient one and vanishes at the five old evaluation copies.

If I is the polynomial of degree at most four interpolating
delta at the five old X copies and gamma=k-I evaluated at the new
sites, the actual differences have the form

    Z(A v)-N Z(v) in B P_2 + gamma f_6(v_old),
    Z(Xv)-X Z(v) in B P_2.

The old evaluation identities make the scalar part of the first
remainder equal -delta_i f_6 at the old copies; its degree is at
most seven. The second difference vanishes at each evaluation copy
and also has degree at most seven. In particular gamma belongs to
Z_8, by applying the unary identity to the literal bush c^6 (for
which Z=0 and f_6=1) and subtracting the B P_2 part.

## Exact order-fourteen criterion, with no quadratic defect products

Define raw weighted transpose defects on the ten new coordinates by

    D_j=N^T(b_new X^j)-b_new X^(j+1)/(j+1), 0<=j<=6,
    Delta_j=sum_all_active b_i X_i^j delta_i^*.

The true scalar weighted read for any v is

    b^T X^j A v - b^T X^(j+1) v/(j+1)
        = D_j^T Z(v) + Delta_j f_6(v_old).

Indeed the two degree-at-most-(j+7) scalar polynomials in F are
integrated exactly by b and cancel by integration by parts on [0,1].
Thus if this fold has order fourteen then Delta_j=0 for 0<=j<=6,
by testing the literal input c^6, for which Z=0 and f_6=1. The same
two rooted tests with any v of size at most 13-j give
D_j perpendicular to Z_(13-j). Reflected clock powers are just
affine combinations of additional leaves.

Conversely these conditions imply all rooted order conditions
through fourteen. Prove inductively the more general output
against every clock polynomial of degree <=14-|t| for a rooted
tree t. At most one child can have size >=7 (two such children
give size >=15). If none does, the entire actual active profile
is scalar and quadrature gives the claim. If a unique child u
has size >=7, the other children give a scalar monomial times
the actual A v_u. Multiplying the requested output polynomial
by this scalar factor gives a polynomial Q of degree
<=13-|u|<=6. The displayed true read and the residual conditions
replace its output by a read of v_u against the zero-origin
primitive of Q in X. The induction hypothesis applies to that
polynomial of degree <=14-|u|. The same integration by parts
proves the required scalar identity. No product of two high
defect branches is needed below size fifteen.

## Why five marks and a live true first defect become possible

Under actual order fourteen, write W_m=Z_m^perp and
K_i=1/[B(X_i)L'(X_i)]. On the distinct new sites, annihilating
B P_d means lying in K P_(8-d), by the leading-cardinal
coefficient identity and independent Vandermonde moment rows.
The actual unary remainders above give N^T W_8 in W_7, because
B P_2 and gamma lie in Z_8. The clock remainder gives the usual
one-grade clock padding of W_m for m>=9.

There cannot be six independent marks in W_8. If there were,
pair a vector in their span with b_new p on all ten new
coordinates, where p=(X S)' and

    S in B P_1 + B' P_2.

This is a five-dimensional scalar choice (squarefreeness of B
makes the two spaces disjoint), so 6+5>10 gives a nonzero
pairing. The paired p is nonzero because all ten coordinates
are paired. Let F=X S, the primitive of p that vanishes at zero.
The input paired vector is K m, deg m<=6. Applying the true
N^T and subtracting the raw scalar defects D_j, which each
annihilate Z_7, gives b_new F=K U with deg U<=7. Multiply by
B, zeroing the five old sites. Scalar exactness through
thirteen and cardinal coefficient cancellation give

    integral B F P_1 = 0,     integral B F' P_2 = 0.

The integrand degree bounds are 5+7+1=13 and 5+6+2=13;
the corresponding cardinal numerators have degree <=8 on ten
new sites. Integration by parts uses F(0)=B(1)=0. It gives
integral B' F P_2=0, so testing against S contradicts
integral X S^2>0. This proves dim W_8<=5.

In particular D_0=0: its cofactor numerator has degree <=1,
and its six clock pads through degree five would be independent
in W_8. But D_1 is not forced to vanish by this argument. If
G=D_1!=0, its cofactor numerator Q_2 has degree <=2 and at
least eight nonzero samples. Its five clock pads force
W_8=G P_4. Compare degree bounds on the eight nonzero samples
after maximal clock padding. The true normalized reverse action
Ahat=diag(b_new)^(-1) N^T diag(b_new), h=G/b_new, then must obey

    Ahat 1=X,
    Ahat X^j=X^(j+1)/(j+1)+h T_j(X),   1<=j<=5,
    Ahat(h X^j)=h R_j(X),              0<=j<=3,

with T_1=1, deg T_j<=j-1 and deg R_j<=j+1. For example
N^T(G X^j) is in W_(11-j), giving the stated degree by padding.
This is a conditional low flag under actual order fourteen,
not a sufficient full order condition by itself.

## The seven old-marker moments reduce to two rational equations

Suppose G=K Q_2 is live on all new sites. Then gamma perpendicular
to G P_4 is equivalent to

    gamma_i = B(X_i) P_4(X_i)/Q_2(X_i)

for some polynomial P_4 of degree <=4; this is the leading-cardinal
dual characterization on ten sites. The extended physical defect
is I+gamma (gamma is zero at all old sites). Test its seven desired
moments against Q_2 times each member of P_4. These five equations
are exactly

    integral p (B P_4+Q_2 I)=0   for every p of degree <=4.

Their ordinary degree is at most thirteen, so no error in
the scalar quadrature is used. If B has one strict sign on
(0,1), as for the old clocks 0,1,2,x,3 with x<0 in c,
the Gram matrix for B is nonsingular. Thus five of the seven
orientation equations determine P_4 independently of the
ten new sites.

For quadratic Q_2 with distinct roots, assume it is also nonzero
on the old active sites. Set S=B P_4+Q_2 I and write
S/Q_2=P_7+R_1/Q_2 by polynomial division. The remaining two
tests can use the remainders 1,X modulo Q_2. Their rational
parts are linear combinations of the two weighted Cauchy
reads at the roots of Q_2. If both partial-fraction residues
are nonzero, the two equations uniquely specify those Cauchy
reads (the two roots are distinct). For fixed Q_2, I, this
target is algebraic in the old coefficients, since the
polynomial contributions are integrated exactly.

For the fifteen distinct scalar nodes let Omega=B L. Write
tau for the degree-fourteen quadrature defect, i.e. the
weighted sum of X^14 minus its exact integral. Cardinal
interpolation gives, for a nonsite z,

    sum_i b_i/(z-X_i)
      = [ integral (Omega(z)-Omega(t))/(z-t) dt + tau ]/Omega(z).

Hence after clearing the live Omega(z) the two orientation
equations are affine in the scalar hull coefficients and tau.
For nonquadratic Q_2 or a vanished residue, use the two remaining
weighted tests directly; no invertibility claim is made then.
No scalar hull with ten new real roots or completed causal
reverse flag is asserted in this packet.
