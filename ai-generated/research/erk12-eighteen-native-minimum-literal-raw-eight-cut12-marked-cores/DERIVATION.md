# Cut12 with a genuine primitive step-two row outside the allowed dual

This is separate from the completely proved no-step-two branch.
The allowed dual L includes physical origin even if raw.
If there is a v in primitive step two outside L, then L+Kv equals
L+primitiveBack3 by the relative rank cap. If v has zero allowed
mass on one of the two distinct fresh pools, all step-three
rows are quiet there by that equality and the vanishing masses
on L. If it has nonzero mass at one pool, the already proved
clock-stable paid hyperplane gives all step-three masses zero
at the other. This selection does not require any visibility of v
at an allowed coordinate when both original masses vanish.

Let X be one truly quiet fresh pool contained in the complete
physical nonunit tail s=13,r=14,q=15,p=16. Its normalized
actual A-indicator taps at r,q,p are betaR,betaQ,betaP,
scaled by the respective original b_i*y_i and divided by the
nonzero original signed pool mass. Write a=1-c_X and c,u,v
for the reflected clocks at r,q,p. Normalize internal late
taps e=A_(p,q)*(b_p*v)/(b_q*u), f=A_(q,r)*(b_q*u)/(b_r*c),
g=A_(p,r)*(b_p*v)/(b_r*c). All these denominators are actually
nonzero. Weighted seed terminal terms vanish by y_t=0;
H_t,G_t,J_t vanish separately for transpose reads.

The exact original normalized row input H at r,q,p is
(2*(f+g)-c, 2*e-u, -v); the exact G input is
(f*(2*e-u)-g*v, -e*v, 0); J input is
(3*(u*f+v*g)-c^2, 3*e*v-u^2, -v^2).
Quiet H,J,quartic stage seed yield respectively

    2*(betaR+betaQ+betaP)=a^2,
    3*(betaR*c+betaQ*u+betaP*v)=a^3,
    4*(betaR*c^2+betaQ*u^2+betaP*v^2)=a^4.

Quiet G, A-transpose(YH), A-transpose J, and K=A-transpose G
yield, using the three moments,

    6*(betaR*(f+g)+betaQ*e)=a^3,
    8*(betaR*c*(f+g)+betaQ*u*e)=a^4,
    12*(betaR*(u*f+v*g)+betaQ*v*e)=a^4,
    24*(betaR*f*e)=a^4.

All rows are step at most three: H is step one, G, YH, J are
step two, and their indicated further transpose reads are
step three. No step-four output or unstated transpose action
is used.

The first two tap equations give
24*(u-c)*betaQ*e=a^3*(3*a-4*c).
The third minus 2*v times the first gives
12*betaR*(u-v)*f=a^3*(a-2*v).
The moment equations give
12*betaQ*(u-c)*(u-v)=a^2*(3*a^2-4*a*(c+v)+6*c*v).
Multiplying the first two product equations and using
24*betaR*f*e=a^4 gives the exact polynomial difference
2*a^6*v*(c-a)=0. Therefore c=a, and betaR is nonzero.
A nonzero actual r forward read requires s in the full pool;
c=a puts r in that same pool. This pays a genuine repeated
fresh clock, rather than discarding the compensating earlier s.

The above first tap equation rules out u=a directly.
If v=a, the three moment equations on their now two donor
labels force a=2*u. If u=v, the second tap equation forces
a=2*v. If the physical r quadratic read were zero, then
2*(f+g)=c; the analogous r-weight polynomial and first tap
split would force a=2*u. The integer scale-two gate excludes
each equality: a is a reflected nonzero fresh Lobatto root;
any actual nonunit donor's reflected clock is one or a Lobatto
root. The precise integer result is 917 = C(X)*D(X)+E(X)*D(2X)
and D(2)=903, with D(1-X)=-D(X). The script works over exact
integer coefficients.

After these paid necessities the quiet new pool is exactly
{s,r}; q,p are distinct and neither shares its clock. Exactly
one of q,p provides the second fresh nonunit score. The other
reuses an earlier allowed class (including possibly physical
origin's zero class). This older class MUST retain all its
earlier representatives. Its mass is not a five-tail sum.
The residual older-class compensation is not excluded here;
cut11 is also untouched. This offline argument is not an
assertion that the Lean modules already check.
