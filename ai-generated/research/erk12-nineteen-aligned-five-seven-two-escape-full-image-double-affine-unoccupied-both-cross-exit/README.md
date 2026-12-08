# Unoccupied affine pole: the both-cross harmonic inlet is impossible

**Theorem.** Retain the
real full-image nineteen-stage ordinary
ERK12 two-quadratic-peer lower-endpoint-marker
chart of the
[affine pole-moment theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-double-affine-pole-moments/README.md).
Suppose the genuinely affine square coefficient
\(Q\) has its sole root \(\eta\) unoccupied
among the nine exterior physical sites,
and \(\eta\ne p,q\) (the host-root case
is already excluded).
Then the two third host peers cannot both
occur as early harmonic crosses, i.e.
the third \(q\)-peer cannot occur at
physical6 or 7 together with the third
\(p\)-peer at physical13 or 14.

This is a complete exclusion of the stated
unoccupied-pole both-cross subchart.
The other early harmonic chronologies
and occupied-pole cases remain separate.
The unrestricted real ERK12 interval
remains **19--20**.
The proof uses exact characteristic-zero
polynomial elimination, including an
explicit homogeneous guard-factor
division. It does not reduce an
arbitrary unknown real clock.
Written proof and exact JavaScript
finite-field replay; no native Lean.

## 1. Actual both-cross chronology, normalized ratios, and a common affine pole parameter

Use the actual full-image
forward and reflected core flags
and the paid affine pole identities.
Write \(P=s_0P_0\) where \(P_0\)
is the monic cubic of the three
complementary fixed interior roots,
and \(s_0\ne0\).
Let \(Z=D_5/132=\pi P_0\),
\(\pi(X)=(X-p)(X-q)\).
Put \(t=p/2,\ r=(1+q)/2,\ \bar t=1-r\),
and \(P_x=P_0(x)\).
The nine exterior clocks are distinct
and avoid every fixed interior root
because the sole affine root
is unoccupied there.
Both host pools are nonzero
and all three monic \(v\)-amplitudes
at each host are distinct,
nonzero and different from \(P_x\).

The early cross assumption
and the actual first-seven theorem
give the third host amplitudes
\[
 C_p=P_r f((1-p)/\bar t),\qquad
 C_q=P_t f(q/t),\qquad
 f(X)=X^2(2-X).
\]
The still unknown own fifth
amplitudes are determined by the
own normalized affine square
values in their directions.
Let their normalized affine
square coefficients be
\(a(X-e)\), \(\bar a(X-\bar e)\),
where
\[
 e=\eta/t,\qquad \bar e=(1-\eta)/\bar t .
\]
Both slopes are nonzero.
The first two actual monic
amplitudes at \(p\) are
\(-4P_t,-P_t a(2-e)/3\);
at \(q\) they are
\(-4P_r,-P_r\bar a(2-\bar e)/3\).
These follow from the genuine
paired fourth and fifth square
relations and the actual
\(W_5=-(V_5+4)/3\) profile.

Write \(U_p=4P_t^2P_p\omega(p)/3\),
\(U_q=4P_r^2P_q\omega(q)/3\).
The exact local quadratic defect pools
of the affine pole theorem are
\(\kappa_x=-e_{3,x}P_x\omega(x)\),
so here
\[
 \kappa_p=-U_p a(p-\eta)C_p/t,\qquad
 \kappa_q= U_q\bar a(q-\eta)C_q/\bar t.
\]
The uniformly paid identity
\(\kappa_p/(p-\eta)+\kappa_q/(q-\eta)=0\)
from that theorem therefore gives
\[
                    \bar a=\rho a,\qquad
            \rho=\bar t U_p C_p/(t U_q C_q).                \tag{1}
\]
All factors here are nonzero.
Put
\[
                         D=U_p C_p(q-p)/t\ne0.
\]
Write \(N=(P-R_3)/s_0\) for
the canonical physical ratio numerator,
and normalize the true ordinary
difference transform from the pole theorem
as \(\lambda(X-\eta)/(Z H_9)\),
where \(H_9\) is the monic physical exterior
hull and \(\lambda\ne0\).
The other paid pole moment gives exactly
\[
             \frac{\lambda P_0(\eta)N(\eta)^2}
                               {H_9(\eta)}=-D a .         \tag{2}
\]
Indeed multiply its two-square residue
formula by \((\eta-p)(\eta-q)\)
and use the first paid identity and
the expression for \(\kappa_p\).
In the unoccupied chart
\(P_0(\eta)N(\eta)\ne0\),
\(H_9(\eta)\ne0\), and
\(\eta\ne p,q\), all already
earned by the genuine pole
structure.

## 2. Four-point numerator interpolation and the shared physical pole value

The early both-cross chronology
has two known physical exterior
harmonic clocks at each end:
\(t,y\) and \(r,\bar y\).
Let \(F,G\) be the monic harmonic
difference cubics in physical units,
from the two earlier inlet theorems:
\[
 P_0(X)-P_t X^2(p-X)/t^3,\qquad
 P_0(X)-P_r(1-X)^2(X-q)/\bar t^3 .
\]
The exact fixed split below checks
their degree-three leaders,
the nonrepeated first half-clock
and the two distinct quadratic
quotient roots.
Thus the omitted roots \(z,w_0\)
are roots of the respective monic
quadratics \(F/(X-t)\), \(G/(X-r)\);
\(y,\bar y\) are the other roots.
Their roles are not assigned by
numerical ordering.
Define the physical polynomials
\[
 H_f=(X-t)(X-y),\quad
 H_r=(X-r)(X-\bar y),\quad
 H_k=H_f H_r=FG/[(X-z)(X-w_0)] .
\]
These four known physical exterior
labels are distinct by the unoccupied
census. The other five have monic
hull \(H_{\rm rem}\).

In either normalized direction
let \(H\) be its normalized cubic,
\(Y\) its other known harmonic
exterior label, \(s\) its actual
early cross host, and
\(V_*=f(s), W_*=k(s)\), with
\(k(X)=X^2(X-1)(3X-7)/3\).
For the two directions these are
\[
\begin{array}{c|cccc}
 &H(X)&Y&s&e_*\\
 f&P_0(tX)/P_t&y/t&q/t&\eta/t\\
 r&P_0(1-\bar t X)/P_r&(1-\bar y)/\bar t&(1-p)/\bar t&
                                      (1-\eta)/\bar t .
\end{array}
\]
The actual ratio numerator \(N_*\)
in that direction satisfies the
genuine square
\(V^2=V(H-N_*)+a_*(X-e_*)W\).
At the harmonic exterior clocks
its value is the genuine affine
coefficient times the harmonic
ratio, and its own paired fourth
has value \(H(2)+4\).
At the actual early cross its
value is \(H(s)-V_*+
a_*(s-e_*)W_*/V_*\).
Thus it is the unique cubic
interpolant at the four distinct
labels \(1,Y,2,s\).

For specificity let \(N_0,N_1\)
be the two cubic interpolants
with values
\[
\begin{array}{c|cc}
X&N_0&N_1\\
1&0&0\\
Y&0&(Y-1)(3Y-7)/(3(2-Y))\\
2&H(2)+4&0\\
s&H(s)-V_*&W_*/V_* .
\end{array}
\]
Let \(L_4=(X-1)(X-Y)(X-2)(X-s)\)
and \(n_1=[X^3]N_1\).
Then the true affine numerator
has the exact polynomial formula
\[
        N_*=N_0+a_*[(X-e_*)N_1-n_1 L_4].
                                                               \tag{3}
\]
Indeed multiplying \(N_1\)
by \(X-e_*\) gives the correct
four values except its degree
may be four; subtracting
the leading \(n_1 L_4\)
leaves their unique cubic
interpolant.
All four interpolation
denominators are nonzero
by actual exterior and
host distinctness and the
nonzero harmonic amplitudes.
Write \(M_0,M_1,\bar L_4,m_1\)
for the corresponding
reflected polynomials.

Use the two physical
constant terms in (3):
\[
 A_f(X)=P_t N_0(X/t),\qquad
 A_r(X)=P_r M_0((1-X)/\bar t).
\]
Their two harmonic
zeros give exactly
\(A_f=H_f L_f,\ A_r=H_r L_r\),
where \(L_f,L_r\) have
degree at most one.
The fixed gate verifies
both their linear leaders
nonzero, uniformly in
the ordered pair and
omitted roots.

The exact shared
canonically scaled
numerator value at
the actual affine root
under the genuine
reflected transpose
was proved in the
affine pole theorem.
Using (3) and (1) at
that root gives
\[
            a\,\pi(\eta)D_2(\eta)=U(\eta),                 \tag{4}
\]
where
\[
 \begin{aligned}
 U&=A_f-A_r,\\
 A_0&=P_t n_1/t^4,\qquad B_0=P_r \rho m_1/\bar t^4,\\
 D_2&=A_0 H_f-B_0 H_r .
 \end{aligned}
\]
Here \(U\) has degree
at most three and
\(D_2\) at most two.
Indeed the normalized
four-node hull at the
pole is
\(\pi(\eta)H_f(\eta)/t^4\)
or
\(\pi(\eta)H_r(\eta)/\bar t^4\);
the shared numerator
equation is exactly (4).
The fixed gate below
checks a nonzero formal
degree-three/degree-two
resultant of \(U,D_2\).
Hence they have no common
root in characteristic zero.
Since \(a\ne0,\pi(\eta)\ne0\),
equation (4) forces
\(U(\eta),D_2(\eta)\ne0\),
and
\[
                      a=U(\eta)/(\pi(\eta)D_2(\eta)).
\]
Write \(V_d=\pi D_2\).
The canonically scaled
physical pole value is
therefore \(N(\eta)=N_e(\eta)/D_2(\eta)\),
where the polynomial
\(N_e\) has the two exact forms
\[
               N_e=A_fD_2-UA_0H_f
                   =A_rD_2-UB_0H_r .                      \tag{5}
\]
The equality follows directly
from the definitions of \(U,D_2\).
Thus \(N_e\) is divisible
by both \(H_f,H_r\);
they have disjoint actual
roots. Consequently
\[
                         L_0=N_e/H_k
\]
is a polynomial of
degree at most one.
The fixed gate checks
its nonzero linear
leader. At the actual
unoccupied pole,
\(L_0(\eta)\ne0\)
because \(D_2(\eta)\),
\(N(\eta)\), and
\(H_k(\eta)\) are
all nonzero.

## 3. The ordinary local residues and paid pole moment give a cleared quintic hull

At each complementary
fixed root \(\xi\), the
actual ordinary measure
difference is \(-\omega(\xi)\).
From its Cauchy expression
and the known harmonic
polynomials, the same
derivative-weight cancellation
used in the triple proofs
gives
\[
 H_{\rm rem}(\xi)=
         \kappa(\xi-\eta)(\xi-z)(\xi-w_0)P_0'(\xi),\quad
       \lambda=\kappa\nu_0,\qquad
 \nu_0=-\omega(\xi)Z'(\xi)F(\xi)G(\xi)P_0'(\xi).
\]
Here \(\nu_0\) is a
nonzero fixed constant.
The monic quintic
interpolation therefore
is
\[
 \begin{aligned}
 H_{\rm rem}&=(X^2+\beta X+\gamma)P_0+\kappa g,\\
 g(X,\eta)&=(X-\eta)(X-z)(X-w_0)P_0'(X)-3X^2P_0(X).
 \end{aligned}
\]
The polynomial \(g\)
has degree at most four
in \(X\) and at most
one in \(\eta\).

At either host \(x=p,q\)
let \(A_{1,x}\) be its
first monic amplitude
\(-4P_t\) or \(-4P_r\),
and \(C_x^v\) the fixed
cross amplitude \(C_p,C_q\)
of §1.
By the true fifth
pair, its second
monic amplitude is
\(e_x a(x-\eta)\), where
\[
                    e_p=-P_t/(3t),\qquad
                    e_q=P_r\rho/(3\bar t).
\]
The actual local cubic
moment formula gives
\[
 \Delta_x=\frac{d_x a(x-\eta)}{P_x-e_x a(x-\eta)},\qquad
 d_x=\frac{\omega(x)A_{1,x}C_x^v e_x}
               {(P_x-A_{1,x})(P_x-C_x^v)} .
\]
Every displayed divisor
is nonzero in the actual
host triple.
Put \(C_x^h=Z'(x)H_k(x)\ne0\).
The genuine Cauchy residue
at the host is
\(\Delta_x=\kappa\nu_0(x-\eta)/
[C_x^h H_{\rm rem}(x)]\).
Thus
\[
 x^2+\beta x+\gamma
       =\kappa\,[A_x/a+B_x(x-\eta)-g(x,\eta)/P_x],
\]
where
\[
       A_x=\nu_0/(d_x C_x^h),\qquad
       B_x=-\nu_0 e_x/(d_x C_x^h P_x).
\]
Define \(A_i(X)\) as
the affine interpolant
of \(A_p,A_q\), and
\(L_i(X,\eta)\) as
the affine-in-\(X\)
interpolant of
\(B_x(x-\eta)-g(x,\eta)/P_x\)
at \(p,q\).
Its coefficients
are affine in \(\eta\).
The two actual
host equations
then give exactly
\[
 H_{\rm rem}=Z+
          \kappa[g+P_0\{A_i(X)/a+L_i(X,\eta)\}].
\]
After the actual
nonzero division
\(a=U/V_d\),
write the cleared
increment numerator
\[
 K_h(X,\eta)=
          U g+P_0[V_d A_i(X)+U L_i(X,\eta)] .
\]
It has degree at
most four in each
of \(X,\eta\).
On \(X=\eta\)
write
\[
 K_h(\eta,\eta)=P_0(\eta)J_\eta,\quad
        J_\eta=-3U\eta^2+V_d A_i(\eta)+U L_i(\eta,\eta).
\]
Its degree in \(\eta\)
is at most five.
The two evaluations
at \(\eta=p,q\)
show that the polynomial
\(-3\eta^2+L_i(\eta,\eta)\)
vanishes at those two
distinct hosts: there
\(g(x,x)=-3x^2P_x\).
It has degree at
most two, so equals
some constant \(d_*\pi(\eta)\).
Consequently
\[
                J_\eta=\pi J_2,\qquad
                J_2=d_*U+D_2 A_i(\eta)
\]
is the exact
polynomial division,
with degree at
most three.

Substitute
\(\lambda=\kappa\nu_0\),
\(H_9(\eta)=H_k(\eta)H_{\rm rem}(\eta)\)
and \(N(\eta)=N_e/D_2\)
in the paid pole
equation (2).
Using the actual
nonzero factors
\(U,D_2,\pi,P_0,H_k\)
gives
\[
 \kappa=
 \frac{-D U H_k\,\pi D_2}
        {\nu_0\pi N_e^2+D H_k J_\eta D_2}
\]
at the actual parameter.
Its numerator
is nonzero; the
denominator is
therefore nonzero
by the genuine
equation (2).
Since \(N_e=H_k L_0\)
and \(J_\eta=\pi J_2\),
cancel the **earned**
nonzero common
factor \(\pi H_k\)
of that denominator.
Define
\[
                     K_0=\nu_0 H_k L_0^2+D J_2D_2 .
\]
The necessary
cleared quintic
hull is then
\[
                  J(X,\eta)=K_0 Z(X)-D D_2 K_h(X,\eta).
                                                               \tag{6}
\]
It equals \(K_0
H_{\rm rem}\)
at the actual
parameter,
with \(K_0\ne0\).
Its physical
\(X\)-degree
is at most
five and its
\(\eta\)-degree
at most six:
\(K_0\) has
degree at most
six, and
\(D_2K_h\) at
most six.
This direct
cancellation
avoids creating
the original
larger guard
contents.

## 4. Both actual eighth receivers give two quartic polynomials

Both early
cross hosts
have already
occurred and
the only
quadratic
peers are
physical2,18.
Thus both
physical8 and
reflected
physical8
are exterior.
Each actual
zero-prefix
\(K_1\) condition
from the
first-seven
theorem
requires,
in its
normalized
units,
\[
 H(X)\left(3X^2+3X-14+
             \frac{12N_*(X)}{a_*(X-e_*)}\right)
                              +3X^5-15X^4+20X^3=0 .
\]
The displayed
division is
valid at
these actual
exterior
clocks because
the pole
is unoccupied
and the
slope nonzero.
Use (3)
and (4),
multiplying
by the
actual nonzero
\(a_*(X-e_*)\)
and by the
parameter
denominator
\(V_d\).
In the
forward
direction
the necessary
polynomial
is
\[
 \begin{split}
 K_{\rm num}={}&12V_d H N_0\\
 &+U\{(X-e)[H(3X^2+3X-14)
                   +3X^5-15X^4+20X^3+12H N_1]
                         -12H n_1 L_4\}.
 \end{split}
\]
The reflected
formula uses
\(\rho U\),
its reflected
polynomials
and \(e_*\).
Its \(X\)-degree
is at most six:
the possible
degree-seven
terms cancel
by (3).
Its parameter
\(\eta\)-degree
is at most four.
Both known
harmonic labels
\(1,Y\)
are genuine exact
roots for every
parameter by
the inlet
interpolation;
hence divide
these two
linear factors
exactly.
The actual
eighth clock
is distinct
from them.
Map back
to physical
\(X\) by
\(X/t\) and
\((1-X)/\bar t\)
respectively,
giving
\(K_f(X,\eta)\)
and \(K_r(X,\eta)\)
of \(X\)-degree
at most four
and
\(\eta\)-degree
at most four.

The two actual
eighth exterior
receivers are
roots of the
same true
remaining
hull, so
the two formal
degree-five/
degree-four
Sylvester
determinants
\[
              R_f(\eta)=\operatorname{Res}_X(J,K_f),\quad
              R_r(\eta)=\operatorname{Res}_X(J,K_r)           \tag{7}
\]
must both be zero.
The precise
parameter
degree cap
is
\(4\cdot6+5\cdot4=44\),
by the
four rows
of coefficients
of \(J\)
and five rows
of coefficients
of the
quartic.
No assumption
is made that
these leading
coefficients
never specialize
to zero.

We next
remove the
exact common
guard factors
in characteristic
zero, rather
than inferring
saturation
only from
modular gcds.

## 5. Exact guard factors, including possible overlaps and infinity

First, set
\[
                       g_0=\pi P_0 L_0 .
\]
It has degree
six with
nonzero leader.
The exact
identities
above give
\[
           J(\eta,\eta)
                    =\nu_0\,P_0(\eta)\pi(\eta)
                                   H_k(\eta)L_0(\eta)^2 .
\]
Indeed substitute
\(Z=P_0\pi\),
\(K_h(\eta,\eta)=P_0(\eta)\pi J_2\)
in (6).
At \(X=e\)
in the normalized
forward \(K_{\rm num}\),
the term with
\(X-e\) is
zero; using
(5) gives its
value as
\(12\pi P_0 N_e/P_t^2\)
in physical
units at
\(\eta\).
After the exact
two harmonic
divisions
\((e-1)(e-Y)=H_f(\eta)/t^2\),
this is the
polynomial
identity
\[
 K_f(\eta,\eta)
    =\frac{12t^2}{P_t^2}
          \pi(\eta)P_0(\eta)H_r(\eta)L_0(\eta).
\]
The reflected
identity is
the same
with \(t,P_t,H_r\)
replaced by
\(\bar t,P_r,H_f\).
These are
identities
after exact
polynomial
division and
do not
divide a
zero value
at a guard
root.
Thus
\(J(\eta,\eta)\)
and each
\(K_*(\eta,\eta)\)
are divisible
by \(g_0\)
as polynomials
in the parameter.
Modulo the
ideal \((g_0)\),
the three
polynomials
in \(X\) therefore
have the
common **monic**
linear factor
\(X-\eta\).
Both formal
determinants
in (7) are
zero modulo
\(g_0\):
equivalently,
evaluation at
the common
root gives
a nonzero
linear kernel
with last
coordinate
one.
This proves
exact divisibility
by the **product**
\(\pi P_0 L_0\),
even when
some of its
roots overlap.

Second,
we prove
exact divisibility
by the fourth
power of the
shared numerator
polynomial,
with the
required projective
multiplicity.
Let
\[
                       L(X)=L_f(X)L_r(X).
\]
From the
definitions,
\(A_f A_r=H_k L\).
At each
host \(x=p,q\),
the two
physical
constant numerator
values are
\(P_x-A_{1,x}\)
and
\(P_x-C_x^v\),
in their
corresponding
directions.
Moreover
\[
      \omega(x)A_{1,x}C_x^v e_x Z'(x)=-D
\]
at both
hosts, by
the definitions
of \(D,\rho,e_p,e_q\)
and
\(Z'(p)=(p-q)P_p\),
\(Z'(q)=(q-p)P_q\).
Consequently
\(D A_i(x)=-\nu_0 L(x)\)
at both
hosts, by
the exact
definition
of \(A_i\).
Both sides
are polynomials
of degree
at most two,
so there is
a fixed constant
\(d'\) such that
\[
                    \nu_0 L(X)+D A_i(X)=d'\pi(X).          \tag{8}
\]

Homogenize
the parameter
to projective
coordinates
\((Y,T)\),
\(\eta=Y/T\).
Use the
formal degrees
three for \(U\),
two for \(D_2,\pi\),
four for \(H_k,V_d\),
one for \(L_0\),
three for \(J_2\),
six for the
coefficients of
\(J\) and
four for those
of \(K_f,K_r\).
Homogenization
means padding
each coefficient
of \(\eta^j\)
by the corresponding
power of \(T\).
These formal
degree choices
are valid even
if a particular
algebraic
coefficient
of the highest
degree vanishes.

By multiplying
the two exact
forms for \(N_e\)
in (5) and
dividing their
common factor
\(H_k\), one has
the homogeneous
congruence
\[
             H_k L_0^2\equiv L D_2^2\pmod{U}
\]
in the
parameter
ring (homogenized
to degree six).
This division
does not
require \(H_k\)
to be invertible
modulo \(U\):
every product
of one
forward factor
and one
reflected
factor in (5)
already has
\(H_k=H_fH_r\)
as an exact
polynomial
factor.
Similarly the
exact formula
\(J_2=d_*U+D_2 A_i\)
gives
\(J_2\equiv D_2 A_i\)
modulo the
homogeneous \(U\).
In \(K_0\)
the second
term \(D J_2D_2\)
has homogeneous
degree padded
from five
to six
by a factor
\(T\).
The homogenized
identity (8)
therefore gives
\[
                K_0\equiv d'\pi D_2^2\pmod{U}.
\]
The increment
\(K_h\) is
congruent to
\(P_0\,\pi D_2 A_i(X)\)
modulo this
same homogeneous
\(U\).
Thus (6)
and (8)
give the
homogeneous
congruence
\[
              J\equiv
          \nu_0\,\pi D_2^2\,P_0(X)L_f(X)L_r(X)
                                               \pmod{U}.     \tag{9}
\]
At the same
time the
exact quartic
construction
in §4 shows
\(K_f\equiv
c_f \pi D_2 P_0(X)L_f(X)\)
and
\(K_r\equiv
c_r\pi D_2 P_0(X)L_r(X)\)
modulo homogeneous
\(U\),
for nonzero
fixed scalars
\(c_f,c_r\)
arising solely
from the
normalization
and harmonic
divisions.
Both linear
leaders of
\(L_f,L_r\)
are nonzero.
The fixed
arithmetic
below checks
nonzero formal
degree-three/
degree-two
resultant of
\(U,D_2\)
and degree-three/
degree-six
resultant of
\(U,g_0\).
Hence in
characteristic
zero their
homogeneous
polynomials
have no
common
projective
root.
In particular
\(U\) is
coprime to
\(\pi D_2\),
and to
\(g_0\).

At each
irreducible
factor of
the homogeneous
\(U\), the
leading
degree-four
coefficient
of either
\(K_*\)
is therefore
a unit in
the localization,
as its
congruence
is a nonzero
fixed scalar
times
\(\pi D_2\)
times the
nonzero
linear
leader.
By (9) the
quintic \(J\)
is zero
modulo the
degree-four
quotient
polynomial
\(K_*\) and
the homogeneous
\(U\).
Localize at
that irreducible
factor, divide
\(K_*\) by
its unit
leader to
make it monic,
and use
the rank-four
quotient
algebra in
\(X\).
Multiplication
by \(J\)
in this
algebra has
every entry
divisible
by the full
local power
of \(U\).
Its four by
four determinant
is consequently
divisible
by the
fourth power
of that
power of \(U\).
This determinant
differs from
the formal
Sylvester
determinant
only by
a power
of the
unit leading
coefficient.
Thus the
fourth power
of the full
homogeneous
\(U\) divides
both determinants
in (7).
This includes
the possible
factor \(T\)
at infinity
when the
actual affine
degree of
\(U\) is two:
the homogeneous
argument has
formal degree
three throughout.

Since this
homogeneous
\(U\) is
coprime
to \(g_0\)
and \(g_0\)
has its
nonzero
degree-six
leader,
both homogeneous
determinants
of degree
44 therefore
have the
exact common
factor
\[
                           U^4\,g_0
\]
of homogeneous
degree
\(4\cdot3+6=18\).
Write their
exact quotient
homogeneous
polynomials
as
\(\widetilde R_f,
\widetilde R_r\),
of degree
26.
All the
removed factors
are nonzero
at the actual
finite pole
parameter
by §§1--3:
\(\eta\ne p,q\),
\(P_0(\eta)\ne0\),
\(U(\eta)\ne0\),
\(L_0(\eta)\ne0\).
Thus the
two necessary
actual
equalities
are
\(\widetilde R_f(\eta,1)
=\widetilde R_r(\eta,1)=0\).

## 6. Complete exact finite-field certificate and characteristic-zero transfer

The standalone
replay uses
exact arithmetic
over the
field
\(\mathbb F_{491^2}\).
The prime
491 has
complete simple
fixed split
\(45,232,246,260,447\)
of the
degree-five
\(D_5\).
For each
of the
twenty ordered
distinct host
pairs, both
monic harmonic
quadratic
quotients
split in
this quadratic
finite field.
The checker
constructs
both roots
explicitly
using a
fixed nonsquare
and the
quadratic
formula, checks
their
distinctness
and equations,
and covers
all four
omitted-root
combinations.
There are
80 exact
algebraic
components.
No real
unfixed
pole value
is sampled
as a candidate.

In every
component
the checker
verifies
all fixed
coefficient
divisions,
the two
constant
numerator
linear leaders,
and the
nonzero
pole-tail
linear leader.
It verifies
the exact
divisions
in (5),
the fixed
identity (8),
the \(J_\eta\)
factor, and
the two
bivariate
harmonic
divisions.
The complete
products of
the formal
\(U,D_2\)
and \(U,g_0\)
coprimality
resultants
are respectively
10 and 240
in the
base field.
The forward
and reflected
linear leader
products are
both 203;
the pole-tail
leader product
is 372.
All are
nonzero.

The checker
constructs
the exact
cleared
polynomials
(6) and
§4, verifying
their
degree caps.
It evaluates
each formal
quintic/
quartic
Sylvester
determinant
at the
45 distinct
residue
parameters
\(0,\ldots,44\),
which
uniquely
determine
the degree
at most
44 coefficient
polynomial
by the
proved
cap.
The exact
Newton
interpolation
is checked
by evaluating
the recovered
polynomial
at all
45 points.
It then
divides
the exact
guard
product
\(U^4 g_0\),
checking
zero
remainder
in both
determinants.
Both recovered
quotient
polynomials
have degree
at most
26, precisely
as guaranteed
by the
homogeneous
factor
proof.
There are
78 components
with affine
degree pair
26/26,
one with
25/26,
and one
with 26/25.
Thus the
final
determinants
use formal
homogeneous
degree
26 on both
sides; the
occasional
single
leading
drop is
not discarded.

The exact
degree-26/
degree-26
Sylvester
determinants
of the two
quotients
are nonzero
in every
one of the
80 residue
components.
Their complete
product is
\(162\bmod491\),
which lies
in the
base field
(the whole
quadratic
root census
is included).
All calculations
are finite
field
operations;
the standalone
JavaScript
represents
elements
as two
base-field
integers
with a
fixed nonsquare
quadratic
relation.
At the
fixed prime
all integer
products
are within
its exact
integer
range.
Thus this
is exact
arithmetic,
not a
floating
residual
scan.

For every
characteristic-zero
ordered
fixed pair,
extend a
place above
491 to
the fixed
splitting
field and
then to
the omitted
quadratic
roots.
They are
integral
under the
monic
quadratic
and fixed
unit-leading
normalizations,
and their
reductions
occur among
the explicit
quadratic-field
roots
just checked.
Every fixed
coefficient
division
is a unit
under that
residue
map.
The exact
homogeneous
factor
proof in
§5 holds
in the
characteristic-zero
coefficient
field.
Its divisor
has integral
coefficients
and nonzero
reduction.
By the
elementary
valuation
version of
Gauss's
lemma, both
quotient
homogeneous
polynomials
have integral
coefficients:
otherwise
rescale a
quotient
by the
least
coefficient
valuation;
its primitive
reduction
times the
nonzero
divisor
would give
a contradiction
to integrality
of the
product.
Consequently
the actual
characteristic-zero
quotients
reduce to
the exact
affine
divisions
computed.
This argument
also covers
a leading
degree
drop of
\(U\) modulo
the prime
or at
infinity.
The final
formal
degree-26
homogeneous
Sylvester
determinant
therefore
has nonzero
reduction
at every
possible
fixed
component.
It is
nonzero
in characteristic
zero, so
the two
actual
quotients
cannot
have any
common
projective
root, in
particular
no common
real finite
\(\eta\).

This proves
the both-cross
unoccupied
affine-pole
exit with
the complete
guard
and infinity
transfer.
No integrality
or other
specialization
assumption
on an
actual
unknown
\(\eta\)
was used.
Only the
fixed
algebraic
coefficients
and their
earned
quadratic
roots were
reduced.

    sha256sum -c SHA256SUMS
    set -o pipefail
    node replay.js | diff -u replay.expected.txt -
