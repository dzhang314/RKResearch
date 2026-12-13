# A shared-denominator obstruction excludes stage eleven in the fixed Gauss live-pool chart

**Exact scope.** Take an original real ordinary width-twenty
DIRK14 tableau with \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), strict cyclic support \(R=\operatorname{supp}\xi\),
hidden cubic, and an actual affine \(M_2\) zero at a live-signed-pool
triple of clock \(\rho\). Use the fixed Gauss allocation with
two ordinarily weighted exterior cleans, literal unweighted
exterior ghost, and physical \(i,j<a<t<\omega\), where \(i,j\)
are the two unweighted pole peers and \(\omega\) the unique
ordinarily weighted pole. Then physical \(a=11\) is impossible,
independently of the subsequent position of \(t\) and the repeat
count with exterior clocks. With the previous windows this
closes the exact two-clean live-pool triple. Weighted-origin
triples, other rank tuples and unrestricted DIRK14 remain separate.

## 1. True original third read and a common affine factor

Use the [earlier upper-cap proof, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-twelve-upper-cap/README.md#1-two-original-reads-on-every-strict-early-off-pole-raw).
The monic \(P\) is the Gauss complementary quartic to the
three distinct proper labels \(a,t,\rho\). The true
grade-six \(F=C(C-\rho I)M\), with the actual pure \(s\)
entry cleared in \(M=P(c)-v\), has scalar model
\[
                         p(X)=X(X-\rho)P(X).
\]
It is supported only on the actual \(a,t\); the literal
ghost and full physical pole are killed, and all off-pole
\(R\) entries cancel. Thus \(AF\) is zero strictly before
\(a\). Its model read at every strict early off-pole raw
gives the polynomial
\(\Psi=Jp+P U_3\), \(\deg U_3\le3\), vanishing at its
actual clock. Here \(Jq(X)=\int_0^X q\).
The same prior proof pays \(A_{aa}\ne0\) and the true
\(KF\) scalar coefficient nonzero by its physical value
\(-A_{aa}^2 a(a-\rho)P(a)\).
It yields another polynomial
\[
                \Phi=L_6+L_7+P U_4,\qquad \deg U_4\le4,
\]
vanishing at the same actual early off-pole clocks.
Recall that \(\Psi\not\equiv0\) by the degree-seven
primitive and the four distinct \(P\) root derivatives.

Now read the original \(A(CF)\), with \(CF\in E_7\).
It is zero on every physical row strictly before \(a\)
by the same support and triangularity. Its scalar model
is \(J[Xp]\); its grade-eight error is in the true
[original live-triple \(F_8\) band, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-ten-three-repeat-commutator/README.md#1-exact-original-grade-eight-decomposition).
The \(Z\) term is zero at the actual earlier off-pole
\(R\) raws. There the error is exactly of the form
\(P(c)U'_4(c)+\gamma(L_6+L_7)(c)\) for some real
polynomial \(U'_4\) of degree at most four and one shared
real scalar \(\gamma\). Subtract \(\gamma\Phi\) from
that zero polynomial read at those very rows.
This yields a third polynomial
\(\Theta=J[Xp]+P U''_4\) of degree at most eight
vanishing at all the early off-pole clocks. No assumption
that \(A(CF)\) itself has zero scalar error was made.

If \(a\) is physical stage eleven, there are six distinct
early off-pole clocks: the other five actual raws in its
inclusive prefix are \(O,s,i,j,a\). Their degree-six
hull \(W_6\) thus divides all three read polynomials:
\(\Psi=W_6 L\), \(\Phi=W_6 B\), and \(\Theta=W_6 C\),
where \(L\) is affine and nonzero, and \(B,C\) have
degree at most two. At the four fixed Gauss roots \(x_i\)
of \(P\), define
\[
 \zeta_i=7(Jp)(x_i),\qquad \eta_i=7(J[Xp])(x_i),
       \qquad f_i=L_6(x_i)/\zeta_i,\quad g_i=\eta_i/\zeta_i .
\]
The unit proof below gives \(\zeta_i\ne0\); hence
\(W_6(x_i),L(x_i)\ne0\) as well.
The two tuples \(L(x_i)f_i\) and \(L(x_i)g_i\) must
then each be values of a degree-at-most-two polynomial,
respectively \(B/7\) and \(C\). We use these as product
equations; no division by the supplied linear factor
at any node is required.

## 2. Fixed-field setup and the first fit

Work at the fixed Gauss place from the
[stage-nine local proof, §3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-nine-adjacent-exclusion/README.md#3-the-actual-distinct-gauss-labels-cannot-satisfy-4).
Write \(c=1/2,\ x=c+\pi z\), using one common centered
noncentral Gauss root \(\pi\), \(v_\pi(\pi)=1,\ v_\pi(7)=6\).
The slopes \(z_i\) of the four \(P\) roots, and
\(A=(a-c)/\pi,\ T_0=(t-c)/\pi,\ r=(\rho-c)/\pi\),
have the seven distinct residues of \(\mathbb F_7\).
Write \(P_z(Y)=\prod_i(Y-z_i)\), and for values at
its four distinct roots let
\[
                         \Delta h=\sum_i h(z_i)/P'_z(z_i).
\]
The denominators are units. This is the degree-three
interpolation coefficient; it annihilates quadratics
and sends \(z^3\) to one, exactly.
The two fit conditions become
\(\Delta(\ell f)=\Delta(\ell g)=0\) for a nonzero
affine \(\ell\) in \(z\).
These are two homogeneous linear equations in its
two coefficients over the fixed Gauss field (including
the chosen \(\pi\)). Existence of the real fit implies
their determinant is zero as an algebraic element.
We may therefore take a nonzero solution over the
local field and scale its coefficients so that both
are integral and at least one is a unit. This does
not reduce any real tableau coefficient, or assume
that an arbitrary replacement affine factor has
nonzero evaluation at every node.

Here is the additional Hensel precision beyond the
preceding cap. The scaled centered sextic
\[
            G(\pi Y)/(429\pi^6)=Y^6+b_4Y^4+b_2Y^2-1-b_4-b_2
\]
has \(v_\pi(b_4)=4,\ v_\pi(b_2)=2\) and
\(b_2/\pi^2\equiv315/35=2\pmod\pi\).
Indeed \(429\pi^6/35\equiv1\pmod\pi\) by the
Eisenstein equation at \(\pi\). For a nonzero
Teichmüller sixth root \(\mu\in\mathbb Z_7\),
its scaled root \(Y_i\) satisfies
\[
             Y_i=\mu+\pi^2 h_i+O(\pi^3),
 \qquad h_i\equiv-2(\mu^2-1)/(6\mu^5)
                         =2(\mu^3-\mu)\pmod\pi .
\]
This follows by substituting in the polynomial,
using its unit derivative modulo \(\pi\) and
\(b_4=O(\pi^4)\).
The actual centered zero uses \(\mu=h_i=0\).
Since \(z_i=Y_i/2\), this gives
\(z_i-\mu/2=\pi^2(z_i^3-2z_i)+O(\pi^3)\).
Also \((\mu/2)^7-\mu/2\in7\mathbb Z_7\), and
raising the \(O(\pi^2)\) correction to the seventh
power changes \((\mu/2)^7\) only by \(O(\pi^8)\).
Thus
\[
                      z_i^7-z_i
                           =-\pi^2(z_i^3-2z_i)+O(\pi^3).
\tag{6}
\]

Let \(C_0=7(Jp)(c)\), a unit with
\(C_0\equiv c^7=4\pmod\pi\) from the monic degree-six
term of \(p\); the lower denominators are at most six.
As in the prior cap, the rescaled integral of
\((c+\pi y)(y-r)P_z(y)\) has one denominator-seven
term with coefficient \(\pi\), yielding
\(\zeta_i=C_0+\pi^7z_i^7+O(\pi^{12})\).
Hence (6) gives this through order nine.
The Legendre formula gives
\(L_6(x_i)=C_6+B_2\pi^8z_i^2+O(\pi^{10})\),
where \(C_6=-5/16\equiv1\) and
\(B_2=105/(4\pi^6)\equiv5\pmod\pi\).
Therefore, after subtracting an affine polynomial,
\[
 \frac{f_i-C_6/C_0+(C_6/C_0^2)\pi^7 z_i}{\pi^8}
       =(B_2/C_0)z_i^2+(C_6/C_0^2)\pi(z_i^3-2z_i)
                                                   +O(\pi^2).
\tag{7}
\]
Subtracting affine terms is legal because their
product with \(\ell\) is at most quadratic.

Write \(\ell=\ell_0+\ell_1 z\).
Modulo \(\pi\), the condition for (7) says
\((B_2/C_0)\bar\ell_1=0\) using
\(\Delta z^3=1,\Delta z^2=0\).
Thus its constant is a unit and we can normalize
\(\ell_0=1\). Write \(\ell_1=\pi u\).
The coefficient of order one in the same condition
is \( (B_2/C_0)\bar u+C_6/C_0^2=0\).
Using the stated residues gives \(\bar u=1\).
In particular every local candidate for both fits
must satisfy
\[
                         \ell\equiv1+\pi z\pmod{\pi^2}.
\tag{8}
\]

## 3. The second fit gives incompatible residue conditions

Put
\[
 G_5(Y)=(Y-r)P_z(Y),\quad
 s_1=r+\sum_i z_i,\quad
 k=2c-\pi s_1,\quad
 H(Y)=\int_0^Y G_5,\quad
 H_2(Y)=\int_0^Y (y^2+s_1 y)G_5(y)\,dy .
\]
Both primitives have integral coefficients at \(7\).
For \(H_2\), the only potentially bad integration
denominator is \(7\), and the coefficient of \(y^6\)
in its integrand is exactly zero by the definition
of \(s_1\).

Let \(\zeta_0(Y)=7(Jp)(c+\pi Y)\) and
\(\zeta_1(Y)=7J[Xp](c+\pi Y)\).
In original \(X\) the coefficient of \(X^5\) in
\(p=X(X-\rho)P\) is \(-5c-\pi s_1\).
Thus the coefficient of \(X^6\) in \((X-k)p\) is
exactly \(-7c\). It follows that
\(D=J[(X-k)p](c)\) is integral at \(7\): the only
potential denominator \(7\) cancels on that
coefficient, and the degree-eight denominator is
a unit. The exact centered difference is
\[
 \zeta_1(Y)-k\zeta_0(Y)
       =7D+7\pi^6[(-c^2+c\pi s_1)H(Y)+\pi^2 H_2(Y)] .
\tag{9}
\]
Indeed the rescaled integrand factor is
\((c+\pi y)^2-k(c+\pi y)
=-c^2+c\pi s_1+\pi^2(y^2+s_1 y)\).
Equation (9) includes the actual orientation and
the common \(7\pi^6\) from the five centered factors
and the change of variable.

Subtract the constant \(k+7D/C_0\) from \(g_i\)
and divide by \(7\pi^6\).
Modulo \(\pi^2\), the added term involving
\((D/\pi^6)(1/\zeta_i-1/C_0)\) is the affine
\(-\pi D z_i/C_0^2\) by (6); it has no
effect after multiplying by \(\ell\) and applying
\(\Delta\). The other term is
\((-c^2+c\pi s_1)H(z_i)/C_0\) modulo \(\pi^2\),
a unit scalar times \(H(z_i)\).
Thus (8) and the second fit give
\[
                         \Delta H+\pi\Delta(zH)
                                      \equiv0\pmod{\pi^2}.
\tag{10}
\]

Here are the two finite-field hand identities in (10).
Use bars implicitly for reduction in this paragraph.
Let \(P_z=Y^4-sY^3+bY^2-vY+w\).
The cubic coefficients of \(Y^4,Y^5,Y^6\) reduced
modulo \(P_z\) are \(s,s^2-b,s^3-2sb+v\).
Using the top coefficients of \(H=\int(Y-r)P_z\)
gives
\[
 \Delta H=(s^3-2sb+v)/6-(s+r)(s^2-b)/5
                    +(b+rs)s/4-(v+rb)/3
          =3s^3+v-rs^2+5rb
                  \quad\text{in }\mathbb F_7 .
\]
The seven residues of the Gauss slopes are the whole
of \(\mathbb F_7\); the three omitted ones are
\(A,T_0,r\). Write \(u=A+T_0+r\),
\(b'=AT_0+Ar+T_0r\), \(v'=AT_0r\).
Their combination with \(P_z\) gives
\(s=-u,\ b=u^2-b',\ v=-u^3+2ub'-v'\)
from the zero first three elementary sums of
\(Y^7-Y\). Substitution and collection yield
\[
                     \Delta H=(A-T_0)^2[3(A+T_0)+r] .
\tag{11}
\]
For example with \(s_0=A+T_0,\ p_0=AT_0\) the
collected form is
\(s_0(3s_0^2+2p_0)+r(s_0^2+3p_0)\), which is
exactly (11) in characteristic seven.
Since the omitted residues are distinct, (10)
requires \(r=(A+T_0)/2\) in the residue field.

All actual slopes are congruent modulo \(\pi^2\)
to their Teichmüller-half lifts in the unramified
base \(\mathbb Z_7\). The coefficients of \(H\)
(use only denominators up to six) and all the
divided-difference weights (unit denominators)
therefore agree modulo \(\pi^2\) with those
computed on the base-field lifts. Since
\(\Delta H\equiv0\pmod\pi\), that integral
base-field value is divisible by \(7\); hence
\(\Delta H=O(\pi^2)\) in the actual local field.
Equation (10) now requires \(\Delta(zH)\equiv0\pmod\pi\).

For this last condition translate the reduced variables
by \(r\), writing \(u_*=Y-r\). The omitted residues
become \(0,v_*,-v_*\) with \(v_*\ne0\).
The polynomial \(Y^7-Y\) is translation invariant
over \(\mathbb F_7\), and \(v_*^6=1\).
Thus the reduced translated \(P_z\) is
\(u_*^4+v_*^2 u_*^2+v_*^4\), and the derivative
of the translated \(H\) is
\(u_*^5+v_*^2u_*^3+v_*^4u_*\).
A primitive modulo this quartic has remainder
constant \(+(v_*^4/4)u_*^2\):
use \(u_*^4\equiv-v_*^2u_*^2-v_*^4\) and
\(u_*^6\equiv v_*^6\).
Additive constants in the translated primitive
do not affect \(\Delta\) after one multiplication
by \(z\). The cubic remainder coefficient of
\(zH\) is therefore \(v_*^4/4\ne0\), contradicting
(10). This second hand identity excludes all
actual fixed Gauss roles, without a role scan.

The [earlier physical window](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-twelve-upper-cap/README.md)
left only \(a=11\) in the exact late-pole two-clean
chart. This proof removes that position for every
later \(t\). The earlier
[reverse-orientation exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-reverse-complete/README.md)
and its census ingress leave no other physical
two-clean live-signed triple. No weighted-origin
live triple or unrestricted stage-count claim
follows. There is no numerical replay.
