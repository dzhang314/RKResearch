# The equal-clock pair at stages four and five is not doubled

**Theorem.** In the real width-nineteen ordinary ERK12 aligned
late-surplus, full-spread, one-escape four/three chart,
\(c_4=c_5\ne\beta\). Therefore the unique nonmodel donor is
physical 4, physical 5 is a scored model, \(c_6\ne c_7\), and
exactly one of the mutually distinct harmonic sites 3,6,7 is an
early peer at the doubled fixed failure. The second early doubled
peer is in 8--11. The proof covers both backward stationarity
classes. It does not exclude that remaining chronology or all
width-nineteen tableaux.

By the [previous donor theorem](../erk12-nineteen-late-surplus-four-three-doubled-fourth-forces-third-donor/README.md),
the only remaining case with \(c_4=c_5=\beta\) has 3 nonmodel
and 6,7 distinct harmonic **model** sites. Stages 8 and 9 are
again new model sites. To exclude this case we first encode the
two unknown abscissae at 6,7 by a **single scalar** without ordering
the two roots. The same scalar is then constrained both by the
first nine actual rows and by the final reverse measurements.

## One parameter for both harmonic model abscissae

Let \(s=\beta/2,\ x=c/s,\ V=w/w_3,\ H(X)=X^2(2-X)\),
\(R(X)=\rho(sX)\), where the complementary cubic \(\rho\) has
leading coefficient \(-1\). Here \(w_3\ne0\), but \(w_3\ne\rho(s)\):
the actual stage 3 is not model. Set \(P=R/w_3\).
The two distinct normalized model clocks \(h_1,h_2\) at 6,7 are
roots of \(R-w_3H\). If this is a cubic, let \(r\) be its third
root, counted with multiplicity. Then
\[
 \begin{aligned}
 d&\coloneqq R(r),\qquad w_3=d/H(r),\\
 J_2(X)&\coloneqq\frac{H(r)R(X)-dH(X)}{X-r},\qquad
 L_2\coloneqq d-s^3H(r).
 \end{aligned}                                                     \tag{1}
\]
The degree-two \(J_2\) has roots \(h_1,h_2\) and leading
coefficient \(L_2\ne0\). Neither \(0\) nor 2 is a root of
\(R-w_3H\), and \(d\ne0\). In particular
\(J_2(2)=r^2R(2)\ne0\). The third root may coincide with \(h_1\)
or \(h_2\); (1) divides only by the monic polynomial \(X-r\)
and does not divide by a root difference. If the cubic term
instead cancels, then \(w_3=s^3\) and the two roots are dealt
with separately below. A degree below two cannot have the two
distinct required roots, since \(R(0)\ne0\).

## The fourth input and the new ninth-row equation

Keep the three genuine inputs \(z_1,z_2,z_3\), with scalar parts
\(N_1=X^2(X-2)^2,\ N_2=X^3(X-2)^2,\ N_3=-W_0\), from (1)
of the [previous theorem](../erk12-nineteen-late-surplus-four-three-doubled-fourth-forces-third-donor/README.md).
Introduce a fourth input
\[
   N_0(X)\coloneqq X(X-2)(X-1)J_2(X),\qquad
   z_0\coloneqq N_0(x)+\gamma d_f.                               \tag{2}
\]
Its scalar part has degree five. The dirty correction cancels
2; the polynomial cancels the origin, nonmodel 3, the doubled
pair 4,5 and both model roots at 6,7. Thus all four inputs vanish
through seven. The fourth physical input in the order
\(z_0,z_1,z_2,z_3\), namely \(z_3\), even vanishes through eight.

Write \(y=x_8,\ X=x_9\). Up to the common nonzero factor
\((y-2)J_2(y)/d\), the input column at stage eight is
\[
                   (d\,y(y-1),\ y-r,\ y(y-r),\ 0)^\top.          \tag{3}
\]
Indeed at this model site \(P(y)-H(y)=J_2(y)(y-r)/d\).
The ninth primitives are all multiples of (3), including when
\(y=r\); we will not divide by \(y-r\).

To compute the four primitive polynomials \(Y_i(X,y)\), use the
actual two-peer interpolation from the previous theorem, now with
the two model nodes \(h_1,h_2\) instead of \(1,a\). For \(I_i=\int_0^X
N_i\), the genuine primitive on model rows is \(I_i+P C_i\)
with \(C_i\) cubic. It interpolates \(-I_i/P\) at
\(h_1,h_2,y\) and \(-q_2I_i(2)\) at 2. The number \(q_2\) uses
the actual two doubled amplitudes. With \(l\) the affine
interpolant of \(W_1+W_0/P\) at the harmonic models, write
\[
  B\coloneqq[W_0+(W_1-l)P]/J_2,\quad
  L\coloneqq l+J_2 B(y)/P(y),\quad
  q_2\coloneqq[L(2)-W_1(2)]/W_0(2).
\]
These identities use the true zero of \(z_3\) at physical 8.
Clear \(P(y)(I_i+P C_i)/[J_2(X)(X-y)]\) by the *same*
nonzero scalar in \(r\) for all four inputs. Denote the results
by \(Y_i\); a division ledger follows. The consequence of (3) is
three equations:
\[
 F\coloneqq Y_3=0,\qquad
 G\coloneqq Y_2-yY_1=0,\qquad
 K\coloneqq(y-r)Y_0-dy(y-1)Y_1=0.                               \tag{4}
\]

The fourth equation \(C(X,y)=0\) comes from the
[reverse-clock reconstruction](../erk12-nineteen-late-surplus-four-three-last-two-clock-reconstruction/README.md).
Its four known early labels have hull proportional to
\(J_2(U/s)(U-sy)(U-sX)\). At a complementary root \(u\) of
\(\rho\),
\[
                  J_2(u/s)=-dH(u/s)/(u/s-r).
\]
Thus each cleared interpolation summand indexed by \(u\), whose
other two roots are \(v,w\), has, up to a common nonzero constant,
the variable factor
\[
 (u/s-r)\!\!\prod_{z\in\{v,w\}}\!\!H(z/s)(z-sy)(z-sX).
\]
Keep also its original constant \(u^2(u-\epsilon)^2\) and
the quadratic with roots \(v,w\). The resultant of this
interpolant with the actual reverse fifth-clock quadratic is
\(C\). It has degree at most 2 in \(r\), and 4 each in \(X,y\).
Since \(d\ne0\), none of the three \(u/s-r\) is a physical zero.

## Exact projection, with all removed factors accounted for

The following details pin the polynomial scaling and make the
small degree counts reproducible. Put \(q=J_2(2)\),
\(\widehat P=H(r)R\), and \(T_0=W_0(2)\ne0\). Then
\[
 l_* =q(-X+4/3)+\frac{q-J_2(X)}{3(X-2)},\qquad
 B_*=\frac{qdW_0+(qW_1-l_*)\widehat P}{J_2}.
\]
Here \(l=l_*/q\), because \(W_1+W_0/H=-X+4/3+1/[3(X-2)]\)
at the two harmonic sites. Also \(B=B_*/(qd)\).
The common factor multiplying
\(P(y)(I_i+PC_i)/[J_2(X)(X-y)]\) to obtain \(Y_i\) is
\(d^2q^2T_0L_2^4/[r^6(r-2)L_2^4]\). The checker retains both
occurrences of \(L_2^4\): it first performs polynomial remainder
arithmetic against the nonmonic \(J_2\), then checks the exact
common division. To interpolate \(-I_i/H\) at \(h_1,h_2\) one
reduces \((I_i/X^2)(q-J_2)/(X-2)\) modulo \(J_2\); the four
pseudo-division steps clear its leading coefficient. All
remaining divisions in \(X\) are checked identically. Define
\[
 Q_*(y)\coloneqq
  \frac{B_*(y)\widehat P(2)-\widehat P(y)B_*(2)}
       {(y-2)r^4(r-2)} .
\]
This is a nonzero scalar multiple of the regular collision
polynomial at every physical \(r\). Both early doubled amplitudes
are distinct, nonzero and nonmodel, so the [actual two-amplitude
identity](../erk12-nineteen-late-surplus-four-three-paired-finite-clock-patterns/README.md)
implies \(Q_*(y)\ne0\). The same derivation applies to either
choice of harmonic interpolation nodes. The physical eighth row
also has \(R(y)\ne0\).

Form three projected polynomials (nominal homogeneous degrees
\(3,3;\ 3,4;\ 3,3\), respectively):
\[
 U\coloneqq\frac{\operatorname{Res}_X(F,G)}{dR(y)^2Q_*(y)},\quad
 M\coloneqq\frac{\operatorname{Res}_X(F,C)}{d^2R(y)^4},\quad
 V'\coloneqq\frac{\operatorname{Res}_X(F,K)}{dR(y)^2Q_*(y)} .
                                                                    \tag{5}
\]
The characteristic-zero calculation confirms *each exact division*
and gives respective bidegrees in \((r,y)\) of \((2,7),(4,8),(11,10)\).
In particular the two scalar resultants in \(y\) of \((U,M)\) and
\((U,V')\) have \(r\)-degrees at most
\(7\cdot4+8\cdot2=44\) and \(7\cdot11+10\cdot2=97\).

Both scalar resultants are divisible already in characteristic zero
by \(d^8\). Indeed at each of the three simple roots \(r_0\) of
\(d=R(r)\), the point \(y=r_0\) has total multiplicities at least
\(2,4,4\) in \(U,M,V'\), respectively. The checker verifies all
lower partial derivatives over the degree-eight Lobatto splitting
field and the full \(y\)-degree of \(U\) at each \(r_0\). The
[local resultant estimate](../erk12-nineteen-late-surplus-four-three-paired-six-seven-exclusion/README.md)
therefore forces multiplicity at least eight in each scalar
projection. At a good prime above 1021 their reductions attain
degrees 44,97, with common divisor **exactly** the reduction of
\(d^8\) (degree 24), in every one of the four ordered-pair
Galois orbits. The quotients by the monic normalization of
\(d^8\) have full degrees and nonzero resultant after reduction;
their characteristic-zero resultant is therefore nonzero. No
admissible \(r\) can annul both projections in (5).

## The separate leading-degree drop

If \(w_3=s^3\), then \(P=R/s^3\) is entirely fixed. The two
scored clocks are the roots of the quadratic \(P-H\); they need
not include 1. For each fixed pair use just \(F,G,C\) from the
previous theorem, interpolating at these **two** roots, \(2\)
and the unknown \(y\). The product with the cleared Cauchy
interpolant at two different complementary roots proves
\(P(y)^2\) divides both projected polynomials, exactly as in that
theorem. At the splitting prime 1021 all twenty ordered pairs
have two distinct harmonic roots, unit interpolation denominators
and reduced univariate projections of the full degrees 9 and 14
with gcd 1. This projective certificate excludes the degree drop;
it is not assumed away in the finite-\(r\) calculation.

Combining the two cases excludes the last possible donor when
4,5 are doubled. The earlier [chronology](../erk12-nineteen-late-surplus-four-three-early-doubled-peer/README.md)
and donor results give the physical consequences stated above.
The accompanying checker is an exact characteristic-zero argument
with modular nonvanishing certificates, not a Lean-native endpoint.
