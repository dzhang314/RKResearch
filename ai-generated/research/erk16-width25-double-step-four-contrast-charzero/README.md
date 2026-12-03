# Characteristic-zero rank-five four-contrast exit by exact contact divisibility

The [direct characteristic-103 proof](../erk16-width25-double-step-four-contrast-103/README.md)
has an exact characteristic-zero counterpart. This
excludes the original width-25 rank-five four-
contrast cell with fifteen distinct physical
seeds, \(f_6,f_7,f_8=(7,8,10)\) and sixth fit rank
two, over every characteristic-zero field.
The original five-degree fit, physical origin and
measured spill ratios are those of the cited
proof. No additional stage-order or forward
zero tests are assumed. This is not an
unrestricted width-25 theorem.

## 1. The exact outer pencil

Use exactly the scalar system of the direct proof.
Let \(A=J_6,\ B=J_7\) be the two monic Jacobi
polynomials for weight \(w(X)=X(1-X)\).
Let \(u,a,z\) be the three original nonzero
contrasts in chronology; \(a\) is the middle one.
They are distinct and none is one.
For \(F=qZ_3,\ Z_3=(X-u)(X-a)(X-z)\), the six true
global moments give
\[
                  F\in \operatorname{span}(A,B,XB).
\]
The exact rational Jacobi coefficients have integral
reduction at 103, and \(A,B\) are coprime, with \(B\)
simple and nonzero at 0 and 1. These facts hold
over characteristic zero by the monic geometric
reductions at 103. If \(u,z\) are not both roots
of \(B\), their two evaluation rows are independent,
as in the direct proof. Up to nonzero scale,
\[
 F=B(u)B(z)A+(\mu+\nu X)B,\qquad
 \mu=\frac{uB(u)A(z)-zA(u)B(z)}{z-u},\qquad
 \nu=\frac{A(u)B(z)-B(u)A(z)}{z-u}.
\]
The fractions are exact polynomial divided
differences. Put \(W=F/((X-u)(X-z))\),
\(V_a=W(a)\), and
\(q_a=(W(X)-W(a))/(X-a)\), all formed as polynomial
identities. At an actual middle root \(V_a=0\),
this \(q_a\) is the actual projective fit.
The other four equations are the two outer
primitives and the left and right spill ratios
of the direct proof.

## 2. Exact divisor powers for the generic degree-eight case

In the \(\nu\ne0\) chart, \(W\) has degree six in
its evaluation argument and top coefficient \(\nu\);
its next coefficient is \(\mu\) modulo \(\nu\).
The replay verifies that \(\nu,\mu\) are coprime
and that \(\nu\) shares no factor with
\(uz(1-u)(1-z)(z-u)\). Let \(t\) be a local
parameter at an irreducible divisor of \(\nu\);
write \(m=v_t(\nu)>0\). The next coefficient of
\(W\) is a unit. Exactly one root of \(V_a=W(a)\)
then escapes with \(v_t(a)=-m\), while the other
five are integral. For example this follows by
taking the reciprocal polynomial: its reduction
has a simple root at zero, and that root's valuation
is \(m\). The formal valuations may be taken in an
algebraic closure of the completed field. Setting
\(a\) to an escaping root makes \(q_a=W/(X-a)\);
its polynomial coefficients all have valuation
at least \(m\), by the expansion in \(X/a\) at
fixed \(X\).

Take the four fixed middle-variable resultants of
\(V_a\) with the two outer and two spill equations,
in that order. Their other input degrees in \(a\)
are five, five, fifteen and fifteen, by exact
support checks. For an outer evaluation at the
escaping root its coefficients in \(q_a\) are
integral at \(t\), so its valuation is at least \(m\).
The resultant product formula supplies another
\(5m\) from the leading coefficient of \(V_a\).
All the other roots are integral and contribute
nonnegative valuations. Hence \(\nu^6\) exactly
divides both raw outer resultants.

For either spill, the polynomial \(\eta(a)\) at the
escaping root has valuation at least \(7m\):
\[
 \eta(a)=\int_0^1 w(X)\frac{F(X)}{X-a}\,dX
       =-\sum_{j\ge0}a^{-j-1}\int_0^1 w(X)F(X)X^j\,dX .
\]
The first six terms are zero by the exact algebraic
Jacobi moments of \(F\). This is a formal local
series calculation of a scalar polynomial, not
extra ordinary order. The endpoint-dependent
primitive up to \(a\) or from \(a\) loses at most
\(7m\): its degree in the endpoint is at most
eight, and every coefficient of \(q_a\) gains
\(m\). Thus the term \(\eta(a)\) times that
primitive is integral. In the other term, the
factor \(a\) or \(1-a\) loses at most \(m\), and
the primitive at a fixed end gains \(m\).
Hence both spill evaluations at the escaping
root are integral; the leading-coefficient
factor supplies \(15m\). This proves exact
divisibility by \(\nu^{15}\) of the spill
resultants, without expanding either large
integer polynomial.

The left/right unmasked primitive inputs have
additional factors \(u^2,(1-z)^2\), respectively.
Each spill input has \(u\) or \(1-z\), respectively,
because the term at its fixed end vanishes to at
least this order. The middle polynomial has
degree six. Thus we may divide the four raw
middle resultants by
\[
 u^{12}\nu^6,\quad (z-1)^{12}\nu^6,\quad
 u^6\nu^{15},\quad (z-1)^6\nu^{15},
\]
respectively. All factors are nonzero on the
actual branch. Their quotients \(G_0,G_1,G_2,G_3\)
have bidegree bounds \((60,30),(30,60),(84,78),(78,84)\)
from the exact supports of the inputs and the
fixed resultant degrees. The divisors are
primitive at 103 (their polynomial reductions
are nonzero), so exact division leaves coefficients
integral there by Gauss's lemma. Reduction gives
exactly the modular filters. Their computed
bidegrees are equal to all four bounds, so those
degrees are exact over \(\mathbb Q\), too.

## 3. Finite Jacobi-root contacts force the exact projected factor

At any pair of distinct roots \(u_0,z_0\) of \(B\),
all coefficients of \(F,W,V_a,q_a,\eta\) vanish
to order at least one in the local ideal
\((u-u_0,z-z_0)\). Indeed the three coefficients
of the cross pencil vanish, and the polynomial
divided remainders are linear in them. Also
\(\nu\) has order exactly one there, by
\(A(u_0)B'(z_0)\ne0\) and \(z_0-u_0\ne0\).
The ordinary primitives are linear in \(q_a\)
and the spill equations are bilinear. The fixed
middle resultants thus have local orders at
least \(11=5+6\) in the two outer cases and
\(27=15+2\cdot6\) in the two spill cases.
After the preceding divisions the local contacts
of \(G_0,G_1,G_2,G_3\) have orders at least
\(5,5,12,12\). The coordinate factors removed
are units at these Jacobi roots.

Here is the needed local resultant inequality.
Let \(t=u-u_0\), and suppose two polynomials
\(f,g\) meet at \(\ell\) distinct finite coordinates
\(z_i\), with contacts at least \(m,n\),
respectively. Assume their fixed polynomial
degrees in \(z\) are at least \(\ell m,\ell n\).
Then
\[
                   v_t \operatorname{Res}_z(f,g)\ge \ell mn .
\]
To see it, first remove any coefficient-wise
powers \(t^e,t^f\) from the two forms. If either
removed exponent is already at least its
contact bound the resultant's homogeneity
immediately gives the result. Otherwise replace
the contact bounds by \(m-e,n-f\); the removed
powers contribute at least
\(\ell(en+fm)\), so it suffices to prove the
bound for the two coefficient-wise primitive
forms. Choose a constant projective change of
the \(z\) variable so that the reductions of
both forms are units at infinity and no marked
point moves to infinity. The determinant
multiplier is a \(t\)-unit. Both leading
coefficients are now units and all roots are
integral. For the roots \(r_i\) in a marked
cluster, the contact of the first form implies
\[
                  \sum_i\min(1,v_t(r_i-z_0))\ge m-e .
\]
Indeed substitute \(z=z_0+tX\) and use the
multiplicative Gauss valuation on its root
factorization; factors from other clusters
have valuation zero. At each such \(r_i\),
the other form has valuation at least
\((n-f)\min(1,v_t(r_i-z_0))\). The resultant
product over roots now gives the required
sum; other integral roots add only
nonnegative terms. This also explains why
possible mixed or infinite roots before the
unit-leading change cannot subtract a
valuation contribution.

For each root \(u_0\) of \(B\), there are six
distinct other roots \(z_0\). The exact
degree bounds of the filters meet the stated
thresholds \(6\cdot5\) or \(6\cdot12\).
Every \(\operatorname{Res}_z(G_0,G_j)\) for
\(j=1,2,3\) is thus divisible by \(B(u)^{150}\).
The symmetric argument in the other
elimination direction gives \(B(z)^{150}\).
The first outer-outer projection has degree
at most \(60\cdot60+30\cdot30=4500\) in either
axis. Its modular degree is **exactly 4500**;
the exact leading coefficient is therefore
a unit at 103. The direct modular projection
gcds are exactly \(B^{150}\). After dividing
the exact projections by this exact factor,
any common factor over \(\mathbf Q\) would
retain its degree in the modular gcd, by
the preserved leading coefficient of the
first normalized projection and Gauss's
lemma. Hence both \(u,z\) must satisfy \(B\)
in characteristic zero. This contradicts
the generic \(\nu\ne0\) chart.

## 4. Lower degree and fixed-root panels

For the nondegenerate degree-seven panel,
\(\nu=0\) and \(A(u),B(u)\ne0\). Write the
pencil as \(A(u)B(X)-B(u)A(X)\). Its successive
divided differences at \(u,z,a\) give the
same normalized \(q\) at a solution. The exact
two middle resultants using just the outer
stop equations, stripped by the respective
nonzero guards \(u^{10}A(u)^5\) and
\((z-1)^{10}A(u)^5\), are verified directly.
Their exact \(u\)-projections against \(\nu\)
both have degree 240, preserved at 103, and
their modular gcd is one. They cannot have
a common \(z\) in a characteristic-zero
field.

For the other panels the direct proof already
uses only integral functions of ordered
distinct roots of \(J_6\) or \(J_7\). Over
\(\mathbf Z_{(103)}\) adjoin those roots by
monic divided remainders. The finite free
root algebras reduce to products of fields
after extending the residue field to the
specified splitting field. In the \(J_7\)
triple case the \(2\)-by-\(2\) determinant
is nonzero at every geometric fibre, so
it is a unit in the finite free algebra at
103. In the \(J_6\) triples and \(J_7\)
pairs the two outer primitive elements have
no common zero at any geometric fibre, so
their ideal is the unit ideal modulo 103.
Lifting a combination equal to \(1\) modulo
103 gives \(1+103h\), a unit by its
multiplication determinant. Thus their
ideal is the whole local algebra and
there is no common zero in characteristic
zero. No reduction of arbitrary stage
coordinates is used. This exhausts the
pencil degrees and the dependent outer
rows.

Run with Python and python-flint, with the
pinned direct characteristic-103 packet as an
adjacent directory:

    python3 replay.py
