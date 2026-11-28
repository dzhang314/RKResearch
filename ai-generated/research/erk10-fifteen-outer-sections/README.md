# Rational host pivots and constructive outer sections

This concerns the regular non-origin single-pair ERK10 chart
\((0,a,b,c,c,d,e,f,g,h,R)\) and its existing
[head Möbius relation](../erk10-fifteen-head-mobius/README.md)
and [inverse late pencil](../erk10-fifteen-nonorigin-inverse/README.md).
It supplies new exact rational subfamilies and sharper necessity
results, **not** a rational 15-stage tableau or a change of stage bound.

## The actual prescribed-host pivot is always paid over Q

Write \(T=(Y-f)(Y-g)(Y-h)\), \(B=Y(Y-1)(Y-c)\),
\(X=Y(Y-c)\), \(P_\tau=X+\tau(1+\omega Y)\) and
\(E_i=I(Y^iBTP_\tau)\).
Keep the actual cofactor \(A_0(Y)=k+\ell Y\) and
\(\tau\ell=R E_0-E_1-2\tau k/c\).
The previous head Möbius theorem gives \(J_1\ne0\) and
\[
 s=a+b=c/2+\rho p,\qquad p=ab,\qquad
 \rho=J_0/J_1=\rho_0(c,f)-c/(2\tau).
\]
An actual tableau cannot have \(c\rho=2\), because that
would give \((a-c/2)(b-c/2)=0\), forbidden by the
paid head score ratios. Put
\[
 \beta=E_1-cE_0/2,\qquad
 \Gamma=RcE_0-2\tau k,\qquad
 \mathcal D=(c\rho-2)\Gamma+2c\beta.
\]
Substitution into the actual head row gives
\[
                 \mathcal D\,p=R c^2\beta .
\]
The affine host has the identity
\[
        \tau A_0(R)=(R/c-1/2)\Gamma-R\beta .
\]
If the prescribed-host coefficient \(\mathcal D\) were zero,
the order row would first give \(\beta=0\) (since \(Rc\ne0\)),
then \(\Gamma=0\) (since \(c\rho\ne2\)). The identity would
force \(A_0(R)=0\), contradicting the actual nonzero
grade-two host read. Also \(\beta\ne0\) because \(p\ne0\).
Thus on every actual rational chart solution
\[
                       p=\frac{Rc^2\beta}{\mathcal D}.
\]
This eliminates the singular compatible host branch for all
rational \(c\), not just \(c=1/2\). The implication itself is
valid over fields with the paid structural identities and
\(J_1,2\ne0\). The available global \(J_1\) guarantee is
rational. The core Lean proof is over \(\mathbb Q\) and uses
the doubled \(\beta\) to avoid divisions in its premises.

## Two genuinely lower-degree families

At fixed outer clocks, \(E_i,\Gamma,\beta\) are affine
in \(\tau\). After substituting the exact \(p,s\) above,
the generic head product has a quadratic numerator and
denominator. There are two ways a common factor can
cancel, lowering the degree of the head square numerator
and of the residual cofactor condition.

**Vanishing \(E_0\) constant.** If
\(E_{0,0}=I(BXT)=0\), then the second true late moment
\(I(BX(Y-R)T)=0\) also gives \(E_{1,0}=0\).
Both \(\beta,\Gamma\) then have a factor \(\tau\), and
the cleared head numerator and denominator become affine.
This branch is impossible for rational clocks at \(c=1/2\),
even over \(\mathbb Q_5\). Indeed write
\(T=(Y-f)(Y^2-\sigma Y+\pi)\). Solving the two
vanishing moments for \(\sigma,\pi\) gives the late
discriminant
\[
 \sigma^2-4\pi=
 \frac{336f^4-720f^3+507f^2-130f+11}
           {12(9f^2-10f+2)^2}.
\]
The pivot quadratic has discriminant \(28\), a unit
nonsquare modulo 5, and its leading coefficient is a unit;
thus it cannot vanish at any \(\mathbb Q_5\) clock.
A square late discriminant requires three times the
homogeneous numerator to be a square (multiply by a
square denominator). Modulo 5 its numerator is
\((f^2+1)^2\), so a primitive projective \(f\) must
reduce to \(2\) or \(-2\), not infinity.
At these classes the numerator is 20 or 10 modulo 25,
respectively; its derivative is zero modulo 5 there,
so every lift has valuation one. The independent finite
mod-25 calculation checks all projective classes.

**Cancellation at a forbidden \(\tau\) boundary.**
Suppose \(\rho_0 c-2\ne0\), and set
\[
                         \tau_*=\frac{c^2}{2(c\rho_0-2)}.
\]
An actual spectrum cannot have \(\tau=\tau_*\), since
that makes \(c\rho=2\). But its *outer* data may satisfy
\(\beta(\tau_*)=0\). Writing
\(\beta=\beta_1(\tau-\tau_*)\) then cancels the common
factor and yields the off-boundary row
\[
       [(c\rho_0-2)\Gamma+2c\beta_1\tau]\,p
                   =R c^2\beta_1\tau .
\]
The resulting \(p,s\) are fractional linear in \(\tau\).
Their cleared head discriminant is at most quadratic,
and \(\mathcal K_1\), being linear in the resulting
cleared quartic, gives a cofactor equation at most
quadratic in \(\tau\). The inner map
\(\tau=d(c-d)/(1+\omega d)\) now pulls the head square
back to a quartic in \(d\), rather than a generic octic.

This branch gives a rational **host section**. For
\(Q^\circ=Y(Y-c/2)P_\tau\), define
\(G^\circ=K_1(Q^\circ)/Y\), of degree at most two.
One has exactly
\[
 [Y^0]G^\circ=J_1-cJ_0/2,\qquad
                    G^\circ(R)=-v_3 W_f(R)\beta.
\]
The first is a symbolic polynomial moment identity
replayed with \(c,f,\tau\) all symbolic. For the second,
put \(F=(Y-R)T\). The exact head remainder of the
zero-product direction has
\(\nu_F(R)-j_*=R\beta\); this follows by substituting
\(E_2-RE_1=I(YBXF)+\tau D(c)L_1\) and
\(k+c\ell=-D(c)L_1\).
Also \(K_1(Q^\circ)(R)=(\nu_F(R)-j_*)V(R)/\lambda\)
with \(\lambda=-V(R)/(v_3 W_f(R))\). This gives the claim.

At \(\tau=\tau_*\), the constant coefficient of
\(G^\circ\) is zero. The nonzero host root is therefore
rational in \(c,f\) on the regular linear slice.
For example at \(c=1/2\) it is exactly
\[
 R=\frac{756f^4-1782f^3+1125f^2-96f+1}
         {1800f^4-4014f^3+2298f^2-102f-6}.
\]
The formula does not assume a vanishing \(W_f(R)\)
or retain the forbidden \(\tau_*\) as a solution. If the
linear coefficient solve itself degenerates, that is
outside this particular section.

There is a constructive simultaneous rational *inner and
head split* off this boundary: take the quartic in \(d\)
described above, with rational square value at \(d=0\)
because the cleared product is zero there. Match its square
root to second order by a quadratic polynomial at zero.
Their difference has a triple zero and one further
rational root. The fixture at \(c=1/2,f=2/5\) uses that
further root. Its \(R=29941/68790\), both inner clocks
and both head clocks are rational and strictly in step;
the late quadratic also has two real in-step roots.
All indicated known clocks are distinct, and
\(\tau\ne0,\tau_*\). The actual affine cofactor residual
is still nonzero and the two late roots are not rational.
On the entire first osculating section at \(c=1/2\),
the exact cofactor residual numerator has factor degrees
\(2,3,4,77\), so it has no rational \(f\) root at all.
This is not an exclusion of any other chord or of the
full inherited-cancellation chart.

## A different rational outer in-step section by splitting W

The direction \(W_f\) is affine in \(f\).
Imposing an independently rational root \(z\) determines
\(f\) by one linear solve; its other root \(j\) is rational.
The synthetic late quadratic numerators \(F_1(R),F_0(R)\)
are at most degree two in \(R\), with leading coefficients
\(w_1,w_0\) for \(W_f=w_2Y^2+w_1Y+w_0\).
The leading coefficient of the quartic
\(F_1(R)^2-4F_0(R)W_f(R)\) is then
\(w_1^2-4w_0w_2=(2w_2z+w_1)^2\).
Thus the reciprocal-host quartic has two explicit
rational points over \(R=\infty\).
At \(c=1/2\) the parameters are particularly simple:
\[
 f=\frac{12z^2-15z+4}{3(z-1)(2z-1)},\qquad
 j=\frac{4z-3}{2(3z-2)} .
\]
Osculating at the rational point in the reciprocal
coordinate gives a rational \(R\) and both rational
remaining late clocks. The construction can escape
outer collisions and zero late pivots. Full score guards
still require a compatible head and physical tableau.
The first osculating section is not a rational
\(\tau\)-section: at \(z=0\) it gives the paid outer
\(f=4/3,R=3056/7425,g=165/1748,h=1311/1528\).
The exact cubic in \(\tau\) retains degree three and
is projectively rootless modulo 17 there (coefficients
\(13,1,5,4\) ascending). Any function-field
factorization of the monic cubic would specialize
over this local polynomial DVR and retain degrees.
Thus it is irreducible over \(\mathbb Q(z)\) on the
first section, though isolated rational specializations
are not excluded.

One can obtain other paid spectra without a grid of
outer anchors. For \(z=11/34\) the value is
\(f=233/414\), close to the in-step real target, and
\(j=29/35\). The reciprocal quartic maps to a rational
Weierstrass cubic by the explicit construction in the
replay. With \(x=1/R\) and \(y^2\) equal to the
reciprocal quartic, write its expansion at zero as
\(q^2+a_1x+\cdots+a_4x^4\), \(q\ne0\), and set
\(u=(y+q+a_1x/(2q))/x^2\).
The equation then gives a quadratic in \(x\), whose
discriminant is cubic in \(u\); this is the Weierstrass
map used. Seven multiples of the opposite infinity
point give exact rational \(R,g,h\) with
\[
 0.046<R<0.047,\qquad 0.864<g<0.865,\qquad
 0.428<h<0.429 .
\]
Both orders of \(g,h\) pay the actual late pivots
and non-origin guard. The outer tuple is entirely
in step. This chosen fixture itself has no rational
\(\tau\): its primitive cubic is projectively
rootless modulo 13 (coefficients \(12,9,11,10\)).
The construction pays outer split, not a tableau.

## Why uniform fractional-linear transfer cannot handle this center

A possible way to pay the head split would be
\(a=\phi(d), b=\phi(e)\) with a single nonconstant
rational fractional-linear \(\phi\) that works
**identically in \(\tau\)** while \(c,f\) are fixed.
The pole term \(-c/(2\tau)\) in \(\rho\) forces
\(\phi(0)=0\) or \(\phi(c)=0\), as seen from
\(\rho=1/a+1/b-c/(2ab)\) and the limiting
inner clocks \(0,c\). When the denominator is
nonzero at zero, normalize it to \(1+LY\) and
write the numerator as \(KY\) or \(K(Y-c)\).
Matching the pole coefficient imposes respectively
\(cL=K^2+2K-1\) or
\((1+cL)(2K+1)=K^2D(c)\).
In the second, \(2K+1=0\) is impossible at a
regular \(D(c)\ne0\).
The corresponding constant terms of \(c\rho\) are
\[
 \frac{D(c)+5-K^2-D(c)/K^2}{2}
 \quad\hbox{and}\quad
 \frac{3D(c)K^4+4D(c)K^3+D(c)K^2
             +4K^4-12K^3-19K^2-8K-1}
      {2K^2(2K+1)^2}.
\]
The only extra denominator shape is
\(\phi(Y)=K(Y-c)/Y\). It requires \(KD(c)=2c\)
and is covered by the projective infinity limit
of the second constant coefficient.
At \(c=1/2\) the independently computed
\(\rho_0=13/2+5(1-3f)/(8(12f^2-15f+1))\)
turns each comparison into a quadratic in \(f\).
Their discriminants, up to rational squares, are
eight-degree polynomials with no primitive
projective square residue modulo 9.
The exact sources give the arrays and kernel
checks, including \(K\) poles and degree drops.
This only excludes uniform transfers in this
centered chart; it does not restrict a coincidence
at one selected inner clock or imply rational
nonexistence for another \(c\).

## Replay and Lean scope

From this directory, with earlier packets installed:

    S=../erk10-fifteen-split-fixed-q-spectrum
    P=../erk10-fifteen-nonorigin-inverse
    python3 -B moment-structure.py "$S" "$P" | diff -u moment-exact.txt -
    python3 -B cancelled-chord.py "$S" "$P" | diff -u cancelled-exact.txt -
    python3 -B cancelled-chord.py "$S" "$P" --fixture | diff -u cancelled-precursor.json -
    python3 -B split-direction-outer.py "$S" "$P" | diff -u direction-exact.txt -
    python3 -B split-direction-outer.py "$S" "$P" --fixture | diff -u direction-outer.json -

From the repository or overlay root:

    lean --threads=1 ai-generated/lean/RKCert/ReviewedNative/ERK10RationalHostPivotScalars.lean

The native results concern the reduced row, exact host
nonvanishing and factor cancellation over \(\mathbb Q\),
and the literal finite arithmetic. The map from actual
rooted order conditions into this chart, the symbolic
parameterizations and the elliptic construction are
mathematical/exact replay. The module was checked on all
four target versions.
