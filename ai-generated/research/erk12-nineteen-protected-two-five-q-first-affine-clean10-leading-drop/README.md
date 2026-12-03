# The regular q-first clean-ten quadratic cannot lose its leader

**Result.** Retain the original real strict nineteen-stage ordinary
rooted ERK12 protected flags
\[
 bA=bY,\qquad (bA)_{18}\ne0,\qquad(f_5,f_6)=(5,7),\qquad
 F_6=F_5+CF_5,\qquad(\dim L_4,\dim L_5;r,q)=(4,5;2,5).
\]
Use the two-layer q-first singleton bank with a nonzero affine marker
\(Q\), no shared \(F=XD_5\)-root and no occupied active nonfixed pole.
Retain the earned guards \(D(r)D(x)\ne0,\ x\ne1,\ \Delta\ne0,\
G_2\ne0\). Then the coefficient of \(X^2\) in the actual
clean-ten quadratic \(A_2(z,r,X)\) is nonzero. This closes the
degree-drop branch only. It does not exclude the leading-regular
case or width nineteen in general.

Use normalized clean clocks \(2,z,r,x,y\) at the original physical
\(5,7,9,10,11\), and \(t=c_3\ne0\).
Use the exact \(D,P,K,E_r,E,B_r,B_*,\mathcal Q,M_r,C_*,V,\tau\)
of the [true rank-collapse proof](../erk12-nineteen-protected-two-five-q-first-affine-rank-collapse/README.md)
and \(G_2,f_r,Z_q\) as in the
[formal-root exclusion](../erk12-nineteen-protected-two-five-q-first-affine-formal-D-root/README.md).
Here the five scalar anchors \(0,2,z,r,x\) are distinct, and
the \(1\) of original dirty3 is also distinct from those four
nonzero clean clocks. All row tests refer to the original strict
tableau, with the real dirty2 contribution separately absent.

## 1. The specialized linear coefficient cannot vanish too

Write \(A_2(z,r,X)=a_2X^2+a_1X+a_0\) using the primitive
integer normalization of the clean-ten formula. If \(a_2=0\)
at actual data and \(a_1=0\), the original \(A_2(z,r,x)=0\)
also gives \(a_0=0\). Multiplying the exact quadratic formula
by \(X-r\) then gives the full identity
\[
   [C_*-(X-r)\tau]\mathcal Q(X)
                        =-6P D(X)(X-2)(X-z).
\]
But \(\mathcal Q(2)=-4(z-2)\) and
\(\mathcal Q(z)=z(z-2)P\) are both nonzero.
Evaluation at the two **distinct** points \(2,z\)
would give \(C_*=(2-r)\tau=(z-r)\tau\), hence \(\tau=0\).
This contradicts the literal \(V=v_8/v_3\ne0\) and
\(\tau=V(r-2)(r-z)/M_r\).
Thus the only possible degree drop is to a nonzero linear
polynomial with \(x=-a_0/a_1\).

## 2. All surviving projected scale fields are covered

The actual early marker gives \(f_r(z,r,t)=0\) and
\(Z_q(z,r,t,x)=0\) as in the prior proofs.
The [exact early scale projection](../erk12-nineteen-protected-two-five-q-first-affine-zero-early-determinant/README.md)
using these same two probes and \(A_2=0\) gives
\(z^{25}(z-2)^{10}r^5G_2^5M_{135}=0\).
This particular projection precedes any assumption
\(\Delta=0\); only its independent first-two-scale
equations are used here. The guarded \(G_2\ne0\) makes
\(M_{135}(z,r)=0\).

The padded resultant \(\operatorname{Res}_r(a_2,M_{135})\)
has degree 1120 in \(z\), and is proportional to
\[
 z^{160}(z-2)^{126} (z-3)^{70}
 (3z-5)^{40} P^{40}(9z^2-46z+60)^{70}
 (9z^3-39z^2+50z-12)^{15} H_{170} H_{289}.
\]
It necessarily vanishes even if a projected leader
drops. The factors \(z,z-2\) violate actual distinct
nonzero clocks and the two indicated positive quadratics
have no real roots. In the remaining three low-degree
fields the exact \(r\)-gcd has one linear factor, with
multiplicity two only at \(z=3\). At \(z=5/3\) it gives
\(r=0\), at \(z=3\) it gives \(D(r)=0\), and the cubic
gives one of \(r\in\{1,2,z\}\) (also \(\mathcal Q(r)=0\)).
The guards exclude all three. The arithmetic replay
uses exact number-field gcds for this finite list.

In the degree-170 field, the good characteristic is 23.
The leader of \(H_{170}\) survives and the residue
factor degrees are \(4,49,117\), all simple.
At every factor \(a_2(z,r)\) retains its degree-four
leader in \(r\); its gcd with \(M_{135}\) is linear.
The resulting \(a_1\)-value is a unit, so the literal
\(x=-a_0/a_1\) stays integral.
The original \(f_r\) retains its degree-five leader
in \(t\), giving integral \(t\). Its gcd with the
original \(Z_q\) specialized at this \(x\) is 1, in
all three fields. No assumption on the full degree
of \(M_{135}\) or \(Z_q\) is needed for this argument.

## 3. The degree-289 field genuinely has a quadratic clean-eleven test

Use the exact grade-seven cleared numerator
\(\mathcal N_{YH}/H\) of the rank-collapse proof, with
\(H=Y(Y-2)(Y-z)(Y-r)(Y-x)\).
This quotient has degree at most three before
specialization; it evaluates to zero at the literal
\(y\) by the true strict advance of a grade-six
scalar combination whose numerical lift was cleared
on the actual five raw axes. Let \(N_3(z,r,x)\) be
the coefficient of \(Y^3\) in its cleared numerator.
The separate exact replay computes \(N_3\) and
pseudo-reduces it by \(a_1 x+a_0\), multiplying by
powers of \(a_1\) and removing only common factors
of \(a_1\). These operations are safe since
\(a_1\ne0\) in this physical chart.
The resulting polynomial independent of \(x\)
is **exactly divisible by \(a_2(z,r)\)** in
characteristic zero. Therefore the actual scale-free
quotient has degree at most two in the degree-drop
chart. A reduced cubic dropping a term would not
by itself establish this.

The good characteristic is 13 for \(H_{289}\).
Its leader survives; the four simple factor degrees
are \(2,5,113,169\). At each factor the same genuine
degree-four \(r\)-leader and degree-five \(t\)-leader
survive, and both intermediate gcds are linear.
The actual \(a_1,D(r),D(x),M_r,E(x)\) and all original
denominator differences are units at the recovered
fields; the four-read determinant is nonzero there.
Thus the original coefficients of the quadratic
scale-free quotient are integral. Its degree-two
leader is a unit by the replay, so the actual \(y\)
is also integral in every extension of these places.
The true homogeneous clean-eleven affine-marker
quotient from the formal-root proof has reduction of
degree two as well; the two reduced quadratics have
gcd 1 in all four places. This finishes the degree-289
field without dividing by \(\Psi(y)\), specializing a
potentially nonintegral later parameter, or assuming
that a finite-field point count proves nonexistence
in the reals.

Run `python -B degree_drop.py` and then `python -B replay.py`
with SymPy/python-flint. They check the exact leading drop
and all small/large scale fields independently of
any multivariate generic-chart elimination. The argument
is written with exact arithmetic, not native Lean.
