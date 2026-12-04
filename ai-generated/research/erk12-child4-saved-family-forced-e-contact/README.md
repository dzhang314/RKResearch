# A low continuation gate forces contact with the old raw clock

This is a necessary condition for the saved-row fourth-child
architecture with five true initial nonunit abscissae,
four distinct late nonunit abscissae, and an old
unit mass cleared in the beta-3 row through order nine.
The normalized size-four primitive deviation on the early
true support is a nonzero multiple \(d\) of
\[
d_0(X)=X^4-\frac{12}{11}X^3+\frac{18}{55}X^2-\frac4{165}X .
\]
The original raw clock \(e\) is a nonzero root of \(d_0\).
The five early true nonunit labels are distinct and include
zero; let \(R_5\) be their monic nodal polynomial. Their
early two quadratures require
\(\ell_4(R_5)=\ell_5(R_5)=0\).
This statement does not cover other earlier supports or
late transfers with different defect or contact geometry.

## An exact relation at the late nonunit clocks

Let \(N\) be the monic polynomial with roots the four
distinct late nonunit clocks. The clearing identity is
\(N(1)=\kappa=7/99\).
Write \(D\) for the actual size-four defect on the
eligible support, and set
\[
 \delta=D-d(C),\qquad
 L=\ell_3(d),\quad R=\ell_3(R_5),\quad S=120\ell_6(R_5).
\]
For \(j\le3\), the weighted \(C^jD\) moments vanish
by the root with a size-four child and \(j\) leaves.
Also \(\ell_3(X^jd)=L\), since
\(\ell_4(d)=\ell_5(d)=\ell_6(d)=0\).
As \(\delta\) is zero at the five early nonunit
clocks and the beta-3 weights are zero at all unit
stages, the four products \(q_{3,i}\delta_i\) at
the late nonunits are exactly the cardinal weights
of \(-L\operatorname{ev}_1\) for cubics.

Likewise the products \(q_{3,i}R_5(c_i)\) are the
cardinal weights for the functional
\(f\mapsto \ell_3(R_5f)\) on cubics. The two
zero moments of \(R_5\) make this functional
\[
f\longmapsto R f(1)-S[X^3]f .
\]
If \(P_i\) is the cardinal cubic of the \(i\)-th late
clock \(c_i\), then \([X^3]P_i=1/N'(c_i)\) and
\(P_i(1)=\kappa/((1-c_i)N'(c_i))\).
Combining the two cardinal formulas gives the following
relation at every late nonunit, and it holds at each
early genuine nonunit because there \(\delta=R_5(C)=0\):
\[
  \bigl(R\kappa-S(1-C)\bigr)\bigl(D-d(C)\bigr)
                       +L\kappa R_5(C)=0.
\]

## The two precise output scopes

If a beta-2 row through order six is supported on just
the eligible nonunit coordinates, it annihilates \(D\)
and \(CD\), and it measures scalar powers through
degree five. Pairing the displayed relation gives
\[
  32\ell_3(R_5)-\ell_2(R_5)
                    -\frac{360}{\kappa}\ell_6(R_5)=0,
\]
where \(\ell_2(d)=32L\) and
\(\ell_2((1-X)d)=3L\).
This implication at order six requires the stated
eligible-support hypothesis.

For an arbitrary **unit-free** beta-2 row through order
seven on this saved family, the support hypothesis is
a consequence of the original order conditions.
The size-two primitive defect is nonzero solely at
old physical stage 2, so its coefficient is zero.
For the chain of size three, the defect at old
stages 3, 4, 5 is respectively
\(-h^3,4h^3,-8h^3\) at clocks \(h,2h,2h\),
and it is zero at all newer eligible stages.
The zero moment of this defect and of its first
clock multiple (orders four and five) remove the
old stage-3 coefficient and leave the ratio
\(q_4=2q_5\) for the two rough physical coefficients
at the common clock, here indexed by stage rather
than beta level.
The original order-seven tree with two size-three
chains then gives the zero square-defect moment:
the scalar term has its required moment and the
linear defect terms at the common clock cancel.
Consequently \(16h^6q_4+64h^6q_5=0\);
both remaining raw weights are zero over the reals.
No arbitrary-support statement is being made at
order six. In particular an arbitrary beta-1
row through order eight would give a unit-free
beta-2 through seven by multiplying by \(1-C\)
and dividing by two, so it meets this necessary gate.

## Divisibility and the early collision

For polynomials of degree at most five, the functional
in the gate is exactly
\[
 \frac{13}{1470}\operatorname{ev}_0
 -\frac{[X^5]}{97020}
 +\frac{[X]}{2352}
 +\frac{2484}{7}\ell_4-\frac{14760}{7}\ell_5
 +\frac{20}{7}\ell_3 .
\]
Thus on the given monic \(R_5\) it is
\(R'_5(0)/2352+(20/7)\ell_3(R_5)-1/97020\).
Together with evaluation at zero, \(\ell_4\), and
\(\ell_5\), it is a set of four independent linear
conditions on the six coefficients. Both \(d_0\)
and \(Xd_0\) satisfy all four homogeneous
conditions. Hence the exact kernel is their span
and a monic \(R_5\) satisfying the gate must be
\[
  R_5=(X-u)d_0.
\]
In particular \(R_5(e)=0\). This is incompatible
with the distinct-raw-clock hypothesis \(R_5(e)\ne0\)
of the saved early construction, regardless of
its other eligible free clocks. The collision itself
is only a necessary new chart, not a construction
or a general impossibility theorem.

Replay with `python -B verify.py | cmp - replay.txt` with python-flint available.
