# The surviving cubic size-five mode

The honest-contact geometry has four early true nonunit
labels \(0,e,f,g\), the roots of \(d_0\), and the early
unit. All eligible primitives through child size four
are true. From the actual size-five deviations one can
form a nonzero combination \(K\) which is constant on
both repeated nonunit fibres \(f,g\) but is nonzero on
the early eligible support. This follows from the exact
rank tradeoff: before the \(e\)-null perturbation the
full deviation rank and jump rank are \(2,1\);
afterwards they are \(3,2\), respectively. The exact
verifier forms the combination with \(K(e)=1\) for
the rank-three case.

On the four early nonunit labels, interpolate \(K\) by
a cubic \(p\) with \(p(0)=0\). The early beta-3 row
through eight annihilates \(K,CK,C^2K\), and has a
nonzero unit mass. The difference between \(K\) and
\(p(C)\) on its support is confined to that unit,
so \(\ell_3(X^j p)\) is the same for \(j=0,1,2\).
This gives \(\ell_4(p)=\ell_5(p)=0\).
Moreover \(p\ne0\), as otherwise the zero-moment
condition would give \(K=0\) even at the unit.
Consequently \(p\) is a nonzero multiple of
\[
 p_0(X)=X^3-\frac23 X^2+\frac1{12}X.
\]

## Not removable by late retuning

Suppose the next four true nonunit clocks are distinct
and clear the unit in beta-3 through nine with
\(\prod_i(1-c_i)=\kappa=7/99\), as in these transfers.
Set \(R=\ell_3(d_0)\), \(L=\ell_3(p)\),
\(S=120\ell_6(p)\).
The cardinal cubic formulas for the four new nonunits
give \(q_{3,i}d_0(c_i)\) as the masses of
\(R\operatorname{ev}_1\).
They give \(q_{3,i}(K_i-p(c_i))\) as the masses of
\(-L\operatorname{ev}_1+S[X^3]\).
This uses precisely the original size-five child
evaluations up to three clock multiples, allowed by
order nine. Dividing the two cardinal expressions
gives a polynomial representation on every eligible
nonunit stage:
\[
 K=p(C)+d_0(C)
       \left(-\frac L R+\frac{S}{R\kappa}(1-C)\right).
\]
Its degree is at most five. A beta-2 row through order
six supported on these nonunits would pair it to its
beta-2 polynomial moment. But it must annihilate
\(K\) by the original unary order-six conditions.
Its moment is
\[
 \ell_2(p)-32\ell_3(p)+\frac{360}{\kappa}\ell_6(p),
\]
equal to \(-11/84672\) times the nonzero coefficient
of \(p_0\). The verifier checks the polynomial
representation and this nonzero discrepancy on the
actual width-sixteen continuation.

At order seven an arbitrary *unit-free* beta-2 row
cannot use the four old rough positions: the size-two
defect, the size-three chain defect and its first clock
multiple, and the size-seven square of that defect
force all four coefficients to vanish. The retained
stage-6 carrier is then the only remaining stage
with a fourth-child defect and its coefficient is
zero by the order-five unary defect moment. Hence the
eligible-support conclusion applies to arbitrary unit-free
beta-2 through seven on this chart. No such
arbitrary-support claim is made at order six.

These statements assume the stated early labels,
defect rank gap, clearing and four distinct late clocks.
They are not general lower bounds and do not cover
a modified early support with no cubic mode.

Replay with `python -B verify.py | cmp - replay.txt`.
