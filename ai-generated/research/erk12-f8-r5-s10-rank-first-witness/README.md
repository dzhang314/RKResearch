# A true rank-first S10 fixture pays every grade-eleven class except the double unary

This is a new exact real 20-stage **ordinary order-ten** tableau,
not an ordinary order-eleven or twelve result. It satisfies the
[necessary rank-two profile for twelve](../erk12-f8-r5-s10-genuine-rank-drop/README.md)
on its genuine physical reads. It pays every size-eleven source
class except the final double-unary gate, which is separated near
\(2.0555194946954\cdot10^{-6}\). The independent physical
recurrence separates 78 size-eleven shapes, all true double-unary
triples. The first is index 108, normalized defect between
\(-0.000148383\) and \(-0.000148382\):

    [[][][][[[[][[][]]]]]]

Both genuine grade-five square families are exact (with and
without a leaf). The two ordinary size-twelve crossed coefficients
are separately nonzero near \(6.47752011625\cdot10^{-5}\)
and \(6.58601097955\cdot10^{-5}\). This is not the earlier
[ordinary-eleven mesh](../erk12-f8-r5-ten-scalar-eleven/README.md),
which did not satisfy the necessary rank-two condition.
No new ordinary order-twelve upper bound is asserted.

## True first three readers, then a real two-equation shift

Use \(F_8,D_F\), a literal two-cubic-horizon resonant \(R_5\),
\(r=1/3,m=1/2\), and ten scalar sites including endpoints and
the midpoint fold as in the earlier packets. Let
\(B=Y(Y-r)(Y-m),\ F=Y(Y-m)(Y-m/2)\).
Let the first actual nonendpoint readers be \(p,s,t\), all
distinct from the endpoints and midpoint. Use a nondegenerate
real branch of the exact quadratic in \(s/m\) in the rank
theorem; its smaller root is selected here by the displayed
square root, not by trying other chronological sites. On the
seven \(K\)-live sites the prescribed profiles are
\[
 d_B(i),\qquad d_F(i)=\kappa(y_i-m)d_B(i),\qquad
 d_q(i)=0,\quad
 q=\frac{d}{dY}\frac{Y^2(Y-p)(Y-m)^2}{5}.
\]
The first scalar row fixes \(d_B(p)=-I_pB\) and gives
\(\kappa=d_F(p)/((p-m)d_B(p))\). The second row's real tap
is \(I_s q/q(p)\), which also fixes \(d_B(s)\).
The actual third equations on \(B,F,q\) are a three-by-three
linear system in its two taps and \(d_B(t)\); all pivots are
guarded.

The remaining three nonendpoint roots are the roots of a
monic cubic \(Q_3\). Once \(p,s,t,r,m\) are fixed, the two
ordinary quadrature moments are linear in its three
coefficients: the degree-eight nodal
\(M_8=(Y-p)(Y-s)(Y-t)(Y-r)(Y-m)Q_3\) is orthogonal
to \(1,Y\) against \(J=Y(1-Y)\) on \([0,1]\).
There is one more **linear** equation. For a nonendpoint
clock \(u\ne m\) put
\[
 H_u=\int_0^1 J(Y)M_8(Y)/(Y-u)\,dY
             =\lambda_u J(u)M'_8(u).
\]
The quotient is a polynomial since \(u\) is a literal
root. The \(U_8\) barycentric condition makes
\(H_u d_B(u)\) affine on the seven \(K\)-live sites:
\(K=2(Y-m)J\), so the harmless common factor is 2.
Equation
\[
 d_B(t)H_t=\frac{s-t}{s-p}d_B(p)H_p+
                \frac{t-p}{s-p}d_B(s)H_s
\]
is thus the third required row for \(Q_3\). The construction
solves it together with the two degree-eleven quadrature
rows. It uses true second and third reads, not merely a
polynomial evaluation at a nonphysical site.

On the six points after the first in this profile, use
the ordinary affine barycentric numerator determined at
\(p,s\). In particular it agrees with the solved actual
\(d_B(t)\). Each later reader can match its prescribed
\(B,F,q\) values on the first three columns, whose
evaluation matrix is invertible: they are a
\(Y(Y-m)\mathcal P_2\) basis and the three clocks are
distinct, nonorigin and nonmidpoint. The six later strict
taps left free can therefore vary while preserving all
three exact defect vectors. The lower \(U_8,U_7\) reads
hold by barycentric orthogonality, since the numerator
degrees of \(d_B,d_F\) are at most one and two, and
\(d_q=0\). In the actual chronology after \(p,s,t\) use
the second ascending \(Q_3\) root, \(r\), the largest
root, and the smallest root, with \(m,0,1\) silent after.

The remaining six affine equations preserve the four
extra lower clock moments (three \(Y^2B\), one \(Y^3B\)),
the true \(h\)-unary read and its true sibling-leaf read
\(C_h(Y-m)d_B\). The four \(h\) rows depend on only
three weighted late donor coefficients, so the rank is
at most five. The selected five-by-five minor is nonzero.
The one omitted actual residual is one of the real root
equations. The one remaining tap then solves an actual
prime-six unary read; the other has its own exact root
equation. These two compatibility equations, together
with the three cubic root evaluations, define the
five-dimensional exact real root. No interval
membership is used to infer that an omitted equation is zero.

The rational preconditioner proves a Banach contraction
on a \(10^{-56}\) closed box with scaled displacement
\(<10^{-80}\) and derivative defect \(<10^{-24}\).
The proof certifies all scalar masses \(>.018\), sorted
clock separation \(>.04\), and all active strict scalar
taps \(<3\) in absolute value. In particular
\((p,s,t)\simeq(.166338535,.286202978,.626087875)\).
The two square conditions fix the nonzero inverse old
horizon masses at \(0,m\); the one at \(r\) is set to
1. The five pair folds and three literal forward
endpoint/midpoint folds are checked, from 28 strict
raw rows to 20 distinct strict physical rows.

## Exact scope of the last residual

Since \(D_1\) belongs to the span of \(B,F,q\),
its \(U_7\) moment is already paid, and all
\(A_1^g=E_g(D_1)\) on prime-six sources are zero.
The exact root pays both independent prime-six
unary reads beyond the size-five source \(h\).
The \(h\) adjoint vanishes on each of \(B,F,q\):
on \(B\) it is the selected ordinary-ten gate;
on \(F\) use \(I_mF=0\), its actual \((Y-m)d_B\)
profile, and the paid sibling-leaf read; on \(q\)
the entire defect and \(I_mq\) vanish. Hence the
actual \(YB,D_1\) adjoints are also paid.

The complete [ordinary-eleven pathway proof](../erk12-f8-r5-ten-scalar-eleven/README.md)
applies algebraically to every class except the
last final scalar
\[
 I_mB\,{\cal L}_h(D_2)+C_h\Gamma d_B ,
\]
which is strictly between \(2.055\cdot10^{-6}\)
and \(2.056\cdot10^{-6}\). Thus all through-ten
conditions, and all size-eleven non-double-unary
classes, are proved by exact construction, not by
ball containment. The separate literal recurrence
evaluates all 7,813 original trees; its 78
separated size-eleven shapes have literal
double-unary ancestry and its size-twelve
failure is also independently checked.

Run ./replay.sh with Python 3, python-flint, SymPy,
and the published rational F8 helper. No Lean
theorem is claimed and there is no inference to
other real fibres or to a general 20-stage bound.
