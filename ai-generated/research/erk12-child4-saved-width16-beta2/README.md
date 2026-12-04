# Real beta-2 through tree order ten on 16 physical stages

This is a one-row saving over the earlier 17-stage
construction of the same weighted order. The rational
sign bracket below, the analytic reduction of the original
tree equations, and a replay of both rooted recursions are
separate parts of the certificate. It asserts no ordinary
19-stage order-12 method.

Begin with the verified real width-eleven beta-3 inlet.
Its eligible positions are \(1,6,7,8,9,10,11\).
Use the original beta-5, beta-4 and beta-3 references
through orders six, seven and eight and solve beta-6
and beta-7 through order five on the width-eleven
support. Those exact solves give zero beta-6 mass at
the old unit and beta-7 unit mass \(-1/11880\) times
the old beta-3 unit mass.

## Four nonunit stages and the remaining real condition

Use the following exact one-stage transfer on the old
coordinates when appending a nonunit clock \(x\):
\[
 (c_i-x)q_i=(1-x)r_{m,i}-(m+1)s_{m+1,i}.
\]
Set the new mass by the zeroth moment and solve the new
row from the adjoint equality \(qA=s_{m+1}\).
The leaf multiplication formula and
\(\ell_m((1-X)f)=(m+1)\ell_{m+1}(f)\)
give scalar and marked moments; the adjoint pays the
unaries. The rows' true child values through size three,
and the uniformity of the size-four defect \(D\), follow
by subtracting the earlier contributions in the adjoint.
Through order eight there is at most one child of size at
least four in a nonunary root, so ordering and adjoining
leaves account for every remaining condition. At order
nine the only additional shape has two size-four
children, and its new term is \(D^2\).

At physical clocks \(x=21/50\), \(y=-7/100\), \(z\), \(w\),
choose
\[
w=1-\frac{7}{99(1-x)(1-y)(1-z)}.
\]
The product \(7/99\) cancels the old unit mass in the
eventual beta-3 row: the beta-7 mass stated above is
transferred by the four successive factors
\((-7),(-6),(-5),(-4)\), divided by the four gaps.
The sole remaining order-nine gate is \(q_3D^2=0\).
The script proves opposite signs throughout the fixed
earlier algebraic specialization at the two rational
endpoints
\[
  -65019083/500000000,\quad -32509541/250000000.
\]
Their enclosures have centers respectively
\(7.6047185\cdot10^{-18}\) and \(-2.1550791\cdot10^{-17}\);
neither contains zero. The signs are then refined.
The verified interval arithmetic excludes every transfer
denominator from zero on the final closed bracket.
This gives a real solution by continuity; it is not
just a numerical least-squares root.

## The sixteenth row at unit clock

For the beta-2 row, set the nonunit coefficients to
\(3q_{3,i}/(1-c_i)\). The total \(M\) for the two unit
masses is determined by the zeroth moment. Put \(t\)
at the old unit and \(M-t\) at the new unit, and solve
the actual new row from \(q_2A=q_3\).
This ensures \((1-C)q_2=3q_3\).

Let \(D_*\) be the old unit defect, \(E\) the sum
of the weighted squares at the nonunit stages, and
\(S\) the negative of the weighted sum of their defects.
The new defect is \((S-tD_*)/(M-t)\).
The linear equation
\[
  EM+S^2+t(MD_*^2-E-2SD_*)=0
\]
therefore pays \(q_2D^2=0\). Its denominator is verified
nonzero. The old and new unit masses are about
\(-0.000177731633\) and \(0.0000850340136\), both
certified nonzero on the final interval.

The rank-two defect check establishes that all nine
size-five defects are linear combinations of \(D,CD\).
This relation is preserved on each appended stage:
the deviation vectors each have zero weighted value
from the order-six unary and marked evaluations, and
the new nonzero mass then forces the same relation
there. Hence all products of \(D\) with a size-five
defect reduce to \(D^2,CD^2\). Both vanish in the beta-2
pairing, the latter by
\(q_2CD^2=q_2D^2-3q_3D^2=0\).
These cover exactly the two new order-ten patterns,
with child sizes \((1,4,4)\) and \((4,5)\).

The verifier independently replays both original and
normalized recursions for 37, 85, 200, 486, and 1,205
profiles on widths 12–16. It also selects the two
mixed order-ten classes and checks all ten and all
36 members, respectively. Their maximum residual
enclosure bounds are below \(2.27\cdot 10^{-37}\) and
\(3.79\cdot 10^{-38}\). Exactness comes from the
analytic identities above and the certified real zero,
not from enclosure containment by itself.
