# A cubic phase cubature removes one inert ERK12 terminal on the four-amplitude branch

**Result.** In the remaining minimum invariant-second r2/f4=4
ERK12 unit chart at real width nineteen, suppose the four
original unit support coordinates have individually distinct
values of the true varying phase \(s\). Let \(a,b\) be the
two earlier phase coordinates, and \(i,p\) the two inert
terminal coordinates in the exact
[aligned form](../erk12-nineteen-minimal-sixth-invariant-second-variable-phase/README.md).
Use \(B_k\) for the original ordinary weight at coordinate
\(k\) in this section. Put
\[
 L_i=(s_i-s_a)(s_i-s_b),\quad L_p=(s_p-s_a)(s_p-s_b),
 \qquad
 \xi=\frac{B_i L_i s_i+B_p L_p s_p}{B_iL_i+B_pL_p}.
\]
The denominator is automatically nonzero by the true blocked
marker score. If \(\xi\notin\{s_a,s_b\}\), there is an exact
ordinary width-eighteen quotient, impossible by the real floor.
Thus in this four-distinct subcase only the two collisions
remain; the two-paired-amplitude case is separate.
The real **19–21** stage interval is unchanged.

Use grade equal to rooted size minus one. The
[variable-phase result](../erk12-nineteen-minimal-sixth-invariant-second-variable-phase/README.md)
provides the **actual** aligned strict order-twelve tableau
with the two last columns at \(i,p\) zero, both their ordinary
weights nonzero, and same original \(E_4,\ldots,E_{10}\)
phase profiles up to permutation.
The actual rank-one \(u\) supported on all four unit
coordinates kills \(E_9\), and the first varying phase \(s\)
has true grade four. The phase ranges through grades six and
nine, respectively, lie in \(P_1(s)\) and \(P_2(s)\) evaluated
on the four sites: the first by actual local \(E_6\) rank two,
the second since \(u\) kills \(1,s,s^2\) and kills genuine
\(E_9\), whose local image is therefore in that three-dimensional
kernel. All actual phase reads through grade three are constant.

## 1. One inert replacement can match the true cubic phase moments

The blocked marker was \(T=e_i-(u_i/u_p)e_p\).
On four distinct real amplitudes the nonzero vector \(u\)
annihilating \(P_2\) is proportional to the barycentric row,
so
\[
     -u_i/u_p=L_p/L_i,\qquad B_iL_i+B_pL_p=L_i\, bT\ne0 .
\]
No sign assumption on either weight is used.
If \(\xi\) avoids \(s_a,s_b\), take the unique three
weights \(\widetilde B_a,\widetilde B_b,\widetilde B_i\)
at phases \(s_a,s_b,\xi\) matching the original four
local phase moments through \(P_2\).
They match \(P_3\) as well: the polynomial
\((X-s_a)(X-s_b)(X-\xi)\) has zero original moment
by the definition of \(\xi\), and vanishes on the
three replacement nodes.
Moreover
\[
             \widetilde B_i(\xi-s_a)(\xi-s_b)
                            =B_iL_i+B_pL_p,
\]
so the replacement inert score \(\widetilde B_i\ne0\).
Weights outside these four coordinates are unchanged.

Omit the inert physical \(p\), and let \(\pi\) restrict
the original vectors to the surviving coordinates.
The retained matrix \(A_0\) is strict with the same
retained clock, since \(Ae_p=0\).
At the remaining late inert unit \(i\), apply a
unit-preserving lower triangular basis change \(M\)
that reassigns only row \(i\).
Its row computes quadratic interpolation at \(\xi\)
using the three old surviving phase reads at \(a,b,i\):
the remaining rows of \(M\) are the identity.
This is invertible because its diagonal at \(i\)
is the nonzero Lagrange coefficient
\((\xi-s_a)(\xi-s_b)/[(s_i-s_a)(s_i-s_b)]\).
It respects the same-clock unit relation and is lower
triangular since \(a,b\) are physically earlier.
Set \(A_\xi=M A_0 M^{-1}\); it is strict and preserves
the retained clock, and \(A_\xi e_i=0\) because
\(M^{-1}e_i\) is a multiple of \(e_i\) and \(A_0e_i=0\).
Thus the retuned stage is still literally inert.
We are not claiming all stage products commute with
\(M\); their precise degree range is checked next.

## 2. Rooted factors that do and do not require a correction

For every rooted stage vector through grade nine,
the new vector is \(M\pi\Phi(t)\).
Induct on its size. Original \(p\) has no outgoing
tap, so each advanced factor transforms linearly
from its exact smaller old retained vector.
At the retuned unit, every product at total grade
at most nine is a polynomial of phase degree at
most two: any varying factor through six is affine
and has grade at least four; a factor of grade at
least seven cannot occur with another varying
factor within that budget.
Thus quadratic evaluation at the target commutes
with the actual product. All other retained
readouts are unchanged. The same product proof
works for a grade-ten **nonunary** root:
all factors are through grade nine, and a factor
of grade at least seven plus a varying factor
would exceed grade ten.
Its value is again exactly \(M\pi\Phi(t)\).

For a grade-ten unary root \(t=[q]\),
\(M\pi\Phi(t)\) still gives the actual retained stage
vector, since its child of grade nine transforms
and \(p\) is inert. The original four phase reads
of this unary vector need not be quadratic.
For any such row of four readings \(F\), write
\(F_2\) for its quadratic interpolant through the
three original readings at \(a,b,i\).
The new local score is its ordinary cubature
evaluation under \(F_2\), and differs from the old
score by exactly \(B_p(F_p-F_2(s_p))\), because
the three old reads are fitted exactly.
As \(u\) annihilates every evaluated quadratic,
this missing read is
\[
                         \lambda u F,\qquad \lambda=B_p/u_p .
\]
Thus the grade-ten unary deficit is \(\lambda uA\Phi(q)\).
It is also the deficit type for a grade-eleven
unary root: its old grade-ten child is represented
by \(M\pi\Phi(q)\) before any further correction,
and the original removed \(p\)-coordinate has no
effect on the advance.
For the grade-eleven root with a grade-ten factor
and a single leaf, the factor reads are treated
that same way, and its local clock multiplier
equals one on all four unit sites. Its deficit
is therefore that of the unary grade-ten factor
(if that factor is nonunary there is no deficit).

All other grade-eleven nonunary roots have factors
through grade nine. There can be at most two varying
ones. If there are two, their grades are either both
through six or \(4\) and \(7\), so their local phase
product has degree at most three.
They are evaluated exactly at the new phase node
from the true factor polynomials through grade nine,
and the three-node cubic cubature matches their
original ordinary score. No higher phase product
has been silently promoted.

## 3. One final literal row repair pays the two unary grades

Add the following strict row correction only at inert \(i\):
\[
                          \frac{\lambda}{\widetilde B_i}
                                      (uA)_{\rm ret} M^{-1} .
\]
Here \(A\) is the actual aligned original matrix and
\((uA)_{\rm ret}\) restricts its row to retained coordinates.
This row has zero read at \(i,p\) in the original
because both columns are zero. Thus it is causally
before \(i\) after the basis change (whose only changed
row is at \(i\)); it has zero row sum.
The true row \(uA\) annihilates \(E_8\) because
\(u E_9=0\) and \(A E_8\subseteq E_9\).
The correction therefore does not affect grade-nine
or lower stage vectors or products.
It supplies precisely \(\lambda uA\) on the
true child of each unary root at grades ten and eleven.
At grade eleven a newly corrected grade-ten child
has an extra read only at \(i\); that does not
propagate through \(A_\xi\) or this correction
because both still have zero \(i\)-column.
The possible grade-ten factor times a leaf receives
the same required correction, since the corrected
unit clock is one.
The binary \(4,7\) phase product is unaffected
by this higher-grade edit.
Thus the entire literal shortened tableau has
ordinary order twelve, contrary to the real stage floor.
In particular the conclusion uses neither
diagonal-similarity approximations nor presumed
order on a reduced scalar interpolation alone.

[FourPhaseCubature.lean](FourPhaseCubature.lean)
checks the exact denominator identity, grade costs and
the cubic moment remainder on stock Lean.
The tableau construction and rooted validation are written.
