# An unequal repeated quadratic defect cannot open the full eight-row dense-five frame

Let a real strict eight-row tableau admit a genuine
dense-five linear decoder on its full true size-five
stage frame, as in the
[defect-label theorem](../erk-dense-five-defect-label-pruning/README.md).
Assume its actual quadratic defect is supported at
one clock label, with at least two **distinct nonzero**
defect values there. This entire alternative is
impossible. No fixed forward bank, ordinary output,
clock positivity, or later scalar splice is assumed.
The proof tests the actual first five chronological
rows, not a numerical recurrence or stage aliases
in nominal clock powers.

Put \(c=L\mathbf1,\ C=\operatorname{diag}c\),
\(d=Lc-c^2/2,\ e=Lc^2-c^3/3,\ f=Ld\), and
\(G=Lc^3-c^4/4\).
The full true kernel \(K\) has dimension three
and is not \(C\)-invariant, by that theorem.
The genuine rooted \(d^2\) lies in \(K\):
subtract \(c^4/4+C^2d\) from the actual product
\((Lc)^2\) on the tree with two two-vertex children.
The stated unequal nonzero defects make
\(K_0=\langle d,d^2\rangle\) a two-dimensional
clock-invariant space localized at the sole dirty
label. If \(e\) or \(f\) were outside \(K_0\),
its true clock prefix \(Ce\) or \(Cf\) in \(K\)
would force \(C K\subseteq K\). Therefore
\(e,f\in K_0\). In particular every \(d=0\) row
is truthful on these real size-four conditions.

## The only first four actual rows

Normalize the first nonzero abscissa to one.
The second raw row has clock one and
\[
          D_0=-1/2,\qquad e=-1/3,\qquad f=0 .
\]
Let \(j\) be the third row's actual tap from the
second. A clean nonzero third row would require
\(f=-j/2=0\), hence \(Lc=0\) and no nonzero
quadratic truth. A clean zero would duplicate
the origin. Thus the third row also has clock
one and its actual values are
\[
          D=j-1/2,\qquad e=j-1/3,\qquad f=-j/2 .
\]
Here \(j\ne0\), since otherwise it duplicates
the second row, and \(D\ne0\), since \(j=1/2\)
is incompatible with \(f=0\) on a clean row.
Thus \(D_0,D\) are distinct nonzero without
any division by a merely numerical test.

Write \(e=E_1d+E_2d^2\).
On another rough row at clock one with only the
origin and clock-one predecessors,
\(Lc^2=Lc\), so \(e=d+1/6\).
The equation \(E_1d+E_2d^2=d+1/6\) is a
genuine quadratic with exactly the two roots
\(D_0,D\): it passes both actual old rows and
has constant term \(-1/6\), hence \(E_2\ne0\).
Thus a rough raw fourth row would have one
of the two old defect values. Its \(Lc\) fixes
the total tap on the two clock-one predecessors;
its actual \(Ld=f\) fixes the split because the
two predecessor defects differ. Its row sum
fixes the origin entry. The solution is
the matching earlier literal row, a duplicate.
The same solve makes a clean zero row duplicate
the origin.

Hence the fourth row must be clean at a nonzero
clock \(r\). Its exact \(Lc=r^2/2\), \(Lc^2=r^3/3\)
and \(Lc=Lc^2\) force \(r=3/2\). The actual row is
\[
       (3/8,\ 9/8-9/(16j),\ 9/(16j)),
\]
from \(Ld=0\) and the row sum. The real vector
\(g=L(d^2)\) belongs to \(K\), even though its
formal expression by itself is of higher size:
the **actual** size-five \(Le=E_1 f+E_2g\)
gives this membership since \(E_2\ne0\).
At the true clean row \(r\), its value is
\(g_r=9D/16\ne0\), while \(G_r=-9/64\).
Thus
\[
 K=\langle d,d^2,g\rangle,\qquad
 G=\gamma g+H_1d+H_2d^2,\qquad \gamma=-1/(4D).
\]
The two remaining coefficients \(H_1,H_2\)
are uniquely determined by the original two
dirty rows.

## No fifth raw row survives

The candidate fifth row has actual predecessors
at \(0,1,1,r\).
Let \(A\) be the total tap on clock one and
\(B\) the tap at \(r\). The \(Lc,Lc^2\) equations
uniquely determine \(A,B\), and \(Ld=f\)
uniquely determines the split of \(A\) between
the two physical clock-one rows. The origin
tap is then fixed. In particular none of the
following branch solves contains a free tap
capable of avoiding a duplicate.

At a proposed clean clock \(y\), set its true
\(d=e=f=0\). The earlier actual \(d\)'s satisfy
\(d^2=(D_0+D)d-D_0D\) on the clock-one pair
and vanish at the origin and \(r\).
Consequently the genuine fifth target
\(L(c^3-\gamma d^2)=y^4/4\) has residual
\[
       (9/8)A+r^3 B-y^4/4=-y^2(2y-3)^2/16 .
\]
Thus \(y=0,r\) are the only possible clean clocks.
The unique taps give the earlier literal row in
both cases.

At a proposed dirty fifth row its clock is one.
Write \(z\ne0\) for its actual proposed defect,
and let \(E(z),F(z),H(z)\) be the quadratic-in-\(z\)
responses supplied by \(e,f,G-\gamma g\) on the
two actual old dirty rows. In particular
\[
             A+rB=1/2+z,\qquad
             A+r^2B=1/3+E(z),\qquad Ld=F(z).
\]
The genuine residual
\[
 L(c^3-\gamma d^2)-1/4-H(z)
    =(9/8)A+r^3B-\gamma(D_0+D)F(z)-1/4-H(z)
\]
factors exactly as
\[
             \frac{(2z+1)(-2j+2z+1)}{16(2j-1)} .
\]
Its only roots are the already actual \(D_0,D\).
At either, all \(Lc,Lc^2,Ld\) and row sum targets
match an earlier literal row, hence again duplicate.
The \(2j-1=0\) case was excluded by the true
third-row \(f\) requirement, not by this division.

A literal duplicate is impossible for a
full through-five physical frame. Every
candidate fifth row duplicates, contradiction.
Thus, if a full-frame eight-row dense-five
opening has just one quadratic-defect clock,
every nonzero defect there has the same
value. This does not eliminate equal-defect
repeat patterns, or the separately unresolved
four- and five-label arrangements.

Run **SYMPY_GROUND_TYPES=flint python3 -B verify.py**
and **sha256sum -c MANIFEST.sha256**.
The exact replay checks the actual old interventions,
both uniquely solved tap systems, and both exact
original fifth-row residual factorizations.
