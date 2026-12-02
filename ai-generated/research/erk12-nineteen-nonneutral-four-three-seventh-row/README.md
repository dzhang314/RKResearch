# The genuine seventh row of the escaping four/three tableau

**Result.** Retain the original real strict width-nineteen ordinary ERK12
hypotheses of the [first-six theorem](../erk12-nineteen-nonneutral-four-three-first-six/README.md),
including its protected full-spread flags, nonneutrality, and \(w=Ad\notin U\).
Use original physical indices, grade equal to rooted size minus one, and set
\[
 x=c/t,\quad t=c_3,\quad A_0=A/t,\quad V=w/w_3,\quad
 W=A_0((x-1)V),\quad S=x_6,\quad z=x_7,\quad v=V_7.
\]
All powers and products in stage columns are pointwise. Then \(d_7=0\),
\(z\notin\{0,1,2\}\), and
\[
 (z-S)(z-2)(v+z^2(z-2))=0,\qquad
 \frac{A_{76}}{t}=\frac{(z-2)(v+z^2(z-2))}{4S(S-1)(S-2)}.       \tag{1}
\]
If \(z\ne S\), the literal tap \(A_{76}\) vanishes,
\(v=z^2(2-z)\ne0\), and \(W_7=z^2(z-1)(3z-7)/3\).
If \(z=S\), the amplitude \(V_7\) cannot equal \(V_6\).
No binary condition on the later failure, no nonzero weight for these rows,
and no distinctness of the other physical clocks is assumed.

## Paid grade-five identity

The actual first-six data give \(V_4=-4\), \(V_5=k\ne-4\),
\(x_4=x_5=2\), \(V_6=S^2(2-S)\), \(S\notin\{0,1,2\}\),
and \(A_0V=(1-x)V\). Also
\[
 F_5=\mathbb R d+\mathbb R W+VP_2(x),
\]
where \(P_2\) denotes scalar polynomials of degree at most two.
Indeed \(W\) has a nonzero grade-five accessory coefficient, tested
against \(V\) on 4 and 5 in the cited first-six theorem.
The same theorem gives \(F_3=\langle d,V\rangle\),
\(F_4=\mathbb R d+VP_1(x)\), and a one-clock \(d\)-line with
constant nonzero amplitude \(d_2=-c_2^2/2\) and \(w=0\)
on its entire support.

If \(d_7\ne0\), then \(c_7=c_2,\ d_7=d_2,\ w_7=0\).
The only earlier nonzero \(d\) is at physical 2, so \(A_{72}=0\).
The exact first three scalar primitives, including the \(d\)-coefficients
in first-six equation (1), have zero right-hand sides there.
Their nonzero distinct donor clocks are \(t,2t,c_6\); their
three positive-power equations force all three pooled taps to vanish.
The true \(Aw\) then separates the two \(2t\) donors since \(V_5\ne V_4\).
The whole row is a padded duplicate of physical 2.
Any padded duplicate can be deleted by redirecting its later taps and adding
its output weight at the earlier equal row, preserving all rooted weights.
That contradicts the [real width-eighteen floor](../erk12-eighteen-real-coverage-join/PROOF.md).
Thus \(d_7=0\).

At any nondirty receiver among physical 3 through 7, let
\(\widetilde A_0\) omit column 2 in the original row of \(A_0\).
The discarded contribution to \(A_0x^j\) is
\(x_2^{j-1} V_i/2\) for \(j\ge1\):
\(w_i=A_{i2}d_2\), \(w_3=-c_2t^2/4\), and \(c_2t\ne0\).
This gives the actual compensated equations
\[
 \widetilde A_0x=x^2/2-V/2,\quad
 \widetilde A_0x^2=x^3/3-V/3,\quad
 \widetilde A_0x^3=x^4/4+(x-2)V/4.
\]
The last two also follow directly from the first-six primitive calibration.
The true grade-five \(A_0x^4-x^5/5\) lies in \(F_5\).
Removing column 2 changes only its \(V\)-multiplier on these rows.
At 4 this multiplier takes value \(3/5\) when tested against the
compensated discrepancy, and \(W_4=0\).
Since \(A_{54}/t=(4+k)/12\),
\(W_5=-(4+k)/3\); subtracting \(3k/5\) from the compensated discrepancy at 5
leaves \((4+k)/15\). Thus the coefficient of \(W\) is \(-1/5\).
At 3, \(W_3=0\) and the \(V\)-multiplier is \(-1/5\).
For the third independent evaluation, write \(D=(A_{64}+A_{65})/t\). The first-six
formulas give
\[
 \begin{split}
 D&=S^2(S-1)/12,\qquad A_{63}/t=S^2(S-1)/3,\\
 W_6&=-4D+(4+k)A_{65}/t=S^2(S-1)(3S-7)/3.
 \end{split}
\]
Substituting the two aggregate taps in the \(\widetilde A_0x^4\)-read
sets the multiplier at \(S\) to \((S^2+S-3)/5\).
Since \(1,2,S\) are distinct and \(V\) is nonzero on the three calibration
rows 3, 4, 6, these are enough to establish the actual whole compensated identity
\[
              \widetilde A_0x^4=x^5/5-W/5+(x^2+x-3)V/5.          \tag{2}
\]

## Seventh-row solution without a distinct-clock assumption

Write \(u=A_{73}/t,\ D_7=2(A_{74}+A_{75})/t,\ m=A_{76}/t\).
The compensated \(x(x-1)(x-2)\) primitive gives the second formula in (1).
The compensated \(x,x^2\) primitives give the two linear equations
\[
 u+D_7+Sm=(z^2-v)/2,\qquad u+2D_7+S^2m=(z^3-v)/3 .
\]
The genuine \(A_0 V=(1-x)V\) determines the two taps within the \(2t\)
group separately because \(4+k\ne0\). From it the actual \(W\)-read is
\[
 W_7=(1-z)v-u+(S-2)V_6m .
\]
Substitution into the degree-four compensated equation (2)
has left-minus-right exactly
\(- (z-S)(z-2)(v+z^2(z-2))/5\), proving (1).

If \(z=0\) or \(1\), (1) forces the harmonic value \(v=z^2(2-z)\)
and \(m=0\). The two scalar equations give \(u=D_7=0\).
The \(A_0V\)-equation separates the \(2t\) group and gives its individual
taps zero. The discarded column 2 is the same as in row 1 or 3
from \(v=0\) or 1 respectively, and column 1 is fixed by the row sum.
These are forbidden padded duplicates.

If \(z=2\), \(m=0\) and the same equations give
\(A_{75}=0\) and the literal affine padded row
\[
 A_{72}=\frac{t^2v}{2c_2},\qquad
 A_{73}=\frac{t(4-2v)}3,\qquad A_{74}=\frac{t(4+v)}{12}.
\]
It is exactly the line through original 4 and 5.
If \(v\) equals one of the two old amplitudes, this gives a duplicate.
Otherwise \(W\) is affine in \(v\) on these three same-clock nondirty
rows; so is the actual grade-five accessory \(u_*\), since \(W\)
has nonzero \(u_*\)-coefficient and \(F_5\) is as stated above.
The original \(U=\langle d,u_*,Cu_*\rangle\) is therefore affine there.
But the actual square \(w^2-P_{\rm act}(c)w\in U\) has a nonzero
quadratic coefficient in \(v\), and cannot be affine on three
distinct real numbers. This excludes the physical repeat \(z=2\).

If \(z=S\) and \(v=V_6\), then (1) gives \(m=0\).
All earlier taps match the original sixth row by the same two scalar
equations and the \(A_0V\) split, including the raw column 2 and the
sum-restoring column 1. This too is a padded duplicate.
Finally if \(z\ne S\), the remaining case of (1) supplies the stated
harmonic amplitude, zero literal sixth tap, and the formula for \(W_7\).
The proof does not exclude an arbitrary unequal-amplitude repeat of \(S\).

Run `python -B replay.py` for exact characteristic-zero arithmetic.
No Lean claim or unrestricted width-nineteen conclusion is made.
