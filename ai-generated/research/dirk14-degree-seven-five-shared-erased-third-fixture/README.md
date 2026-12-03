# A real zero-weight helper at the third proper reverse row

This is an exact real **twelve-row old bank, degree-thirteen
scalar rule, and four physical reverse rows** in the
[five-shared two-print fold](../dirk14-degree-seven-five-shared-first-off-timing/README.md).
The fourth of these reverse rows, the third proper one,
has physical new weight zero and nonzero raw quadratic
defect and self. The old row at its clock has positive
individual weight. The two actual old printed profiles and
their prescribed new residuals pay both sets of seven
true print moments and all four \(H\)-clock pads. This
does **not** supply the remaining four reverse rows, a
full 20-stage tableau, or ordinary order 14.

## Scalar labels and the true old actions

Let \(x_0<\cdots<x_5\) be the six real roots of the monic
shifted Jacobi polynomial \(J_6\) for \(X(1-X)\). The eight
numerical labels are \(0,1,x_0,\ldots,x_5\).
Use reverse chronology \(0,s,t,z,1,x_1,x_4,x_5\) for the
numerical assignments (the relative order of the two
unconstructed shared rows \(1,x_1\) is not required here),
where \(s=x_3,\ t=x_2,\ z=x_0\). The off labels are
\(x_4,x_5\). The inherited old reflected clock \(a=s\) gives
scale \(\lambda=1-s\); append the three old clean rows in
physical order \(x_1,t,z\). The root intervals and all
original old pivots are certified outward.

The scalar hull \(X(X-1)J_6\) gives degree \(13\) by
Jacobi orthogonality. On the four live shared new sites,
split the numerical cardinal weight equally between the two
physical copies. At \(z\) place the whole positive numerical
weight on its old copy and zero on its new copy. At the three
unshared new labels the whole weight is new. Only the five
specified measured old rows carry old weights. The replay
checks all fourteen scalar moments with these actual
physical weights.

At the first appended old row the literal first-nine plus
self square gives its two actual prints. Their ratio is
\(\eta\), marked \(A_o(c^3h)\) to sixth \(\rho_6\).
The actual second appended row has its one earlier-clean
tap fixed by retaining that ratio. At the third appended
row use the two genuine earlier-clean taps to prescribe
both prints with ratio \(\eta\), through an outward
nonzero two-by-two pivot. These are the actual old
rows, not independently assigned old printed values.
All original old profiles through size seven on the
measured copies and through size eight on the inherited
pure copies are checked on the reconstructed causal rows
(200 original trees in the evaluator).

## A literal raw, not weight-normalized, helper

Write \(H=D_2\) for the raw reverse quadratic defect.
At every live share prescribe \(H_i=w_i h_r(X_i)\) (only the
constructed rows are verified to attain it). The first
proper reverse row is the trapezoid with
\(h_r(s)=s^3/6\). Write \(\tau=t/s,\ \zeta=z/s\).
The helper has raw physical weight zero; among the
weighted scalar inputs to its row only \(0,s,t\) are
available. Its actual \(D_0,D_1\) are zero and its
quadratic read is \(H_z\ne0\). Thus its cubic read is
\((s+t)H_z\), by the actual three-donor hull
\(X(X-s)(X-t)\). Enforcing the genuine affine \(D_3/H\)
continuation from the first two proper rows gives
\[
 \frac{h_r(t)}{s^3}
       =\frac{\tau^3(2-\tau)(\zeta-1)}
                    {12(\tau-\tfrac12)(\zeta-\tau)}.
\]
This follows from the true second-row primitive of that
same cubic hull, whose quadratic excess is \(h_r(t)\);
the three denominators are guarded.

Let \(K(X)=X(X-x_4)(X-x_5)\), \(Q\) the original
eight-label new hull, and
\(L_i=W_i Q'(X_i)F_i\), where \(F_i\) is the actual old
sixth value in unscaled units. The four live shared
heights use the true cardinal formula
\[
  h_r(X_i)=\frac{s^3}{6}\,
       \frac{K(X_i)}{K(s)}\,\frac{b-L_s}{b-L_i}.
\]
Here \(L_s=0\). The required second height uniquely fixes
\(b\); the outward check gives \(b\in(.00009154,.00009156)\),
away from all four live poles. The actual last old pair is
therefore chosen with \(W_zQ'(z)F_z=b\), using the live
two-tap solve above. This pays the erased row's cardinal
numerator as an exact identity, not a small denominator.

Fix \(H_z=1/100\). Compute the raw helper incoming taps
by applying the exact scalar moment read \(p\mapsto
H_z[X^2]p\) on the three physical scalar donors
\(0,s,t\), dividing each tap only by its live donor
weight. Its self does not affect those scalar reads and
is chosen to pay the true affine \(MH/H\) at \(z\).
The replay checks all three incoming taps live and self
in \((-.698,-.696)\). It checks original \(D_0,D_1,H\),
the two affine marked equations, and the genuine helper
higher ratios \(D_j/H\) for \(j=3,4,5\) on these four
literal rows. It never divides by the helper weight
or normalizes through that coordinate.

## Both original printed moment systems are paid

The replay decodes the actual two old printed vectors
in the physical \(P_7+F_6\) square. For either decoded
polynomial \(T\), its new residual \(\Gamma\) is formed
from the actual cardinal difference
\[
            w_i\Gamma_i Q'(X_i)=b_T-W_iQ'(X_i)T(X_i).
\]
The constant is \(\lambda^7 b\) for the sixth and
\(\eta\lambda^7 b\) for the marked print. At the
helper the right side is exactly zero; choose its
literal residual value so that \(H_i\Gamma_i\) has
the same five-point shared cardinal cofactor as at
the other four shares. This value is nonzero. The
five-point cofactor pays the four actual clock pads.
All seven negative and physical printed moment
equalities are also independently checked. The two
residuals are the prescribed genuine print targets for
the unchanged two-print forward fold, whose sixth
and marked corrections have a live actual \(f_7(d)\)
pivot. This last observation does not pay any of the
remaining raw reverse conditions.

## Exact replay

The single executable predecessor is the scaled
actual clean-bank source. The real sites are isolated
by exact rational polynomial arithmetic and evaluated with
outward real balls; the equalities follow from the stated
linear/cardinal constructions, with the replay checking
the literal actions. There is no floating root search in
the certificate.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
