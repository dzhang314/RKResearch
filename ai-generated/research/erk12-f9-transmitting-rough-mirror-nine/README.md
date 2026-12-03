# A strict 19-stage order-nine ERK with a genuinely transmitting rough mirror

This is an exact **19-stage real method of order nine**, in which an
interleaved mirror of a rough old row is used by a later receiver.
The tap, with its opposite old-row correction, changes an actual
order-eight rooted output when blocked. This verifies a new
physical geometry, not a new ERK11 or ERK12 bound.

## Original layout and exact terms

Keep the old head and scalar clocks from the
[single nontransmitting rough mirror](../erk12-f9-paid-rough-mirror-nine).
The new chronology is nine old rows, eight clean rows, the
mirror at the third old clock \(r\), then the ninth clean row
\(w\). Give the mirror weight \(-1\), the third old row weight
\(+1\), and retain the previous exact scalar quadrature elsewhere.
The mirror uses the actual old incoming row adjusted by
\(\nu E D_9\) and clean taps \(R=-\nu\), with \(\nu_w=0\).
The clean block \(B\) is otherwise as usual, but the final
clean receiver adds the literal term
\[
                 s\bigl(\Phi_{\rm mirror}-\Phi_{F,r}\bigr),
                       \qquad s=\frac1{5\lambda_w}\ne0 .
\]
Thus the actual last row has the extra mirror coefficient \(s\)
and old column correction \(-s\). Their row sums cancel, so
the physical clock is unchanged. The mirror is not an unused
row, and no rows are folded.

Let \(V_j=\lambda^{\mathsf T}C^jB+r^j\nu\) on the nine clean
coordinates, with \(C\) the primal clock mark.
Write \(\theta=\lambda_w s=1/5\).
Through order nine the other children of a root with a large
child have total size at most two. The corresponding rough old
primitive factors are nominal there. In the actual mirror path,
the original changed primitive is \(Rz_u\), where
\(z_u=Eh_u+e_u\) as before. The extra receiving route exists
only at the last clean slot \(w\), never read by another row.
So the path corrections below occur only on the first two
edges of an output word, with the two true marked factors
\(X_w\) and \(r\), respectively:
\[
 \begin{array}{c|c}
 BB&V_0B-\theta\nu\\
 CBB&V_1B-\theta X_w\nu\\
 BCB&V_0CB-\theta r\nu\\
 BBB&V_0B^2-\theta\nu B .
 \end{array}
\]
The one-primitive rows \(V_0,V_1,V_2\) are unchanged.
The receipt checks all 21 exact equations on the original
source spaces, using the displayed four corrections and
continuous integration targets. Expanding the unique
large-child path still telescopes after these actual word
payments, so the original stage-level model has no unpaid
transmitted term in this range.

## Causal solve and literal audits

The exact construction uses the first five clean rows of \(B\)
as zero and a strict \(4\times4\) tail \(S\). Prescribe
\(V_0|_{\rm tail}=w_0=(1,2,3,0)\). For each genuine \(H_6\)
input solve the first three direct read rows and the corrected
\(BB,BCB\) rows for the four clean receiver actions and the
one action of \(\nu\); this is a live five-by-five solve.
The corrected \(CBB,BBB\) rows give four linear equations
in the six strict entries of \(S\). In the second of these
families the physical row is
\[
              w_0 S-\theta\nu_{\rm tail}
                 =(w_0+\theta\lambda_{\rm tail}^{\mathsf T})S
                       -\theta w_0 .
\]
This comes from the actual prescribed \(V_0\), not an
additional free receiver. The corrected \(CBB\) row uses
\(V_1|_{\rm tail}=r w_0+\lambda_{\rm tail}^{\mathsf T}(C-r)S\).
After solving \(S\), complete the other source types and the
five-early-donor fan by literal linear solves. The last
coordinate of \(\nu\) is exactly zero, so its earlier placement
is causal. The nonzero compensated tap has magnitude above one.

Two independent literal recursions evaluate all **486** original
rooted weights through size nine in the exact sextic field.
They also verify that the mirror/old rough pair first differs at
size seven and a genuine change from blocking the signed tap
first occurs at size eight. In the size-eight double-unary parent
of the size-six bush, the active versus blocked weight difference
lies in \((1.43877356,1.43877357)\cdot10^{-5}\).
The original size-ten tree with three leaves and a size-six bush
has positive elementary-weight defect in
\((3.91726252,3.91726254)\cdot10^{-6}\), proving exact order nine.

With Python 3 and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B construct_live.py | cmp - construct_live.log
    python3 -B trees_live.py | cmp - trees_live.log

Use RK_RESEARCH_DIR for the canonical research directory when
needed. No Lean verification is claimed.
