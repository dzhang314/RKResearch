# True zero pooled p-to-s tap does not remove the fifth obstruction

This extends the guarded
[rough-s next-recipient exclusion](../erk12-f8-two-old-eleven-scalar-rough-s-next-veto)
to the \(\epsilon=p\leftarrow s=0\) case of its **same actual
one-dimensional cubic profile**, with the other guards intact.
In particular \(p\) is still truthful through cubic after
the actual half-mass pooling, the two raw \(p\) defects
are opposite and nonzero, and \(s\) is allowed a genuine
nonzero cubic primitive defect.
No new conclusion applies to a true two-dimensional
cubic leakage space, altered scalar supports, or arbitrary
real width-twenty methods.

## Replace the actual fourth source, not its limit

Use local \(p=1\). At \(\epsilon=0\) the older four
actual coordinates are \(0,a,p_1,p_2\), \(a\ne0,1\).
The genuine primitive \(\psi=L\omega\) from the previous
argument now vanishes at the pooled \(p\); it cannot
supply the original nonzero-p fourth basis direction.
Use instead the actual word \(\theta=L(Yd)\),
\(d=LY-Y^2/2\). This is a homogeneous fourth word
combination on the original old and scalar rows.
Because no actual \(s\) tap is used at the \(p\) pool,
the true old identity gives
\[
     \theta_p=Ld_p+\frac a2\bigl(LY_p-L(Y^2)_p\bigr)
                    =\frac a{12}\ne0 .
\]
The identity follows by evaluating \((Y-1)d\) on the
four original old coordinates and the distinct old
\(a\) cardinal. It uses \(Ld_p=0\) and the actual
\(1,1/2,1/3\) moment frame, not a limiting coefficient.

The normalized \(\theta/\theta_p\) restricted to those
four old rows is
\[
     \chi(Y)+c(Y-a)d,\qquad \chi(Y)=\frac{Y(Y-a)}{1-a}.
\]
At \(0,a\) its actual value is zero (the old \(a\) row
only reads the origin). At the twins its true mean is
one, with any difference represented by the opposite
nonzero \(d\) contrast. This proves the literal formula
on both raw copies. On the live scalar labels
\(\theta/\theta_p\in R_{\rm pay}P_2\) by the
retained actual fourth payment. Subtract the unit
\(p\) cardinal \(\delta_e=g_p\ell_p/g_i\) of the
cofactor-weighted quadratic; the difference vanishes at
\(p\), so lies in \(GP_1\), \(G_i=C_G(y_i-1)/g_i\).
This unit cardinal is merely a polynomial decomposition
of the genuine \(\theta\) profile. It is **not** an
actual nonzero tap at this boundary.

Now apply the original \(L\) to \(\theta/\theta_p\).
The old term \(cL((Y-a)d)\) is in the already paid
fourth/cubic profiles. In lifting \(\chi\), its true
nominal primitive is \(I_y\chi\); the \(LY^2\) error
introduced by the new cubic mode is again an already
paid profile. The remaining actual innovation equals
\(\Gamma(\delta_e-\chi)\) modulo \(\Gamma(GP_1)\).
The latter is paid from the actual \(G\) fourth and
\(YG\) fifth conditions. Finally
\(\chi=Y+D_0/(1-a)\), so the \(D_0\) piece is a multiple
of the already paid fourth \(F_D+\Gamma D_0\).
After subtracting the retained \(u\leftarrow s\) gauge,
which only contributes a cofactor-weighted quadratic
in the actual \(s\) column, the resulting additional
genuine fifth read is
\[
                            Y^2/2+\Gamma^0(\delta_e-Y).
\]
This is exactly the third *unnormalized* fifth condition
obtained from the nonzero-p source in the previous
argument. Here it is earned independently from
\(L(Yd)\), without dividing by \(\epsilon\).
The first two fifth conditions are unchanged.
The prior exact \(v-R\) determinant and exceptional
moment argument therefore apply, excluding ordinary
order twelve in this boundary as well.
The proof makes no claim about ordinary order eleven.

## Literal nonvacuity of the first-r prefix

Keep the pinned exact rank-two scalar mesh and true
first-fifth equations at \(r\), but rebuild the actual
old rows with \(\epsilon=0\).
The now separate \(p\) average uses only \(0,a,p_1\)
and \(d_1=a/(2(2-3a))\) at its nonzero denominators.
The actual \(s\leftarrow p_1\) is \(1/60\), with two
original cubic defects nonzero, and \(u\leftarrow s=1\).
The literal independent reconstruction checks all 62
positive-length original words through length five
on the first five scalar labels. It checks
\(\theta_p=a/12\) and the exact zero actual \(p\leftarrow s\).
This is a genuine strict first-r prefix, not a full
order-eleven or order-twelve tableau.

## Replay

Python 3 and python-flint. Set RK_FIFTH_RANKLOSS to the
pinned scalar mesh sibling if not adjacent.

~~~sh
set -o pipefail
python3 -B physical.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
