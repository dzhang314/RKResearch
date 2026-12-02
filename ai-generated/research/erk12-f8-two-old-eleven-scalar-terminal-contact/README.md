# Moving physical p gives an exact contact-free terminal pair

Continue the
[two-old-pair exact highest and r prefix](../erk12-f8-two-old-eleven-scalar-r-high-root)
but **move physical \(p\)**.
The true s,u action compensations, eleven-node cardinal rule,
old local \(a=1/4,\ s=1/2\), actual rough \(p\) twins and
independent real highest mixed shape are retained.
Among the four unshared labels after \(r\), take the middle
cubic root first and the final three actual reverse rows as
\[
                    a_{\rm phys},\ Q_{3,\rm low},\ Q_{3,\rm high}.
\]
This establishes exact compatibility of one original
**contact-free** terminal rank test, not the actual canonical
forward \(H\) contact conditions. No full ordinary method
or improved stage bound is claimed.

For the true \(F_8\) source \(H\subset KP_3\), subtract
the three supported spikes as in the
[fixed late proof](../erk12-f8-two-old-eleven-scalar-r-high-fixed-tail-veto).
The actual highest non-dark shape on \(N=RP_3\)
is proportional to
\((A_\xi/A_1){\rm ev}_1-{\rm ev}_\xi\).
The true dual \(v\) killing \(YP_4\) with this restriction
is computed by the exact four-coordinate polynomial solve.
Its normalization only uses actual scalar cofactor weights.
Let \(\sigma_i=v_i/\lambda_i\),
and \(Q_h(X)=I_Xh-Xg(X)I_1h\) the true Jacobi-adjusted source primitive.
For fixed penultimate and last unshared columns \(J,L\),
restrict the four moment functionals \(Q_{\bullet}(x_i)\)
to the two-dimensional space \(K(X-x_J)(X-x_L)P_1\);
call the two vectors \(Q_i\).
With \(K_*\) the third-from-last actual unshared column,
causality requires
\[
 \sigma_L\det(Q_J,Q_{K_*})
  -\sigma_{K_*}\det(Q_J,Q_L)
  -\sigma_J\det(Q_L,Q_{K_*})=0 .
\]
This is the genuine contact-free rank condition multiplied
by the live last denominator. It follows because a nonzero
member of \(H\) vanishing at \(x_J,x_L\) has zero true adjoint
on both \(J,K_*\), whose only actual later receivers are
among \(J,L\). The old signed and scalar endpoint folds
do not supply a new physical final read.
At the prior fixed \(p=-3/20\) root every such true determinant
was nonzero, so merely choosing a different final order at
that fixed mesh could not give this result.

The seven exact equations here are the true shared-\(t\)
quadratic, two collision-free shared-\(r\) integrals,
three actual monic cubic node constraints, and the displayed
cleared true terminal determinant.
Their unique root in the recorded cube has physical
\(p\approx-.25019716162105,\ r\approx.03967708838485\)
and local \(u\approx1.35677111701217,\ t\approx1.17119601074786\).
The three real cubic roots are near
\(.3781439943724,.6713510938254,.8951428027472\).
The exact outward rational cube has radius \(10^{-88}\),
preconditioned center displacement \(<10^{-121}\)
and contraction \(<10^{-35}\).
The derivative checks cover the original scalar and high
divisions. Every cardinal weight is nonzero with mixed signs,
actual distinct clock gaps exceed \(.0396\), and all
four possible last normalization ratios are nonzero.
The original mixed-shape ratio is strictly live; the
chosen last ratio has absolute value \(>1.69\cdot10^{-6}\).
The actual penultimate contrast on the two-space is nonzero,
so the determinant is not a vacuous rank-zero test.

The independent physical recurrence checks the two true
rough \(p\) copies, all 14 genuine lower words, and the
16 original fourth input pairings at \(r\) and on the
highest null shape. Only the stated one terminal-rank
identity is added here. In particular no inference is made
that the true remaining two canonical forward contact
conditions hold, or that a full late strict tableau exists.

## Replay

Python 3 and python-flint. No search or external packet
is needed for the arithmetic replay.

~~~sh
set -o pipefail
python3 -B physical.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
