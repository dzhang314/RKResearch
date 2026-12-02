# A real separated low prefix with actual $C_3=0$ only

This is a positive literal eight-reverse-row fixture for
the exact delayed $r,u,z$ ingress. It has the true scalar
fifth-power ratio $C$ quadratic, while the original
marked ratio $R$ still has a nonzero cubic term. It does
**not** certify a signed scalar rule, an affine
cofactor, a ninth, or an ordinary DIRK14 tableau.

Keep the guarded first five
[moving original rows](../dirk14-null-restore-fifth-delay-ru-ingress/README.md)
at $r=1/2,u=1/5$. In the original fourth contact
let $p=p_0+\epsilon M_4$, and
\[
 V=Q+6p(1)-\mathcal T p,\qquad
 \mathcal T p=\lambda [Y^3]p+P[Y^4]p .
\]
In particular $V'=Q'-P'\epsilon$. Choose the explicit
guarded rational $\epsilon=(Q'+1)/P'$ so $V'=-1$.
The exact quotient of $Jp-pV$ by $M_4$ is affine,
because the origin and the first three proper reads
are already paid. Its leading coefficient is nonzero.
Its remaining linear root gives the literal fourth
proper in $(.9804,.9806)$, with a live height and all
original scalar/$g$ and $h$ comparisons. No fourth
height quadratic is being inferred from a small
numerical residue.

Fit the true actual $C,R$ on the four proper rows.
At this fourth, with $M=M_4(Y-v)$, the original
primitive identity of the
[fifth-contact proof](../dirk14-null-restore-fifth-delay-eight/README.md)
is
\[
 a_0(\mathcal T M-6M(1))=V^2-(1+V')f .
\]
The right side now has degree at most two. Since
$a_0$ and the monic leading coefficient of $M$
are live, the actual $C_3$ on the left is exactly
zero. This implication uses the exact identity,
not interval containment. The independently fitted
actual $R_3$ belongs to $(5.21,5.22)$ and is not
a zero cubic.

Continue with each root of the true unsquared
fifth-proper contact, in $(.606,.608)$ or
$(1.049,1.050)$, and both live returning-height
radicals on each. All earlier scalar/marked
columns, seventh exact zero self, literal
unequal-height $1$ pair with opposite $g$, and
eighth self remain guarded. Each of the four
embeddings checks all 72 original comparisons.
This is only the lower physical law. Whether
an affine or other scalar layer satisfies its
stronger original weighted grade transfers is
a separate question; the absence of $C_3$
alone cannot answer it.

## Replay

SymPy and python-flint.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
