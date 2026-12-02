# Two proportional-read obstructions in the moved-u rank-one chart

Use the literal 20-stage two-twin splice, true forward/rooted
cofactor requirements and new chronology
\[
     0,a_R,p_1,s_1,u,p_2,s_2,t,\ldots
\]
of the
[general full-quartic theorem](../erk12-f8-two-twins-before-both-full-quartic).
All actual nonendpoint clocks and masses remain distinct and live
as there; the two first-copy quadratic contrasts are nonzero.
The true scalar quartic rank is at most one. Then the true pooled
cubic is zero: otherwise a live constant cubic cofactor and its
actual clock prefix give two quartic directions. This note
treats true raw rank three and a separate physical duplicate case.
It does not require that the fifth scalar cofactor span already
be quadratic.

## Real rank three through cubic

The three raw nonorigin contrast coordinates are those of old
\(a_R,p_1,s_1\). The fixed actual submasses recover the corresponding
second-copy contrast values from the first-copy values. Both \(u\)
and each other unshared donor have zero values on these contrasts.
Consequently, if the genuine \(D_3\) is three-dimensional,
its restriction to those three raw coordinates is an isomorphism.
The three independent inverse coordinate inputs are real nominal-zero
word combinations through length three. Their primitives are true
quartic tests, not pure clock surrogates.

Compare the physical \(u\) row and the effective \(p\) primitive row.
The \(u\) row sees just \(0,a_R,p_1,s_1\), and the actual pooled
\(p\) row sees only these and \(u\).
For each of the three cubic contrast inputs the
pooled \(\mathcal L\) outputs are the corresponding three old taps,
with no \(u\) contribution. They must lie on the same scalar
quartic line after cofactor weighting. At \(u\) these three taps
cannot all vanish: its true quadratic \(\mathcal LY=u^2/2\)
is nonzero and the real origin has clock zero. Thus the three
old taps of the pooled \(p\) row are \(\lambda\) times the \(u\)
row's three old taps. Rank zero is already impossible in this
case. The same \(\lambda\) relates the unweighted \(p,u\)
responses of every quartic defect, including
\(g=\mathcal LY^3-Y^4/4\); the actual nonzero cofactor ratios
cancel in this formulation. This uses a common scalar line,
not separate proportionalities with different constants.

Let \(k\) be the literal pooled \(p\) tap into \(u\). On \(Y,Y^2\)
zero quadratic and cubic errors give
\[
       \lambda u^2/2+ku=1/2,\qquad
       \lambda u^3/3+ku^2=1/3.
\]
The two divisions are allowed since \(u\ne0\). They give
\(k=(1-u)/u^2\) and \(\lambda=(3u-2)/u^3\).
The actual quartic \(g_p=\lambda g_u\) now gives the third
independent equation \(\lambda u^4/4+ku^3=1/4\).
Its residual with the two exact solved values is
\(-(u-1)^2/4\ne0\). Hence this raw-rank-three branch is
impossible for any actual old match.

## Real rank two with an actual early duplicate

Suppose instead that \(D_3=\langle d,Yd\rangle\), where
\(d=\mathcal LY-Y^2/2\). If \(a_R=1\), the same-clock
\(f=\mathcal Ld\) relation with the old \(f_a=0\)
forces \(f_{p_1}=0\). Its sole nonorigin donor is old \(a_R\),
with \(d_a=-1/2\), so that tap is zero. Thus the actual
\(p_1\) row is identical to the old origin-only row.
If \(a_R=s\) and the actual \(s_1\leftarrow p_1\) tap is zero,
the same \(f\) relation forces its only old nonorigin tap
zero, so \(s_1\) is literally the old origin-only row.
In either case the old duplicate and first copy have the
same actual quadratic defect, not merely the same scalar
clock. Neither statement assumes a new physical forward
fold or removes a stage.

Now the actual predecessors of \(u\), apart from the origin,
have the two labels \(1,s\) with a true common nonzero
quadratic defect \(d_1,d_s\) at each label. The effective
\(p\) row can also use \(u\), with \(d_u=0\). Denote by
\(P_y,S_y\) the combined chronological taps from either
row at clocks \(1,s\), and not the \(u\) tap. Since the actual
cubic \(f\) is zero at both effective rows,
\[
                         d_1P_y+d_sS_y=0 .
\]
At \(u\) the pair cannot be zero since \(u^2/2\ne0\).
Thus the two pairs are proportional with some \(\lambda\).
The true quartic defect \(h=\mathcal L(Yd)\) reads
\(h_y=(1-s)d_1P_y\); at \(u\) it is nonzero, and it has
exactly the same proportionality factor \(\lambda\).
Rank at most one now forces \(g_p=\lambda g_u\) as above.
The pure moments only depend on the clock totals, so the
same failed quartic \(-(u-1)^2/4\) proves the contradiction.

In particular, together with the
[matched \(s\) live-tap rank-one result](../erk12-f8-two-twins-before-both-rank-one-fifth-veto)
and its [full fifth complement](../erk12-f8-two-twins-before-both-full-rank-veto),
the old match at \(1\) or \(s\) is closed for rank at most one.
A distinct old match with genuinely rank-two raw cubic and
rank at most one quartic is not covered. Nor does this
argument apply when the purported first-copy quadratic
contrast is actually zero.

## Replay

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
The script regenerates the original symmetric moment residual
and the actual chronological duplicate equations.
