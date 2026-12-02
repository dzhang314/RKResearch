# A true separated seventh and an undivided returning square in the wider W9 chart

This is a positive exact seventh on the
[quadratic $P,Q$, extra $S$ frame](../dirk14-wide-w9-six-and-gates/README.md).
It supplies all 70 original scalar and marked reads
on the first seven physical reverse rows. A separate
fixed-geometry return test shows that this particular
seventh does not extend to its prescribed physical
eighth. No scalar attachment or full order is claimed.

## Exact separated real seventh

Set $r=1/2,u=1/5,z=7/10,v=87/100$ and choose the
positive sign of the actual fourth-height radical
in the predecessor's quadratic formula. Keep
$h_z$ and the fifth-proper clock $w$ as the two
variables. Build the original first six and the
three divided $F_j$ from the preceding result.
Use the live pivot $wV_0(w)-V_1(w)$ to choose $e$
by $F_1-wF_0=0$, and solve the two actual
deflated equations
\[
                  F_0=0,\qquad F_2-w^2F_0=0 .
\]
The executable gives a radius-$10^{-80}$ outward
box about the stored exact dyadic approximation to
$(h_z,w)\simeq(-.05415334383,.68105430948)$.
A live fixed inverse gives derivative error less
than $10^{-4}$ by maximum row sum and a center
correction less than one third radius. Contraction
therefore gives a true common real zero on the
checked same radical with all defining operations
live. At that zero the earlier selected first
difference is exact, so all three original marks
are paid. All seven numerical clocks are distinct,
with gaps larger than $.018$. The cofactor divisor
$M(w)$ lies in $(.00021,.00022)$ and the difference
pivot lies in $(-.0272,-.0271)$.
The genuine fifth-proper height lies in
$(-.0287,-.0285)$ and its self lies in $(.102,.104)$.
The actual scalar/$g$ row is rebuilt on its full
seven-column $P_5+g$ square, and all **70**
original comparisons are independently enclosed.
This is not a co-site limiting row.

## Original two simultaneous shifted marks, with no leading-coefficient division

At the prospective physical returning $1$ choose
$p_5$ through the origin and five proper heights.
As before the samples of $q=(Y-1)p_5$ and the
degree-at-most-six numerical remainder $r$ of
$Yq$ represent the literal $(Y-1)h$ and
$(Y^2-Y)h$ on all eight original columns.
The first physical $1$ is retained with height
zero and $g=1/6$, and the second has the actual
unknown returning height $H$ and $g_d=-1/6$.
In particular both shifted inputs vanish on
both copies.

Do **not** divide by the leading coefficient
of $p_5$. Write $b_f=[Y^6]f$ and
$f_l=f-b_fY^6$ for either $f=q,r$.
The two original shifted marks are the simultaneous
linear system in the true output $L=A(Y^6)$ and $H$:
\[
 \begin{pmatrix}
 b_q & \mathcal T q_l(1)-(R-Q)(1)\\
 b_r & \mathcal T r_l(1)-(S-R)(1)
 \end{pmatrix}
 \binom{L}{H}
 =-\binom{Jq_l(1)+g_dE(q_l)}
          {Jr_l(1)+g_dE(r_l)} .
\]
Thus a nonzero **joint** pivot suffices without
requiring either leading coefficient or the earlier
separately divided height pivot nonzero. In particular
there is no need to decide whether $[Y^5]p_5=0$ on
this actual branch. This is a rewrite of the exact
original two marks, not a newly imposed linear
approximation.

At the certified seventh the joint determinant lies
in $(-3.58,-3.57)$. The other end of the check uses
the actual $P_6+g$ square on the eight physical
coordinates with the solved scalar $Y^6$ target.
It has returning height in $(.1878,.1881)$ and
self in $(.1876,.1879)$, pays the original scalar
and $g$ comparisons, and pays both displayed
shifted marks. The remaining original unshifted
$Ah-HQ(1)$ is strictly in $(.3482,.3484)$.
The two shifted equations make the other two
marked errors equal to this one; they do not
pay the unshifted error. The prospective
return is therefore ruled out **at this fixed
point only**. A moving common root needs a
separate exact existence proof.

## Replay

SymPy and python-flint. The preceding exact
literal-row frame is manifest-pinned.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
