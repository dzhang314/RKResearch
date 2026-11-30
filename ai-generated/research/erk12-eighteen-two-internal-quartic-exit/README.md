# Two internal ghosts cannot have full quartic rank in the regular \(f_6=7\) ERK12 chart

**Scope.** Work over the reals with a strict eighteen-stage tableau
of ordinary rooted order at least twelve and exactly two zero output
weights, both internal. Suppose
\[
        f_6=7,\qquad \dim(F_5\cap\ker B)=1,\qquad
        W=\operatorname{Ann}(E_6)\text{ is not clock invariant}.
\]
Then \(f_4\ne4\). This does not treat \(f_4=3\), a two-dimensional
grade-five ghost room, invariant \(W\), or \(f_6=6\). It is a
written transfer of exact scalar gates, not a native Lean theorem
or a larger unrestricted width bound.

Use the
[exact two-ghost placement theorem](../erk12-eighteen-two-ghost-placement/README.md).
Write \(G=\ker B\), grade = rooted size minus one, and
\(D=L_6'/42\) for the fixed normalized five-node Lobatto factor.
That theorem gives precisely the internal ghosts at \(2,g\)
with \(3\le g\le10\), the true quadratic defect \(d=Ac-c^2/2\)
supported on those ghosts, and
\[
  F_6=G+wP_4(c),\quad W=hP_3(c),\quad h=2b(I-C)A-b(I-C)^2=Bw.
\]
Here \(w\) is zero on the ghost axes, its living head has at least
eleven distinct effective labels, \(F_5\) has living projection
\(wP_3\), and \(F_6\) vanishes at the physical endpoints.
Each living numerical fibre has at most two actual rows with
unequal \(w\) when there are two. No ordinary order assertion
on the projected reverse is assumed.

## 1. Two actual endpoint axes give a low-degree fixed marker

Both literal \(e_1,e_{18}\) belong to \(E_6\), and their scalar
models are \((X-1)D,XD\), respectively. This uses the sharp
annihilator equality \(W=BF_5\), terminal-zero \(F_6\), and
the anchored ordinary endpoint moments; in particular both
physical endpoint weights normalize to \(1/42\).
Let \(Q_L,Q_R\in P_4\) be their pure head coefficients.
The literal zero \((I-C)e_{18}+Ce_1\) has cancelling scalar
models; on each living head it gives
\((1-X)Q_R+XQ_L=0\). Comparison on eleven distinct head
labels makes this a polynomial identity. Thus
\(Q_R=XQ,\ Q_L=(X-1)Q\) for \(\deg Q\le3\).
Subtract the two genuine endpoint profiles. With an adjustment
of the sign this proves
\[
             D(c_i)=w_i Q(c_i) \quad\text{on head},\qquad
             D(c_i)=0\quad\text{at all living nonendpoint dormants}.
                                                               \tag{1}
\]
This does not identify a physical endpoint with another row of
the same clock.

For any nonzero factor \(P\mid D\) of degree at most three,
suppose that a true head read \(wL(c)=P(c)\) holds at all
living heads with \(\deg L\le1\). The actual living reverse
\(T=B_L^{-1}A_{LL}^{\mathsf T}B_L\), in reverse physical
order, pays the exact first masked primitive
\[
       T\big[Y(P(1-Y)-wL(1-Y))\big]
\]
at every living dormant. Its head multiplier has degree at
most two and its scalar input degree at most four, so this
is exactly the true \(L_5\) budget of the placement theorem.
The marked input vanishes at the physical reverse origin,
and at all head rows. It has a first nonzero living dormant
since it reads \(P(0)\ne0\) at the living reverse terminal.
The first such clock is an omitted root of the fixed
reflected \(D\), or the literal reverse terminal 1 by (1).
The strictly zero predecessor advance then gives
\(J[Y P(1-Y)](y)=0\) at that omitted root.
This is excluded by the independently checked
[fixed omitted-factor gate](../erk12-eighteen-six-pure-surplus/README.md#2-low-degree-multipliers-and-a-one-primitive-fixed-factor-gate),
which includes endpoint 1. The argument is entirely on the
living reverse; it never tries to correct the second ghost
from an insufficient original grade.

## 2. Full quartics give the right square and third moments

Assume \(f_4=4\). The actual living projection of \(F_4\) is
\(wP_2\): one clock advance into \(F_5\) gives the inclusion,
and its ghost kernel is exactly the genuine line of \(d\),
as \(d\in F_2\) and \(F_5\) has only one ghost axis-direction.
Use the actual \(v=A(d/d_2)\in F_3\), for which
\[
                       v=wR(c)\quad\text{on living rows},
                       \qquad 0\ne R\in P_1 .                 \tag{2}
\]
Indeed two paid shifts make the polynomial coefficient affine.
It is nonzero: if \(d\) has two nonzero ghost reads they are
equal and their clocks coincide, with \(g\ne3\) by the placement
theorem. So in that case \(v_3=A_{32}\ne0\).
If \(d\) has only one read, also \(v_3=A_{32}\ne0\) by
\(d_3=0,\ c_2A_{32}=c_3^2/2\) and literal origin nonduplication.
When \(g=3\) is the silent ghost, that nonzero \(v_3\), along
with \(v_2=0\), proves \(v\) cannot be supported on the ghosts:
any such true grade-three vector would be in the sole line
of \(d\). This covers a potentially nonliving physical 3.

The square \(v^2\) is a genuine grade-six pure, so
\(v^2=wS(c)\) on living rows for \(\deg S\le4\). Ghost reads
of \(v\) and \(v^2\) need not vanish. On the head the equation
is \(wR^2=S\); combining it with (1) gives the exact
polynomial identity \(D R^2=Q S\) on eleven distinct labels.

On the \(N\) distinct head labels let the actual pools of
\(bw,bw^2,bRw^3\) be \(P_1/H',P_2/H',P_3/H'\), where
\(H\) is the monic head hull. The degree bounds are
\(N-11,N-9,N-6\). The first two are the true \(F_5\) head
tests; the third uses the product of the genuine \(v\) with
two \(wP_2\) lifts from \(F_4\) at budget \(3+4+4=11\).
Since \(N\ge11\) and only sixteen stages are living,
\(P_1\ne0\) (otherwise every distinct head needs two
nonzero-weight rows). The square yields
\[
                         R^2P_2=SP_1,\qquad RP_3=SP_2,        \tag{3}
\]
as polynomial identities by the same exact head comparison.
At an actual effective root of \(R\), \(P_3=0\) as a true
marked cube pool, not as a formal inference at a pole.

## 3. No square-fit branch survives

Normalize \(R\) to 1 or \(X-\rho\) by rescaling the true
cubic \(v\). When \(w=P/Q_*\) is a uniform rational fit
with coprime numerator and denominator, the ordinary head
rule \(Q_*P_1/(P H')\) is equivalent to formal residues at
\(Z(P)\) through degree \(N+\deg P-2-\deg(Q_*P_1)\).
This follows by taking partial fractions of
\(Q_* P_1 f/(P H)\) with its exact \(1/X\) coefficient.
It includes derivative residues at repeated roots.
Uniform fits also make each head label physically singleton
among head rows, by the actual same-clock \(E_6\) separation.

* If \(R=1\), then \(w=P=S\) on every head and \(P\mid D\).
  For \(\deg P\le3\) apply the fixed omitted-factor gate
  of section 1 with \(L=1\). For a quartic \(P\), (3)
  forces \(P_3=P^2P_1\), hence \(N\ge14\).
  The only living dormants remaining can be the two
  actual endpoints. The virtual head rule is exact
  through degree eleven. The positive scalar test
  \(X(1-X)P(X)^2\) has degree ten, kills all the formal
  head contributions and the two actual endpoints,
  and has nonzero ordinary integral, contradiction.
* If \(R=X-\rho\) and \(S(\rho)\ne0\), \(P=S\) is quartic:
  \(\deg DR^2=7\), \(\deg Q\le3\), and \(\deg S\le4\).
  There is no head at \(\rho\). The uniform fit
  \(w=P/R^2\) and (3) give \(P_3=P^2P_1/R^3\), so
  \(R^3\mid P_1\) and again \(N\ge14\).
  The virtual rule through degree \(m+7=11\) for
  \(m=\deg P=4\) leaves just the same degree-ten
  positive scalar contradiction.
* If \(S=RP\) with \(P(\rho)\ne0\), then (3) forces
  \(R\mid P_1\). An effective \(\rho\) would make
  \(P_3(\rho)=0\), hence \(R^2\mid P_1\) and both
  first and square actual head pools zero there.
  At most two distinct nonzero amplitudes \(w\) occur
  there; their first and square matrix is invertible
  (the one-amplitude case is immediate), contradicting
  nonzero individual weights. Thus \(wR=P\) on all
  living heads with no effective pole, and \(P\mid D\)
  by \(RD=QP\) and \((R,P)=1\). Now \(\deg P\le3\)
  and section 1 applies with \(L=R\).
* If \(S=R^2P\), \(\deg P\le2\), the fit \(w=P\)
  holds off \(\rho\). Let \(\tilde w\) be a true
  grade-four lift of the living \(w\); it may read
  nonzero on the ghost coordinates. The true lift
  of \(r=w^2-wP(c)\) using \(\tilde w\) is
  \(\tilde w^2-\tilde w P(c)\) of grade at most eight.
  The paid \(br=hr=0\) need no control of its ghost
  values: both rows vanish at the ghosts. The living
  support of \(r\) is only at \(\rho\), where at most
  two nonzero-head mismatches have unequal \(w\).
  As first and marked sums of
  \(b_iw_i(w_i-P(\rho))\) vanish, neither mismatch
  can exist. Thus \(w=P\) on all living heads,
  \(P\mid D\) polynomially by (1), and section 1
  applies with \(L=1\).

This completes the \(f_4=4\) exclusion with either one or two
nonzero ghost defect amplitudes and any allowed same-clock
living peers. Only the two displayed positive scalar tests
use the ordered real field in the new arithmetic. The fixed
omitted-factor certificate and the rank/primitive ingredients
were already verified in the linked packets; no new scalar
elimination or Lean source is needed here.
