# One output-silent raw stage does not repair the distinct F11 attachment

Use the [same exact dense-six heads and contact-actuation attachment](../erk12-f11-five-eval-distinct-live-order12-veto)
with eight raw clocks distinct and disjoint from all five
old evaluation sites. Exactly one raw ordinary weight is
zero, and the other seven are live. The zero-weight stage
is a genuine possible receiver and donor; no vanishing of
its incoming row, outgoing column, or actuator entries
is assumed. The old weights, scalar block, and both contact
actuators are otherwise arbitrary.

**This chart cannot have ordinary order twelve.**
The proof uses the previously checked twelve head-scale
resultants, but the recovery of their hypotheses at an
ordinary-dead row is separate. Two or more dead raw
rows, repeated clocks and retained raw contacts are outside
this packet.

## 1. Terminal dead and the original physical equations

If the physical terminal raw stage is dead, delete it.
No earlier strict stage can read it, and its own
output weight is zero. Every original elementary
weight is unchanged. The result would have eighteen
stages, contradicting the
[established real lower bound](../erk12-eighteen-real-coverage-join/PROOF.md).
From now on the terminal raw weight is live.
The dead raw clock \(z\) is earlier; it may be
penultimate.

The old support, pure marked actuator tests, and true
low paired reads from the distinct-live theorem
use no division by raw weights. They remain valid:
through-six actual raw truth and full old physical
rank give the old output \(\mu D\), then the safe
size-seven \(K_5P_1\) reads force support on the
five actual old evaluation rows. Bushes give the
degree-eleven scalar rule. On size-six inputs the
two actual primitive discrepancies are independent.
Thus each old bad contact \(s\) has
\[
                   \lambda C^m U_s=b_s s^m
                              \quad(0\le m\le5).
\]
For \(j=0,1\), the true marked output roots give
\[
 \begin{split}
   &\delta_j=\lambda T^j B-\lambda T^{j+1}/(j+1),\\
   &\delta_j E(K_5P_{5-j})=0,\qquad
        \delta_j(s^mE\ell_s+C^mU_s)=0
                      \quad(0\le m\le4-j).
 \end{split}                                               \tag{1}
\]
All spaces and costs are the same true rooted
ones as in the first theorem, not nominal
replacement profiles on the dead coordinate.

Let \(N_7\) be the polynomial of the seven live
raw clocks and \(N_8=(X-z)N_7\).
For a nonzero deviation at level \(j\), the
first of the tests in (1) gives
\[
              \delta_{j,i}=\frac{p(c_i)}
                                    {K_5(c_i)N_8'(c_i)},
             \qquad p\in P_{1+j},\ p\ne0 .
\]
This interpolation uses **all eight** actual
clocks, including \(z\). At the live raw sites,
the pure marked equations now have one homogeneous
degree rather than two. They give
\[
 (c_i-s)\lambda_i N_7'(c_i)U_{i,s}=P_s(c_i),
             \qquad P_s\in P_1,\quad P_s(s)=-b_s N_7(s).
                                                               \tag{2}
\]
No claim about \(U_{z,s}\) follows from (2)
and no division by its ordinary weight is made.

## 2. Actual dead transport and the restored moment

Put \(G_7(c_i)=\lambda_i K_5(c_i)N_7'(c_i)\)
at the seven live sites. If \(P_s\ne0\),
let \(Q_s\) interpolate \(pP_s/G_7\) there.
It is nonzero, since \(\deg(pP_s)\le2+j<7\).
Subtract \(s\) times each previous corrected
test in (1). Multiplying their test polynomial
by \(X-z\) then removes the dead term and gives
\[
      \sum_{i\ {\rm live}} Q_s(c_i)c_i^k/N_7'(c_i)=0
                        \qquad(0\le k\le2-j).
\]
The reason the numerator is exactly \(Q_s\) is
that \(X-z\) cancels the extra factor in
\(N_8'(c_i)\) at a live site.
Thus \(\deg Q_s\le3+j\), and exact scalar
moments give \(\int K_5 Q_s P_{2-j}=0\).

Do not discard the dead coordinate from the
original difference at mark zero. That equation is
\[
 (z-s)\delta_{j,z}U_{z,s}
       =-\sum_{i\ {\rm live}}
                   \frac{Q_s(c_i)}{(c_i-z)N_7'(c_i)}
       =Q_s(z)/N_7(z).
\]
It is an **undivided physical transport law**, equivalently
\[
             (z-s)p(z)U_{z,s}=K_5(z)Q_s(z).
\]
If \(p(z)=0\), it requires \(Q_s(z)=0\); it
does not require deletion of the stage and we
never divide by \(p(z)\). Eliminating just this
product from the original zero-mark equation
in (1) gives
\[
                        Q_s(s)=-p(s)/K_5'(s).
\]
The reason is that the live sum in
\(\delta_jU_s\) can use the difference of the
reciprocals \(1/(c_i-s)-1/(z-s)\), which cancels
the extra \((c_i-z)\); the resulting cardinal
identity is \(\delta_jU_s=-Q_s(s)/N_8(s)\).
Combining with (2) and the actual scalar rule
gives \(\int\ell_s Q_s=0\).

It remains to recover the highest moment that
was lost in eliminating the dead term.
The twelve scalar sites (the live raw sites and
the five old evaluation sites) have their
ordinary **cardinal** weights: they integrate
through degree eleven, which uniquely determines
all twelve masses, including a possible zero
old mass. Thus on the live raw nodes \(G_7\)
is the genuine numerator
\(\int K_5(X)N_7(X)/(X-c_i)\,dX\).
Construct the exact polynomial
\[
 \Phi(Y)\coloneqq
 \int_0^1 K_5(X)
       \frac{Q_s(Y)N_7(X)-Q_s(X)N_7(Y)}{X-Y}\,dX .
\]
The divided polynomial has degree at most six
in \(Y\). At each live raw site it has the value
\(G_7(c_i)Q_s(c_i)\), so it equals \(pP_s\)
by interpolation. In coefficient degree \(3+j\),
the terms with \(Q_s(X)\) of degree above the
selected \(N_7\) monomial contribute nothing:
their \(Y\) degree is at most \(2+j\).
The other terms give
\[
 [Y^{3+j}]\Phi=
     \sum_{d=0}^{3-j}[X^{4+j+d}]N_7\,
                                      \int K_5 Q_s X^d .
\]
The earlier moments already vanish. Since \(N_7\)
is monic, the only remaining term is
\(\int K_5 Q_s X^{3-j}\).
But \(\deg pP_s\le2+j\), so this moment is zero.
Thus
\[
 Q_s\ \perp\ K_5P_{3-j},\qquad Q_s\perp\ell_s,
 \qquad \text{hence } Q_s\perp (K_5/(X-s))P_{4-j}.
\]
This is the formerly lost moment. The true degree and the
actual dead-coordinate transport are both used.

## 3. First and marked scale contradictions

If \(P_s=0\), then \(b_s=0\). Its difference
equation forces \(\delta_{j,z}U_{z,s}=0\), regardless
of \(U_{z,s}\); its zero-mark equation then gives
\(p(s)=0\). Consequently a nonzero first deviation
cannot have both \(P_s=0\), since its \(p\) is affine.
A nonzero \(P_s\) gives the exact same two first
degree-twelve moment determinants as in the pinned
resultant proof. The two determinants cannot
vanish at the same head scale. Therefore
\(\delta_0=0\). Since the terminal weight is live
after the separate terminal-dead dispatch, its
strict zero outgoing column now gives
\(c_{\rm terminal}=1\).

Take the **latest live nonterminal** raw donor
\(i\), which exists because seven raw weights
are live. Its clock is not 1 by distinctness.
Every later raw receiver except the terminal is
ordinary dead, and the terminal has reflected
clock zero. Thus the actual marked read on that
donor is zero, whereas
\(\lambda_iT_i^2/2\ne0\). This proves
\(\delta_1\ne0\), even when the penultimate
physical stage is the dead one. Its polynomial
\(p\in P_2\) vanishes at the actual terminal 1.
Both \(P_s\) cannot be zero, since this would add
the two distinct off-raw roots \(a,b\).

For each nonzero \(P_s\) the recovered relation
above gives \(Q_s\in P_4\) orthogonal to
\((K_5/(X-s))P_3\), with \(Q_s(1)=0\) by the
live terminal label. Hence its marked moment
determinant vanishes. If \(P_r=0\) at the other
bad site, \(p(r)=b_r=0\) was already earned on
the actual reads. For the same nonzero \(Q_s\)
let \(H\in P_6\) interpolate
\[
 \lambda_i\bigl(K_5/(X-r)\bigr)(c_i)
                         N_7'(c_i) Q_s(c_i)
\]
on the live raw nodes. Independently
\[
              (X-r)H-[X^6]H\,N_7=pP_s
\]
by leading division and equality at each live
node. Evaluating **at \(r\)** gives \([X^6]H=0\)
because \(p(r)=0\) and \(N_7(r)\ne0\).
The true scalar rule with \(b_r=0\) identifies
this leading coefficient with
\(\int (K_5/(X-r))Q_s\).
Together with the recovered \(K_5P_2\) moments,
this forces the missing marked determinant zero
as well. Thus both marked determinants are zero,
contrary to their pinned nonzero resultant.
This proves the one-dead case.

## Replay

The [distinct-live proof packet](../erk12-f11-five-eval-distinct-live-order12-veto)
contains the exact rooted prerequisites and twelve
head-scale resultant replays. This packet pins it
and independently replays the integrated Bezout
coefficient identity, dead transport (also at a
zero transported value), and the actual inactive
site evaluation.

Use Python 3 and SymPy, setting RK_RESEARCH_DIR
for an out-of-tree replay:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

This is a written exact scoped proof, not a Lean
statement or a general real stage-count bound.
