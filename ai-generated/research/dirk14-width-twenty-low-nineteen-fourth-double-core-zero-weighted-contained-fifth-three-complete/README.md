# A weighted contained zero line at fifth rank three cannot support three or more raws

**Scoped theorem.** No original real ordinary lower triangular
twenty-stage Runge–Kutta tableau has order fourteen, genuine ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})
           =(12,14,15,16,18,19,20),\qquad f_5=3,
\]
maximal clock-invariant \(\dim U=3\) in \(M_4\), and a
one-dimensional reflected-zero component \(U_0\subset K=M_3\)
whose physical support \(I\) has cardinality at least three
and whose removed pivot \(p\) has **nonzero original weight**
\(b_p\). Here grade is rooted size minus one and
\(M_j=\operatorname{Ann}E_{13-j}\).
In particular all timing arrangements of the weighted
three-raw support are excluded, including the previously
open arrangements where the second head is dead.
The higher-support argument is separate below. An unweighted
pivot, tilted line and wider rank tuple are not concluded here.

Use the actual earliest reflected projection \(\pi,E,Q\) along
\(U\), \(\beta=\pi v,\ h=\pi\xi,\ \xi=Eh\). Let \(u\) generate
the line \(U_0\) and \(\alpha_i=u_i/u_p\). Reflect physical vectors
back to forward coordinates when using \(A,b,C\). There is exactly
one omitted support coordinate, \(p\), and \(\pi\)'s true
selector at retained \(i\in I\setminus\{p\}\) is
\(m_i=e_i-\alpha_i e_p\). The sum of these physical selectors is
\(\mathbf1_I\), since \(u\) kills the unit. In particular
\[
                     B:=\sum_{i\in I} b_i
                         =\sum_{i\in I\setminus\{p\}}\beta_i,\qquad
                     b^{\mathsf T}m_i=\beta_i .
\tag{1}
\]
By the first-retained-zero theorem used in the
[Lobatto ingress, §1](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-three-raw-weighted-head-live-lobatto/README.md#1-what-is-earned-in-the-original-clock-and-grade-spaces),
the actual first scalar-live retained zero \(o\) occurs in \(I\)
strictly before the fifth proper retained witness,
with \(\beta_o\ne0\).
The three timing reads in the
[original pure-source calculation, §1](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-in-third-fifth-four-complete/README.md#1-an-actual-physical-pair-and-its-original-pure-column)
give \(h_o=0\), actual \(A_{oo}=0\) and \(Am_o\in F_6\).
These timing reads depend on the band's true ranks, \(o\)'s first
retained weight and the single earlier reflected pivot in this
row selector; they do not depend on the number of other retained
rows of the line, their head values, or the individual pivot
weight. In particular the original tap-sum and head-advance
tests are at \(o\) only, including all omitted inputs. We do not
use that source's \(f_5=4\) pair-trace consequence.
The genuine mark \(m_o\in E_7\) follows from \(h_o=0\)
because \(m_o\) kills all of \(M_6=U+\xi\mathcal P_2(Y)\).

The
[actual \(E_5\)-constancy proof](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-four-raw-early-fifth-three-complete/README.md#1-the-true-fifth-trace-on-the-full-supported-set-is-constant)
applies to any support of this line. Its calculation
\(u\odot E_4\subset M_6\) and the head test at three other
distinct labels make \(E_4\) constant on \(I\), and the true
\(F_5=F_4+CF_4\) makes \(E_5\) constant there. The shared
forward unit steps in the Lobatto ingress give
\(S_5=F_5+CF_5\) of rank four and \(F_6=S_5+\mathbb R w\).
Thus \(E_6\) restricted to \(I\) is constant plus at most one
direction, and its trace is exactly the \(E_7=E_6+CE_6\) trace
on this clock. As \(|I|\ge3\), the actual \(m_o\) is not
constant (one at \(o\), zero at any other retained peer).
Consequently the trace is precisely
\(\operatorname{span}(1_I,m_o|_I)\).

## 1. The remaining weighted triple: both selectors are real marks

If \(|I|=3\), write \(k\) for the only retained peer other
than \(o\). The [live-peer weighted triple theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-three-raw-weighted-head-live-complete/README.md)
already excludes \(h_k\ne0\). If \(h_k=0\), then \(m_k\in E_7\)
by the same actual grade-six annihilator test as at \(o\);
no relation between the timing positions is needed for this
second implication. For \(i=o,k\) the scalar model of \(m_i\)
in \(E_7\) is \(56\beta_i G\), \(G=xL'_7/56\).
The literal forward zero anchors it, its moments against
\((1-x)\mathcal P_5\) vanish by clock-one support, and the
positive \(x(1-x)\) Gram leaves just \(G\). Its normalization
uses the physical zeroth moment \(\beta_i\) and
\(\int_0^1G=1/56\). The grade \(7+6\) product and
\(F_7=F_6+CF_6\) show that a clock-one \(E_7\) mark
kills the actual weighted product with any \(F_7\) profile:
on its support multiplying the second factor by \(C\)
does not change the pairing. Thus the physical Gram is
\[
            b^{\mathsf T}(m_i\odot m_j)=56\beta_i\beta_j
                   \qquad(i,j=o,k).
\tag{2}
\]
The sum of the two marks is \(\mathbf1_I\). Applying (2)
to \(m_o\) and that sum gives \(\beta_o=56\beta_o B\),
hence \(B=1/56\). Its off-diagonal entry is the actual
\(\alpha_o\alpha_k b_p\ne0\), since the marks overlap
only at the pivot. Hence \(\beta_k\ne0\).
This also pays
\(b^{\mathsf T}m_o^{\odot2}=\beta_o^2/B\).
It is all the extra ingress needed for the genuine weighted
fold in §3. No \(Am_k\), timing bound at \(k\), or
nonzero head there is used by that fold.

## 2. At least four supported raws: a head must live, then all peers have weight

For \(|I|\ge4\), if every retained supporting head is zero,
all their true selectors are marked \(E_7\) columns.
There are at least three of them, forbidden by the
[independent three-mark cap, §2](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-four-raw-early-fifth-three-complete/README.md#2-a-true-clock-exit-cap-prohibits-three-such-marks).
This invokes its abstract mark cap, not an all-early placement.

Otherwise at least one retained peer has \(h_i\ne0\).
The
[pure ordinary mark argument, §2](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-three-raw-weighted-head-live-lobatto/README.md#2-the-genuine-seventh-exit-forces-every-pure-ordinary-mark-into-u)
applies to the current support with no change of its dimension
counts. Explicitly, \(F_4\) is constant on \(I\) and the
marked \(m_o\) with \(\beta_o\ne0\) makes that value zero.
The physical product \(b\odot F_4\subset M_4\) thus projects
to zero at the live peer; \(\pi M_4=\mathbb Rh\) makes
\(b\odot F_4\subset U\). It follows that
\(b\odot(S_5+CS_5)\subset U\). This pure space \(S_5+CS_5\)
has rank five (an invariant rank-four subspace of \(F_6\)
is impossible). A true difference of two \(I\)-rows reading
\(w\) nontrivially kills \(S_5+CS_5\) and so has exactly this
kernel in rank-six \(F_7\). It kills \((C-I)w\).
Hence \(\pi(b\odot w)=hP(X)\), \(\deg P\le2\), has
\(XhP(X)=0\) and must vanish at the three or more proper head
labels by the original band. This gives \(b\odot F_7\subset U\)
by the genuine clock advance; it used just one live peer, not
the absence of other support peers.

The same grade-seven scalar model \(56\beta_o G\) of the
original \(m_o\), multiplied by the ordinary weights in this
genuine pure identity, yields
\[
              \pi(b\odot m_o)=56\beta_o\beta G(1-X).
\tag{3}
\]
At each **other** retained support raw \(i\in I\setminus\{o,p\}\),
its physical left coordinate is exactly
\(\alpha_o\alpha_i b_p\ne0\).
Therefore **every** retained support peer has \(\beta_i\ne0\),
not just the one used to pay the pure band at the start.
At retained reflected zeros outside \(I\), (3) forces
\(\beta_i=0\) by original locality. The sum of (3) at the
zero clock is \(\beta_o=56\beta_o B\), since the omitted
local vector has zero sum and (1) holds on the entire actual
support \(I\). The \(o\)-coordinate is the original
\(b^{\mathsf T}m_o^{\odot2}=56\beta_o^2=\beta_o^2/B\).
Thus the same fold ingress is paid, without needing any
claim about the other clocks in the resulting Lobatto rule.

## 3. A single same-clock anchor suffices in the actual fold

In either new branch \(B=1/56,\ \beta_o\ne0\), every other
retained peer has nonzero \(\beta_i\), and the normalized
physical weighted average is multiplicative on the actual
\(\operatorname{span}(1_I,m_o|_I)\): check its first and
square moments just as in the
[detailed fold, §1](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-three-raw-weighted-head-live-complete/README.md#1-the-actual-two-dimensional-seventh-trace-and-its-weighted-square).
Firstness of \(o\) in reflected order puts **all** other
retained support peers strictly before \(o\) forward.
The removed pivot \(p\) is strictly after them and \(o\)
forward. Choose any one of those earlier peers \(k\) as
the actual same-clock anchor; no assumption on its head
is imposed here. Then \(\eta=e_o-e_k\) annihilates the
original \(E_4\) and \(\eta^{\mathsf T}m_o=1\).
Use exactly the
[real causal pure update and two-direction rank recovery, §2](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-three-raw-weighted-head-live-complete/README.md#2-kill-the-actual-marked-direction-by-a-causal-pure-update)
with the above paid \(Am_o\in F_6\) and \(A_{oo}=0\).
It kills \(A'm_o\) and retains all true ranks and the actual
\(b^{\mathsf T}A'=b^{\mathsf T}(I-C)\).
Neither the source nor its rank recovery spends any
chronology of a second pure column.

Use the
[same-clock similarity and terminal move, §§3–4](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-three-raw-weighted-head-live-complete/README.md#3-average-and-move-a-real-clock-one-sink)
with the following only change for a bigger support:
set \(y_o=B^{-1}\sum_{i\in I}b_i x_i\) over the full support.
The unique synthetic coordinate is still
\(y_p=x_p+\alpha_o(x_o-x_k)\), and every other coordinate
(including all additional peers) is retained literally.
The change remains invertible by the \(\beta_o/B\)
coefficient after solving for \(x_p\), and the new output
has weight \(B\) at \(y_o\) and zero at every other support
row, including all unchanged peers. The scaled physical
mark \((B/\beta_o)m_o\) still maps to \(e_o\), so the
entire \(y_o\)-column is zero. Before \(p\), original
triangularity and \(A'm_o=0\) prevent reading either
\(x_p\) or \(x_o\); the other coordinates are genuinely
unchanged, so no earlier row starts reading a future
synthetic direction. The new \(y_p\) uses rows only through
\(p\), as its single same-clock anchor is strictly earlier.
Thus \(y_o\) can move to real terminal.

The detailed fold's grade argument is now identical with
more unchanged rows: at most one varying factor through
eleven makes every transformed row intertwine all those
products, and at grades twelve or thirteen the only possible
two varying factors lie in the paid two-dimensional seventh
trace. Its physical weighted average intertwines by the
earned square. The sole direct discrepancy is at zero-weight
\(y_p\), and its only possible final advance has zero output
by true old \(D_1\) on the clock-one pullback.
The terminal mark, conjugacy of \(M_4\) and the clock,
and full-twelfth recovery are all exactly as in the detailed
fold. Thus the same actual marked fifth-three contradiction
finishes both scopes. No further finite-role screen,
unweighted-pivot conclusion, or global stage-count change
is asserted.
