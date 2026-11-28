# One unscored physical copy in an ordinary repeated F13 clock group

The [pure five-opening decoder](../erk10-five-opening-nonsplit-kernel/README.md)
has no ten-high \(\mathbb F_{13}\) continuation with six
distinct nonzero high clocks, the unique endpoint first
in reverse, and exactly one score-zero high row, situated
at a repeated ordinary clock. All its related copies
and all other high scores are nonzero. The complete
scope includes repeated ordinary groups of size 2, 3,
4 or 5. No result here applies to other architectures,
arbitrary numbers of zero scores, high forward-zero
clocks, or an unrestricted stage lower bound.

## True weight-zero coordinates

Use \(y=1-x\), \(K=B^T\) in actual reverse order, and
the reference diagonal \(S\) with \(s_i=w_i\) at
each live row and **\(s_g=1\)** at the score-zero row.
The normalized actual operator is \(L=S^{-1}KS\);
its nominal vector is \(\boldsymbol\omega=S^{-1}
\boldsymbol w\). Thus every nominal input at the
unscored copy is zero, but its normalized defect
coordinates are its **raw** values, possibly nonzero.
A live score split at that clock must pay all pooled
defect equations with its raw ghost contribution.
For a pair, for example, \(w_{\rm live}q_{\rm live}
+q_g=0\), not merely \(w_{\rm live}q_{\rm live}=0\).
No operation divides by \(w_g=0\).

The unique six-label scalar support from the
[anchored scalar census](../erk10-fifteen-f13-clustered-six-high/README.md)
has all group masses nonzero. The endpoint is live.
The first endpoint's actual positive defects vanish
and the five positive grade-four tests kill all five
ordinary aggregates. Thus \(D_2,D_3,D_4\) are pure.
The [paid plateau theorem](../erk10-five-opening-plateau-endpoint/README.md)
gives \(K\boldsymbol w=Y\boldsymbol w\) and rank cap
three on \(D_4\); silent invariant plateaus are impossible.
At the first live ordinary row
\(\boldsymbol u=K(Y\boldsymbol w)-Y^2\boldsymbol w/2\)
is nonzero, including when an earlier physical ordinary
row is unscored. Therefore
\(D_2=\langle\boldsymbol u\rangle\),
\(\dim D_3=2,\dim D_4=3\). A supported grade-two
label must physically repeat, as every \(s_i\) is nonzero.

## Genuine first anchor at a zero-score row

Let \(a\) be the first live ordinary label, with
\(q_a=-a^2/2\). Before the second anchor the scored
ordinary rows all have the same \(a,q_a\) while the
unscored copy, if earlier and not itself the anchor,
is low-observer blind: its q/v/grade-four ratios are 0.
This follows directly from the exact zero
\(L\boldsymbol q\) read, which kills the total tap
onto the earlier \(a\)-donors; an earlier unscored input
has no nonzero grade source. A new scored label without
the required \(q\) or \(v\) read would then fail its
positive nominal \(y^2/2\).

For one active label, \(\boldsymbol v=K\boldsymbol u\)
is the second grade-three direction by the earlier
[contact argument](../erk10-fifteen-f13-clustered-one-active/README.md).
If it were zero, the first candidate nonzero new
primitive deviation would be forced to zero by
the same sole-donor calculation, including at an
unscored row. If \(b\) is its first nonzero ordinate,
the actual \(a\)-tap has total
\((\omega_b b^2/2+q_b)/a\).
In particular the score-zero copy can be this first \(v\)
row only when \(b=a\) and \(q_b\ne0\). In that case
\(v_b=-a q_b/2\), with no nominal \(b^2/2\) contribution.
The corrected grade-three and grade-four ratios at the
new direction remain \(-2/3\) and \(-a\), respectively,
by the cleared equalities \(3G'=-2v_b\) and
\(2J'=-2a v_b\). The general calibrated constants are
\(\beta=-2+4b/(3a)\), \(\zeta=b^2/a-2a\).
Choose the new \(\boldsymbol r\) line to vanish at the
two anchors, with its projective coordinates obtained
from the first actual corrected nonzero read.

For two or more active labels, the true grade-three
space is \(\langle\boldsymbol u,Y\boldsymbol u\rangle\).
Let \(b\) be the first distinctly supported second
ordinate (not necessarily scored) and \(q_b\ne0\).
Writing \(T=\omega_b b^2/2+q_b\), the first \(b\) row
pays the affine multiplier anchors
\[
 G_b=(aT-\omega_b b^3/3)/q_b,\qquad
 H_b=-aT/(2q_b),
\]
and the two grade-four anchors
\(J_b=(a^2T-\omega_b b^4/4)/q_b,\ N_b=aH_b\).
If the first \(b\) row is unscored these become
\(a,-a/2,a^2,-a^2/2\), respectively. This genuine
unscored second active orientation is included.

For **two** supported labels, the residuals of the two
grade-four reads after subtracting those active parts give
one pure line \(\boldsymbol r\); it is zero on an active
pair because the first anchor is zero and so is its pooled
value. On active triples/fourfolds or inactive ordinary
repeats, later \(r\) is allowed as a separate variable.
For **three or four** supports, \(D_4\) instead has actual
basis \(\boldsymbol u,Y\boldsymbol u,Y^2\boldsymbol u\).
After the first two anchors the next distinct nonzero
\(q\) calibrates the two quadratic grade-four polynomials
using the true affine row solutions. There is no assumption
that the first new physical shape must be a scored row
or that any later unscored ratio equals its companion.
Before the third anchor, any row with \(q=0\) can still
pay its ordinary reads without fixing a quadratic coefficient.

## Exact contact and rank screens

At every step all actual predecessor columns include
\(\omega,y\omega,y^2\omega,y^3\omega\) and either \(q,v\)
or \(q,yq\), depending on the case. The output \(\omega\)
factors at the unscored copy are zero while any \(q,v,r\)
terms remain in the actual equations. In normalized
coordinates the two grade-five reads are
\[
  L(Y^4\boldsymbol\omega)-Y^5\boldsymbol\omega/5,\qquad
  L\boldsymbol r .
\]
The raw output test multiplies by \(s_i\), **not** \(w_i\).
Its value at the zero-score row need not be suppressed.
Each raw normalized-and-reweighted read has pooled
multipliers proportional to the true five-ordinary-label
cofactor. For every completed group the solver intersects
both attainable contact coefficients with the same live
weight split and with the full affine space of actual
strict row solutions. No extra restriction is placed
on an open group. The separate
[five-visible Lean proof](../erk10-fifteen-f13-multiple-live-forward-zero-six-nonzero/README.md)
verifies that cofactor span.

An optional paid blind-row screen is safe: if all D4
coordinates at the unscored stage are zero, its coordinate
vector annihilates the eight-dimensional space of five
nominal and three grade-four observers. If at least two
distinct clocks remain after it in reverse, the two
standard forward residual witnesses are independent on
the other rows. They span that two-dimensional annihilator,
so its additional coordinate vector is impossible.
This argument uses actual forward rows, not removal
of the unscored stage. Either screened or unscreened
finite runs support the corresponding negative cuts.

At a first clean ordinary singleton \(c\), if all earlier
positive ordinary scalar inputs are at one label \(a\),
the exact \(y,y^2,y^3\) reads give \(c=3a/2\) and
\(c^2=2a^2\), impossible. This excludes the size-five
group with only one repeated label. With two earlier
labels \(a,b\), their nominal scalar identity
\(y^3=(a+b)y^2-aby\) gives
\[
                  3c^2-4(a+b)c+6ab=0 .
\]
For the five visible ordinary residues this leaves exactly
the triples \((3,7,10),(4,10,11),(7,11,3)\) with \(a<b\).
The filter applies when the multiplicities are a fourfold
plus a pair. It retains true readout and weight freedoms
in all surviving triples.

The optional forward builder would jointly solve grade
five and the actual cubic port using \(S\), not the
singular weight diagonal: the reference coefficient
at the unscored row is 1 and its clock is nonzero.
It then reconstructs the full physical tableau and
checks all 1,205 rooted conditions and next failure.
No complete prefix is found.

## Exact result, independent of numerical tolerances

One and three supported labels stop at row six or
earlier. Two stop by row five. Four reach at most
row seven. All ordinary repeated multiplicities
are accounted for, and no actual finite-field
tableau, hence no integral 13-adic lift, resulted.

Put the preceding zero-score-singleton and seven-label
packets on PYTHONPATH:

    export PYTHONPATH=../erk10-fifteen-f13-zero-score-singleton:../erk10-fifteen-f13-seven-and-endpoints
    RK_BLIND_PRUNE=0 python3 -B zr_one.py 2 3
    RK_BLIND_PRUNE=1 python3 -B zr_one.py 4 5
    # Optional independent run without either one-active pruning criterion:
    RK_BLIND_PRUNE=0 RK_CUBIC_PRUNE=0 python3 -B zr_one.py
    RK_BLIND_PRUNE=0 python3 -B zr_two.py
    RK_BLIND_PRUNE=0 python3 -B zr_multi.py
    lean --threads=1 ERK10ZeroScoreObserverScalars.lean
    sha256sum -c sources.sha256

The portable Lean source verifies the undivided score-zero
anchor and pool formulas and the exact three first-clean
singleton triples. The chart reduction and finite
chronological census remain mathematical and computational.
