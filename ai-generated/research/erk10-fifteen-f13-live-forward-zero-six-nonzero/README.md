# One live-score forward-zero high row, with six other high labels

The [pure five-opening order-ten chart](../erk10-five-opening-nonsplit-kernel/README.md)
has no ten-high continuation over \(\mathbb F_{13}\) with
exactly one high forward clock \(x=0\), exactly six distinct
nonzero high clocks, all ten high scores live, and a unique
first reverse endpoint. The nonzero high block has one endpoint and five distinct
ordinary labels, with **three** extra physical rows among
these five labels. The actual \(x=0\) high row is physically
separate from the opening origin and is allowed anywhere.
This is not the true zero-score singleton case and is not
an unrestricted stage bound.

## The hidden row is a genuine donor

Use \(y=1-x\), hence the hidden zero-forward-clock row has
\(y=1\). It has unrestricted nonzero physical score. The
degree-nine scalar rule uses the
[unique six-nonzero-label support](../erk10-fifteen-f13-clustered-six-high/README.md),
since the new row has the same forward clock as the already
present opening origin. The scalar combined mass at \(x=0\)
is fixed by quadrature, but its high score \(w_h\) is free:
subtract it from that combined mass to determine the opening
origin's score.

The [paid plateau theorem](../erk10-five-opening-plateau-endpoint/README.md)
gives \(K\mathbf w=Y\mathbf w\), the three-dimensional
grade-four cap, and the no-silent-plateau endgame. Its first
two distinct nonzero forward-clock witnesses still work when
a zero forward clock occurs, because that clock has zero
inputs \(X,\ldots,X^4\). Since every score is live, use the
true normalized \(L=\operatorname{diag}(\mathbf w)^{-1}
K\operatorname{diag}(\mathbf w)\).
The hidden high row contributes all four scalar input columns
\(1,y,y^2,y^3\) with value 1; it is not removed from the
actual strict row solve. Its defect coordinates are not
forced zero by the weighted positive tests.

At the first physical endpoint all positive defects are
zero. Through grade four the five ordinary **nonzero**
forward-clock pools all have zero defect aggregate by the
five positive probes. The extra \(x=0\) row is entirely
unseen by these positive output probes, but may act as a
nonzero donor. Thus D3 is silent and D4 is silent, where
silence is exact zero aggregate only on the nonzero forward
groups. The paid cap and no-silent-plateau argument give
\[
 D_2=\langle\mathbf u\rangle,\qquad
 \dim D_3=2,\qquad \dim D_4=3 .
\]
The genuine grade-two vector is nonzero by triangular
inversion on \(K-Y/2\) off the first endpoint.

## Exact local continuations, all hidden placements

The [seven-site true row decoders](../erk10-fifteen-f13-seven-and-endpoints/README.md)
are used with the **pure visible** grade-four line. The
hidden row is permitted independent \(u,v,r\) when the
short-word identities allow them; no vanishing pool
equations are enforced there. Every other singleton
must have zero defects by the paid probes. The initial
\(a\) denotes the first ordinary reverse ordinate,
including the possibility \(a=1\).

* **One active grade-two label:** use \(\mathbf v=K\mathbf u\)
  and its first nonzero coordinate at \(b\). The old anchor
  formulas are genuine even if \(a=1\) or \(b=1\), since the
  hidden row has a live physical score and positive \(y\).
  If \(a=1\), a single physical \(a\) occurs before \(b\);
  if \(b=1\ne a\), its first nonzero \(v\) need never
  cancel at a second copy. With both anchors visible,
  the balance guards on each visible pool are unchanged.
  A later hidden row retains all admissible \(v,r\).
* **Two active labels:** use \(D_3=\langle\mathbf u,Y\mathbf u\rangle\).
  Before the first distinct active \(b\), every nonendpoint
  row is at \(a\) with the same actual \(q_a=-a^2/2\).
  Both anchors may be hidden or visible as allowed by
  their physical multiplicities; at most one is hidden.
  The new grade-four residual uses both actual primitive
  directions. A later inactive hidden singleton may
  carry a genuine \(r\); visible singletons and the second
  copy of a pure active visible pair retain the paid zero
  constraints.
* **Three or four active labels:** \(D_4\) is spanned by
  \(\mathbf u,Y\mathbf u,Y^2\mathbf u\).
  The first three distinct ordinary shapes are active.
  An early repeat before the third keeps its initial
  ratio by the first-two-read argument. This can occur on
  a visible triple, not a visible pair of nonzero mass;
  the one hidden row cannot repeat. There are at most
  three visible repeat slots, so one visible triple is
  the only possible early repeated shape in this case.
  The two quadratic grade-four multipliers are paid from
  the third genuine active read. Four active labels
  necessarily include the hidden row.

The script ranges over all multiplicities of the three
extra physical slots and all legal chronological positions
of \(y=1\), not a fixed mesh of stages with zero defect.

## Two actual grade-five contacts

For one and for three/four active labels use a second
necessary prefix filter, not just rank in the low inputs:
the actual normalized reads
\[
 LY^4\mathbf 1-Y^5\mathbf 1/5,\qquad L\mathbf r .
\]
Here \(\mathbf r\) in the second term is in normalized
coordinates; it is the new line for one active label and
\(Y^2\boldsymbol q\) for three/four. Reweight by the actual
scores. The first endpoint's values are zero by strict
causality, the hidden coordinate drops out of the **output
probes only** because \(x=0\), and on the five ordinary
visible labels the four positive tests give one common
cofactor direction for each contact. Their ratios to
\(\gamma_y=[(1-y)\prod_{z\ne y}(y-z)]^{-1}\) must therefore
be two common field scalars. The exact mask retains every
possible pair at a completed visible pool. It uses the
entire affine readout space, and does not count the hidden
row as zero in the actual predecessor dots. Earlier
open pools are simply not tested yet.

For completeness there is a terminal builder which would
jointly solve the two grade-five contacts and the literal
forward cubic gate. Both systems leave \(w_h\) free after
normalization: its output coefficient in each positive
test is zero, and \(P(0)=JP(0)=0\) in the forward cubic.
The finite checking code nevertheless reconstructs the
full weighted block and opening origin coefficient for
each possible live \(w_h\) before the independent rooted
test. No candidate reaches those conditions in the final
exact replay.

## Replay and result

The one-active and three-active replays fail before row 7,
two-active before row 6, and four-active before row 8.
In particular an independent initial one-active check
with all \(\mathbf u\) at the hidden row produced
95,832 complete short rows without grade-five tests, but
none survived the actual contacts. Thus the physical
grade-five condition really matters here.

Use the seven-label exact modules and the separate
ghost-core literal reconstruction on PYTHONPATH:

    export PYTHONPATH=../erk10-fifteen-f13-zero-score-singleton:../erk10-fifteen-f13-seven-and-endpoints
    python3 -B hidden_one_contact.py
    python3 -B hidden_two.py
    python3 -B hidden_multi_contact.py
    sha256sum -c sources.sha256

The applicable scalar support has portable native Lean
receipts in the earlier six-site packet. The actual profile
and chronological proof here is mathematical, with exact
finite replay. It does not furnish a 13-adic upper bound.

The three deployed-directory replays were independently checked against the frozen outputs.
