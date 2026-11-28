# A clustered characteristic-13 six-site obstruction for the pure five-opening chart

**Scope.** Over \(\mathbb F_{13}\), take ten high stages
satisfying the order-ten [actual short-word
budget](../erk10-five-opening-nonsplit-kernel/README.md). Impose
that all ten high scores are nonzero, all their forward clocks
are nonzero, exactly six distinct high clocks occur, and the
first reverse row is the **unique** endpoint \(x=1\). If the
actual grade-two vector \(\mathbf{u}\) is supported at three
or more distinct clock labels, this configuration is impossible.
In particular these are necessary residue exclusions for an
integral 13-adic tableau in the same chart whose reduction
retains these guards. No claim is made for ≤2 supported labels,
zero weights, high zero clocks, a repeated endpoint, residue
extensions, or a different stage architecture.

## Literal defect ledger and the normalized six equations

Use \(y=1-x\) and \(Y=\operatorname{diag}(\mathbf{y})\) in
reverse causal indexing, with \(K=B^T\) there.
The verified [paid plateau theorem](../erk10-five-opening-plateau-endpoint/README.md)
gives \(K\mathbf{w}=Y\mathbf{w}\) and
\(\dim D_4\le3\), for the spaces \(D_j\) of actual short-word
defects. Every grade \(j\) defect pairs to zero with forward
powers \(x^k\) for \(1\le k\le9-j\). At the first reverse row
all defects are zero: \(K\) is strictly lower, \(y=0\), and
every nonempty nominal word on 1 is a scalar multiple of a
positive power of \(y\). The other five distinct sites are
nonzero forward clocks. Hence \(D_4\) and all earlier grades
have zero aggregate on every site using five positive moments.

The scalar quadrature is supported on these six nonzero clocks
and the old origin. The hull of any such seven-site quadrature
annihilates the first three moments; conversely this condition
and cardinal masses imply degree-nine exactness by polynomial
division. All choices among the eleven nonendpoint, nonorigin
residues give the unique support and mass vectors
\[
    (0,1,3,4,7,10,11),\qquad (3,3,7,8,4,8,7).
\]
There is no support on only five nonzero sites with endpoint 1.
The same support and masses occur in the reverse \(y\) variable
by the exact reflection \(y=1-x\).

Put \(\mathbf{u}=K(Y\mathbf{w})-Y^2\mathbf{w}/2\).
When it has support at ≥3 labels,
\(\mathbf{u},Y\mathbf{u},Y^2\mathbf{u}\) are
independent by the usual Vandermonde test on their support.
So they span \(D_4\).
\(D_3\) has dimension two, not three: in the latter case
\(D_3=D_4\) would be \(K,Y\)-invariant and silent, contrary to
the verified paid plateau proof. Since it contains
\(\mathbf{u},Y\mathbf{u}\), those span \(D_3\).

At physical row \(i\) write \(q_i=u_i/w_i\), and normalize the
strict primitive \(L=\operatorname{diag}(\mathbf{w})^{-1}
 K\operatorname{diag}(\mathbf{w})\). The scalar polynomials
\(G,H\) below are affine and \(J,N\) quadratic:
\[
\begin{split}
 K Y^2\mathbf{w}-Y^3\mathbf{w}/3&=G(Y)\mathbf{u},\qquad
 K\mathbf{u}=H(Y)\mathbf{u},\\
 K Y^3\mathbf{w}-Y^4\mathbf{w}/4&=J(Y)\mathbf{u},\qquad
 KY\mathbf{u}=N(Y)\mathbf{u} .
\end{split}
\]
For each new \(y,q\) the six real predecessor input numbers
are \(1,y,y^2,y^3,q,yq\); that row must have reads
\[
       (y,\quad y^2/2+q,\quad y^3/3+G(y)q,\quad
        y^4/4+J(y)q,\quad H(y)q,\quad N(y)q).
\]
Choosing one affine solution plus a nullspace basis loses
no possible strict row.

## The first three new shapes are forced

Throughout this argument a repeated physical row with the same
\((y,q)\) as an earlier one can be omitted **for these six
local inputs** by adding its later tap to that earlier column.
This is not a claim that actual RK rows are identical or can
be removed from the entire tableau.

After the endpoint the first interior ordinate \(a\) has
\(q_a=-a^2/2\), \(G(a)=2a/3\), \(H(a)=N(a)=0\),
\(J(a)=a^2/2\). The next new shape must be another label \(b\)
with \(q_b\ne0\): \(H(a)=0\) forces a repeated \(a\) to
have the same ratio, and \(q_b=0\) would force the tap on
the first nonendpoint to be zero by \(L\mathbf{q}\),
contrary to the exact \(b^2/2\). Write \(H(y)=k(y-a)\).
Then the only positive-ordinate tap into the first \(b\)
gives
\[
 q_b=-ab^2/[2(a+2k(b-a))],
\]
with nonzero denominator, and determines \(G(b),J(b),N(b)\)
from the displayed six equations. In particular
\(N(b)=aH(b)\).

If the third new shape were at \(a\), the two \(q,yq\)
reads force zero taps to both distinct nonzero active
donors; its \(q\) is again \(q_a\). If it were at \(b\),
subtracting \(a\) times the \(q\)-read from the \(yq\)-read
first forces zero tap to \(b\); the fixed \(q_b\) solve is
then the same. A new label with \(q=0\) forces both active
taps to be zero in those same two reads, also impossible.
Thus the third is an active distinct ordinate \(c\). For
fixed \(a,b,c,k\), the two taps and unknown \(q_c\) are
solved by the \(y,y^2,q\) reads; the constant read can
always be adjusted at the endpoint. The \(y^3,yq\) reads
then specify \(J(c),N(c)\). The three pairs of interpolation
values give the quadratic polynomials exactly. The script
enumerates every first triple order and every residue \(k\),
including the affine solution cases.

## Multiplicities and the two actual grade-five contacts

With six labels and ten rows there are four repetitions.
Each supported grade-two label needs at least two rows
because its aggregate is zero and score is live.
Thus ≥3 supported labels allows only four ordinary pairs
(with 3 or 4 active) or a triple and two pairs (all active).
The endpoint is unique by hypothesis. At an active pair the
ratios must be nonzero and distinct: if both ratios were
equal, zero aggregate and nonzero total mass would make
them both zero.

The independent necessary grade-five readout pair is
\[
   LY^4\boldsymbol 1-Y^5\boldsymbol1/5,\qquad
   LY^2\mathbf{q} .
\]
Its weighted version is in \(D_5\), hence each coordinate
annihilates forward degrees 1 through 4.
Both observables are zero on the first reverse endpoint.
So on the five interior ordinates their pooled vector must
be proportional to the barycentric cofactor
\[
       \gamma_y=\frac{1}{(1-y)\prod_{z\ne y}(y-z)} .
\]
For each completed pool divide its weighted affine
readouts by \(\gamma_y\), and intersect the possible pairs
of global proportionality constants in
\(\mathbb F_{13}^2\). This uses all admissible nonzero
physical scores: a pair split is uniquely determined by
the pooled mass and opposite ratios when active, arbitrary
when dormant; the triple split is enumerated under the
true pooled mass and zero-grade-two sum. Dropping any
unclosed pool tests only relaxes necessity. All short
equations use the strictly causal predecessors, and at
each row all admissible ratio values are retained.

* Four active pairs: 946 prefixes through six, 2,420
  through seven, none through eight. The independent
  short contact run does not require the forward cubic
  condition.
* Three active pairs and a dormant pair: no six-row
  prefix even without the grade-five contact.
* Triple with three distinct ratios, plus two active pairs:
  6,336 prefixes through six, none through seven.
* Triple with two distinct ratios, plus two active pairs:
  collapse equal \((y,q)\) shapes for the six local equations
  only. The compressed triple may have a zero ratio even
  when both originally coincident ratios' weights cancel.
  It has two distinct shapes in all cases since the triple
  is active and has nonzero pooled mass. Each active pair
  keeps its two shapes; both other interior singleton
  shapes remain. No six distinct shapes survive even
  without any grade-five test.

This is an exact closed finite arithmetic chart, not a solver
failure, not an unrestricted bound over \(\mathbb F_{13}\),
and not an integral 15-row positive construction.

## Replay

    python3 -B scalar13.py
    python3 -B contacts13.py
    python3 -B triple13.py
    lean --threads=1 ERK10SixHighSitesF13.lean
    sha256sum -c sources.sha256

The scripts use only Python's standard library. The adjacent Lean module proves the scalar support census by exact arithmetic and was checked on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The underlying
short-word, plateau, and cofactor reduction is a mathematical
proof; do not infer that the entire obstruction is a native
HasOrder theorem.
