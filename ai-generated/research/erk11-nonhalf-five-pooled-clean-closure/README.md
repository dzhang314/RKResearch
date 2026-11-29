# Five or fewer active clean scalar labels are impossible in the nonhalf chart

**Result.** In the maximal rank-two all-live nonhalf endpoint chart,
there are at least six distinct **active clean** scalar labels.
An active clean row means the literal clean selector \(U\) is
nonzero there. In particular the entire five-label collision chart
of the five-physical-clean-prefix \(N=10\) branch is excluded, with
no restriction on which labels repeat or when. The proof works over
characteristic-zero fields and in particular over the reals.
Exactly six active labels and seven asymmetric labels remain open
in that branch. The overall real 17–18 bound does not change.

## 1. The physical hull and its grade

Use the [all-live endpoint hypotheses](../ERK11-ALL-LIVE-ENDPOINT-REDUCTION.md)
and [literal clean selector](../erk11-nonhalf-four-clean-tail/README.md).
Here \(U=0\) on carriers and \(U_i=Q(c_i)\) at clean rows, with
\[
 Q(X)=2(t-2)(1-X)^2+3y(1-X)-ty^2,\qquad
 y\ne0,\quad \theta=1-y,\quad t\ne0,1.
\]
It has grade two and scalar model \(Q\); every clean row is point
exact through grade four. The tail clean labels \(1,\theta\)
are active by \(Q(1)=-ty^2\) and \(Q(\theta)=y^2(t-1)\).

The origin is active. Otherwise \(Q=X(aX+b)\) and
at the first active clean row of clock \(r\ne0\), chronology
would make both \(AU\) and \(A(CU)\) vanish. The paid
\(\int_0^r Q=\int_0^r XQ=0\) then give
\(2ar+3b=3ar+4b=0\), impossible for nonzero \(Q\).
The existence of an active prefix row follows from the
inherited minimum of four active clean prefix labels.

For the hull \(H(X)\) of all distinct active labels, the actual
stage vector \(U H(C)\) vanishes at **every** row, whatever
the physical multiplicities or inactive sites.
If there are at most four labels, \(H=X(X-1)G\) with
\(\deg G\le2\). Pair \(U H(C)\), of grade at most six, with
every degree-at-most-four scalar polynomial. This puts \(QG\)
in the nullspace of the weight-\(X(1-X)\) Gram matrix on
polynomials of degree at most four. The rational Gram is
nonsingular, by real positive definiteness, contradiction in
any characteristic-zero field.

Now assume exactly five active labels. The hull selector has
grade seven. Pairing with \(1,X,X^2,X^3\) is paid and gives
\[
                     \int_0^1 X^j Q(X)H(X)\,dX=0,
                     \qquad j=0,1,2,3 . \tag{1}
\]
For the first physically encountered nonzero active clean clock
\(r\), the actual \(A(CU)\) vanishes there because all preceding
active donor clocks are zero. Exact grade-four point order gives
\[
 (t-2)A(r)+6y(3-2r)-6ty^2=0,\qquad A(r)=6r^2-16r+12 .
 \tag{2}
\]
These reads use only the literal zero selector and the actual
chronological primitive, not any pooled defect assumption.

## 2. When the earliest clock is not a known late label

Suppose \(\theta\ne0\) (it already differs from 1) and
\(r\notin\{\theta,1\}\). Then the five active labels are
\(0,1,\theta,r,a\) for some \(a\).
If \(d=A(r)-6y^2\ne0\), substitute
\[
 t=n/d,\qquad n=2A(r)+6y(2r-3),\qquad
 \widetilde Q=(d/y)Q
       =12(2r+2y-3)(1-X)^2+3d(1-X)-ny .
\]
Define the exact moments used in the
[four-clean singular-projection proof](../erk11-nonhalf-four-clean-real-exclusion/README.md):
\[
 m_j=\int_0^1 X^j (X-r)X(1-X)(X-\theta)\widetilde Q(X)\,dX .
\]
In the current chart (1) gives \(m_{j+1}=a m_j\) for
\(j=0,1,2,3\); it is a **linear** remaining factor.
In particular
\[
 D=m_0m_2-m_1^2,\quad S=m_0m_3-m_1m_2,\quad
 T=m_1m_3-m_2^2,\quad V=m_0m_4-m_2^2
\]
are all zero, regardless of a moment vanishing.
The inherited exact padded projections of
\((D,S),(D,T),(D,V)\) have gcd proportional to
\((4r-3)^4\) and \((4y-3)^4\) in the two coordinates.
This would give \(r=y=3/4\), contrary to \(d\ne0\).
This use of that packet is only its rational singular arithmetic;
no real or complex root isolation is involved here.

If \(d=0\), equation (2) and \(y\ne0\) already imply
\(r=y=3/4\), \(\theta=1/4\). Use the original \(Q\) without
rescaling and the same linear factor \(X-a\).
Then both \(D=0\) and the \(3\)-by-\(3\) Hankel determinant
\(\det(m_{i+j})_{i,j=0}^2=0\) are necessary.
On this exact width the
[next-flag packet](../erk11-nonhalf-next-flag/README.md)
checks that the specialized determinant in \(t\) has gcd 1 with
\(D\). Thus the true earliest-pivot drop is also impossible.

## 3. First-clean collisions with a late label

Still take \(\theta\ne0\), but \(r=1\) or \(r=\theta\).
Write the five-label hull as \(X(X-1)(X-\theta)\) times an
ordinary monic quadratic \(X^2-\sigma X+\tau\).
From (2) the two specialized \(t\) values are
\[
 t=(2-3y)/(1-3y^2)\quad(r=1),\qquad
 t=(y+2)/(2y+1)\quad(r=\theta).
\]
In each case the numerator and denominator are relatively prime;
hence no zero pivot can satisfy (2).

Multiply \(Q\) by the corresponding live denominator and put
\(m_j=\int_0^1 X^j X(1-X)(X-\theta)Q_{\rm cleared}(X)\,dX\).
The four equations (1) show that the \(4\)-by-\(3\) Hankel
matrix with rows \((m_j,m_{j+1},m_{j+2})\), \(j=0,\ldots,3\),
has nonzero kernel \((\tau,-\sigma,1)\).
Thus all four \(3\)-by-\(3\) minors vanish.
The exact replay obtains degree twelve for each minor and
gcd \(y^3\) in both clock cases; the first two already suffice.
As \(y\ne0\), each chart is empty. The independent modular
checks retain the degree-nine leading terms after the live
\(y^3\) factor is removed.

## 4. The late label \(\theta=0\)

Finally \(y=1\). The five-label hull is
\(X(X-1)H_3(X)\) for the three non-endpoint labels, so (1) says
that \(Q H_3\) lies in the anchored Jacobi span
\(\langle R_4,R_5\rangle\) from the
[repeated-origin proof](../erk11-nonhalf-four-clean-tail/README.md).
For \(r\ne1\), \(r\) is a root of \(H_3\); using tests
\(X,X^2,X^3\) from the four Jacobi orthogonality equations supplies
the same deflated Hankel condition at \(y=1\) as that proof.
Together with (2) it gives the earlier padded projection
\(R(t,1)=0\). If \(t\ne2\), the two Jacobi remainders give
the earlier quartic, exactly coprime to \(R(t,1)\).
If \(t=2\), the previous direct degree-drop evaluation makes
\(R(2,1)\ne0\). These two certified gates exclude \(r\ne1\)
without requiring four physical early clean rows.

For \(r=1\), equation (2) gives \(t=1/2\), so the quadratic
Jacobi divisor condition is necessary. The old quartic
\(70t^4-228t^3+252t^2-110t+15\) evaluates to \(-9/8\),
contradiction. This closes the active origin collision too.

## 5. One singular pooled mass on the six-label boundary

The algebra from (1) onward needs only the scalar moment vanishing,
rather than the literal stage support used to obtain it.
Suppose there are exactly six distinct active labels and the pooled
ordinary mass at \(a\notin\{0,1,\theta,r\}\) vanishes.
The pooled selector mass there also vanishes, because every active
clean row at that label reads \(Q(a)\).
Use the degree-five hull of the other labels. Although this selector
need not vanish physically at \(a\), its \(b\)-pairing against each
\(X^j\), \(j\le3\), does vanish by that exact pool cancellation.
Thus (1) remains valid on the smaller hull, still with all anchors
and the actual chronological root \(r\), and the preceding exclusion
applies. Therefore these nonanchor, non-earliest duplicated pools
are necessarily live in the six-label chart. No division by such
a pooled mass was used to reach this conclusion.

## Replay

Run `python replay.py` with `python-flint==0.9.0` and assertions
enabled. `--emit` regenerates the modular Lean module.
The two stock Lean files check cleared clock formulas, the
rank-one scalar implications, and the independent modular
degree-nine Bézouts. The inherited exact projections are cited
above; no complete tableau-level Lean theorem is asserted.
