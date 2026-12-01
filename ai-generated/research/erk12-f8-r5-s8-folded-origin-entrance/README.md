# Literal two-horizon F8/R5/S8 with an actual origin fold: exact ordinary ten

This real exact-order-ten diagnostic uses the same true
dense-five eight-row forward bank, and two-horizon five-row
old reverse bank, as the
[nonfolded seven-site control](../erk12-f8-r5-s7-active-origin-entrance).
Now keep **eight** scalar labels and make one additional
literal forward fold at actual horizon \(d=1\).
Five old negative folds and this one forward fold leave
\(8+10+8-5-1=20\) strict physical rows, independently
materialized. It is not a new order-twelve bound.

Choose \(r=1/3,m=1/2=3r/2\).
The full scalar nodal polynomial is \(Q=YQ_*\), where
\[
 Q_*=J_7+(223/1820)J_6+(121/4056)J_5
\]
and the \(J_j\) are monic orthogonal for \(Y\,dY\).
Both horizons are exact scalar roots by rational
evaluation. The remaining five nonzero roots are
certified by exact rational opposite signs in five
disjoint interior intervals, then bisected. Neither
\(0\) nor \(1\) is a root of \(Q_*\).
Scalar cardinal weights are live and positive by
outward calculation; division and orthogonality
give exactness through degree eleven.
Write the sorted sites as \((0,y_1,y_2,r,m,y_5,y_6,y_7)\).

The true old labels are \(0,a=y_1,b=y_5,r,m\), with
the same strict four-row ordinary-three bank, actual
old \(r\) primitive \(I_r D_4\), and true additional
row \(I_mD_4=I_mD_5\) as before. The actual
\(D_5\) is interpolation of the genuine old values
at \(0,r,m\). Its lower words and both original
horizon values are checked independently on the
literal decoder and strictly causal rows.
The true cubic discrepancy line is
\(B=Y(Y-r)(Y-m)\).

The seven nonzero sites have genuine barycentric vector
\(R_i=[\lambda_i x_i(x_i-1)Q_*'(y_i)]^{-1}\),
while origin is a contact at actual \(x=1\).
At first nonzero \(p=y_2\) fix the true defect
\(-I_p B\), and direct each later live scalar tap
on \(p\) so that its actual cubic defect is
\(-I_pB R_i/R_p\).
Extend this in **two** duplicate-raw presentations.
Use the ordered nonzero scalar labels
\((y_2,y_1,r,m,y_5,y_6,y_7)\) in both.
Insert origin third or last respectively, making its
actual own cubic primitive receive from \(p\) by
\(1/7\) or \(2/7\). Its raw receiving coefficient gives
nonzero original cubic outputs (about \(0.00122041\)
and \(0.00244082\)). Its \(\Gamma\) column is identically
zero: it does not send a reverse observation to any
later scalar. Consequently its weighted-transposed
row is the actual \(I_1D_F\) with no suffix taps,
identical to the genuine final forward row.
That scalar stage and its old negative copy both
fold into the actual final forward row.
The other four old negative folds follow their
own normalized original column equalities.

The variation of receiving origin is **not** an
extra physical actuator. In a later primal row the
coefficient \(T_{*,0}\) from the raw reverse reception
is also present as a subtraction \(-T_{*,0}D_F(1)\)
in the forward attachment. Since \(D_F(1)\) is the
actual endpoint coordinate, folding that scalar row
into this same coordinate cancels this change exactly.
This argument applies to all signed transpose columns
and is independent of where the nontransmitting
reverse origin is inserted. The two actual independent
raw assemblies verify equal enclosures for every
resulting physical entry and each weight, separately
from the exact cancellation proof. All 20 physical
rows are strict and mutually separated in each
presentation. No hypothetical independent extra row
is used to buy the fold.

**Exact ordinary ten.** The literal forward decoder is
honest through size five, as checked independently on
all its original rooted profiles. Each degree-six
source lies in \(X(X-1)P_3\). Through ordinary ten at
most one erroneous child can occur, and paths longer
than the truthful reverse words have length at most
three. The only cubic defect on the seven noncontact
sites is the single \(R\) line, annihilating
\(\lambda X(X-1)P_5\) there by exact Lagrange leading
coefficients. The actual origin cubic defect is free
and \(X(X-1)=0\) there; it is not counted as an eighth
active card in this argument. The true signed transpose
and scalar exact quadrature give the required nominal
Fubini cancellation. Thus the actual method has the
1,205 ordinary rooted equalities through ten.
A separate literal leaf-graft recursion encloses all
these equalities and checks all 1,842 size-eleven
shapes. The first separated failure is
~~~text
[[][][][][[][][][][]]]
~~~
with normalized residual \(-0.00163385567776872\ldots\).
The ordinary order is exactly ten.

## Replay

Python 3 with python-flint. Set RK_RESEARCH_DIR only
if replaying outside the repository research tree.

~~~sh
set -o pipefail
PYTHONDONTWRITEBYTECODE=1 python3 active.py | cmp - active.log
sha256sum -c MANIFEST.sha256
~~~
