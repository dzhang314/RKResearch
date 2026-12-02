# The three genuine first fifth debts in the missing-quartic-rank chart

The new
[rank-three quartic strict 20-stage order-ten control](../erk12-f8-twelve-scalar-rankthree-ten)
has scalar cofactor space \(D P_2\) through four,
with \(D\) affine nonconstant and \(H=DR\) the actual
quadratic word defect. Its raw old nonorigin Euler and
late scalar \(L\) first disagree at four. To stay in
the new missing-rank branch at length five, require all
genuine scalar quintic cofactor polynomials to lie in
\(D P_3\), or equivalently actual degree-at-most-three
cofactors after factoring \(H\).
This is a proposed order-eleven entrance, not a proven
full tableau. The following test pays or excludes its
first missing receiver by the **actual original** fifth
equations.

## Independent true fourth inputs

Keep the actual earlier nonorigin source sequence
\(1,s,u,t,v\): the first entry is the earlier raw old
Euler and the last four are the first actual scalar
receivers. The scalar late \(L\) is not in this prefix.
The five through-three individual features are
\((Y,Y^2,Y^3,H,YH)\), with the true original Euler
values on the old donor. The genuine earlier quartic
difference gives a true nominal-zero feature \(Z_4\),
normalized to one on the earlier old nonorigin pair
and zero on the entire scalar mesh and the origin.
Indeed subtract from the true separating word its actual
nominal term and \(H Q(Y)\), expressed using the actual
\(H,YH,Y^2H\), all of which agree at the old and \(L\)
because the shared genuine responses through three agree.
No old scalar value is fabricated from the later clock.

Thus the three additional genuine through-four inputs are
\[
                         Y^4,\quad Y^2H,\quad Z_4 .
\]
Their actual primitive target values on a scalar receiver at \(Y\)
are respectively
\[
            Y^5/5+H P_3(Y),\quad H Q_3(Y),\quad H A_3(Y).
\]
The last one is literally the nonorigin old tap (or
combined tap if both raw old copies are retained in the
notation), since the true vector \(Z_4\) has no other
nonzero earlier coordinates. Interpolate these three
polynomials on the **four genuine earlier scalar**
receivers \(s,u,t,v\), using their original evaluations
on the old coordinate and their actual predecessors.
Neither their nominal fifth part nor their true values
are fitted to the raw old Euler’s fifth rate.

## Exact necessary and sufficient first new compatibility

On the five actual history coordinates the five paid
lower input features form a nonsingular matrix, checked
by a true square minor. Extending the input list to
the eight features above gives three independent input
relations. Each relation has a genuine nominal primitive
\(I_j\in Y^2P_3\) and a genuine \(H\)-normalized target
cofactor \(J_j\in P_3\). Their original input values
are identically zero on this history. The true first
post-\(v\) row, at \(w\), must satisfy **all three**
original scalar equations
\[
                 I_j(w)+H_w J_j(w)=0,\qquad j=1,2,3.
\]
The equations are sufficient for that one row: the
invertible lower square system fixes the actual five taps
and these three independent null relations are its only
compatibility conditions in the full eight-feature frame.
No condition on the later stages is implied.

A necessary projection is the three exact pair crosses
\(I_iJ_j-I_jJ_i\). Their degrees are at most eight
and \(Y^2\) divides them. Each \(s,u,t,v\) is also a
true zero, since its actual input histories are subsets
of the zero relation histories and the interpolated
first four targets are exact. Thus dividing the true
crosses by
\(Y^2(Y-s)(Y-u)(Y-t)(Y-v)\)
gives at-most-quadratic polynomials. The old clock-one
factor is **not** used here, since the genuine old
fifth values are not the scalar targets.

A live common root of the crosses still has to pass
the original equations. If some \(J_j(w)\ne0\),
use the original ratio \(-I_j(w)/J_j(w)\) and then
check every equation and the actual live guards.
If all \(J_j(w)\) vanish, all three \(I_j(w)\) must also
vanish; then the first fifth equations do not fix the
real \(H_w\). Distinct clocks, \(H_w\ne0\) on the chosen
regular chart, and \(D(w)\ne0\) for the true bare ratio
are separate guards.

## Exact fixed-prefix result, not a moving exclusion

For the exact earlier four scalar rows of the new
order-ten control these three desaturated quadratics
have constant common gcd. Therefore **no** \(w\) at
any other genuine clock (interior or exterior) and
no \(H_w\) can pay the shared fifth on this particular
fixed earlier history. This is independent of the
rational \(w\) chosen in the order-ten prototype and
does not use its numerical physical mesh.
The moving earlier \(s,u,t,v\) and defect parameters
remain open.

The replay reads the pinned genuine lower source,
reconstructs every original input relation and target
from its actual taps, verifies all exact divisions,
and checks the polynomial gcd over the rationals.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
Python 3 and python-flint. When testing a scratch dependency copy,
set RK_RANKTHREE_DIR to its directory and RK_RESEARCH_DIR to the
canonical parent holding the older pinned arithmetic.
