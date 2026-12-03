# Literal terminal rank nine: exclusion with an ordinary offseed fit and ordinary reverse ports

Let an original strictly explicit width-25 tableau have ordinary
rooted order sixteen over characteristic zero or \(103\).
Use rooted grades (size minus one) and the original notation
\(c=A\mathbf1,\ y=1-c,\ N=A^T,\ s=Nb-yb,\ d=2N(yb)-y^2b\).
Assume \(f_8=9,\ s=0,\ e_t\in E_8\), and at least seven distinct
numerical labels on the nonzero quadratic seed rows.
Take \(\ell\) in the actual extra direction
\[
 E_8^\perp=dK[Y]_{\le5}(y)+K\ell,\qquad
 S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_ib_i\ne0\}.
\]
Suppose \(\ell|_{S_0}\ne0\), that this support is not wholly
inside \(J\) at one numerical clock, and that **either**
\(\dim L_6=6\) **or** \(\ell|_J=0\).
Then the chart is impossible in both domains. The extra row
need not be identically zero on all offseed sites; this
exclusion is not a classification of the seed-only or
one-live-clock extra directions, or of the rank-seven
reverse flag when its extra row reaches \(J\).

## 1. Earn the original physical and scalar interfaces

The [literal offseed fit](../erk16-width25-eighth-nine-literal-offseed-fit/README.md)
earns \(f_5=5,f_6=6,f_7=7\), the actual quartic/tertiary
pair \((Q,P)\) and its first \(Y\)-multiple in \(F_5\),
the actual fourth lift \(w\in F_4\), and the common
rank-three clock-invariant blind kernel
\(U=F_5\cap\mathcal H=F_6\cap\mathcal H\).
It gives \(F_7|_J=0\) and \(w_t=0\) on the literal
terminal. It also supplies all the actual transpose ports
on \(J\) and the signed contrast moments through multiplier
degree ten. In particular on \(V=ybQ(y)-dP(y)\) there are
at least five numerical contrast labels, and the latest
physical contrast at \(a\) and latest different one at \(b_*\)
give the actual three tests
\[
 I_{0,a}(YQ)=I_{0,a}(Y^2Q)=I_{0,b_*}(Y(Y-a)Q)=0 .             \tag{1}
\]
The last mask kills every later contrast with clock \(a\);
the tests apply without merging original stages.

Let \(n\) be the number of seed labels, \(m\) the number of
physical seed rows, \(h=\dim\mathcal H\) the compensated
nonorigin blind rank, and \(v\) the number of numerical
contrasts. The paid signed seed moments through degree thirteen,
tested on the Lagrange isolating polynomials, give \(m\ge14\); if \(n\ge8\), \(m\ge15\), with \(m=15\)
forcing \(n=m=15\). Since \(h\ge3\), the disjoint physical
count gives \(m+h\le19\). If \(m+h=19\), all five contrast
labels are distinct physical rows, and the origin is seed
or contrast. At a seed origin pure anchoring gives \(Q(1)=0\);
use the five-label hull times powers through five and
(1), the [root-one scalar proof](../erk16-width25-five-contrast-root-one-reverse-only/README.md).
At a contrast origin the hull is \((1-Y)Z_4\) with four
other internal labels, and the same six moments and (1)
give the [direct \(103\) scalar tests](../erk16-width25-five-contrast-reverse-only-103/README.md)
and [characteristic-zero tests](../erk16-width25-five-contrast-reverse-only-charzero/README.md).
These are precisely the saturated scalar tests in the
[nonliteral reverse-only proof](../erk16-width25-eighth-nine-saturated-reverse-only/README.md),
but here (1) comes from the literal offseed fit. A repeated
seed label at \(Y=1\) is not changed by the scalar division.

Thus assume \(m+h\le18\). The only choices are \(h=3\) and
\(m\in\{14,15\}\), or \(h=4,m=14,n=7\).

## 2. Blind rank three: transfer the fourth mask, guarding numerical zero

For \(h=3\), \(U=\mathcal H\subseteq F_4\). With
\(q(X)=Q(1-X)\), subtract from \(q(c)-w\) the genuine
compensated column with its blind values. The resulting
\(\theta\in E_4\) vanishes at the seed and blind rows,
equals \(q(c_i)\ne0\) on each contrast, and may be supported
also at \(t\) and an unassigned dead origin when \(Q(1)\ne0\).
All other J-reads vanish because \(q\) and \(w\) each do.
For \(\deg R\le2\) the true primitive correction
\(A(R(c)\theta)-I_{0,c}(Rq)\) is in \(F_7\)
and vanishes at **every** true contrast. This is ordinary
\(F_7\) nullity, not the one-clock correction used in the
[nonliteral blind-three proof](../erk16-width25-eighth-nine-terminal-slack-blind-three/README.md).
Its scalar arguments in Sections 2–3 now transfer with the
following actual chronology checks.

* For five labels with numerical forward zero, the first
  nonzero contrast \(u\) and first outside \(\{0,u\}\) give
  the forward multipliers \(X,X^2\) and \(X(X-u)\),
  respectively. They kill every relevant earlier repeat
  and any extra dead origin. The three reverse ports and
  six weighted hull moments give the
  [five-label numerical-zero scalar exit](../erk16-width25-five-label-zero-clock-arbitrary-repeats/README.md).
  For five labels without numerical zero the two outer
  forward reads at the first physical contrast, two at
  the last in reverse, and six weight-\((1-X)\) hull
  moments give the
  [five-nonzero scalar exit](../erk16-width25-dead-origin-five-nonzero/README.md).
  Both cases allow physical repeats.
* If \(n\ge8\), the remaining six-label possibility has
  \(15+3+6+1=25\), hence six distinct physical contrasts
  and no unassigned origin. A seed origin gives \(q=XL\)
  and the [paid forward cubic veto](../erk16-paid-physical-weak-ingress/README.md),
  using \(1,X,X^2\) at the first and \(X-u,X(X-u)\) at
  the next different contrast. A true contrast origin
  gives the first two genuine nonzero contrast marks
  and a distinct last one; use the four true outer and
  one left masked inner test, and \(XZ_5X^j\) for
  \(0\le j\le4\). These are the
  [six-contrast scalar equations](../erk16-width25-six-contrast-one-inner/README.md).
* For \(n=7\), the seven-fibre geometry of the literal
  ingress gives \(W=F_7+CF_7=F_8\cap\ker\Theta\), of
  rank eight, with \(W|_J=0\) and **physically distinct**
  \(J\)-clocks. Its seed trace is \(Q\) times the polynomials
  through degree four, so its seed kernel in \(\mathcal H\)
  forces at least five active seed labels. The six-label
  origin-in-contrast case and the \(Q(1)=0\) exterior
  origin case give the preceding six-contrast and cubic
  scalar tests. If instead the origin is dead and
  \(Q(1)\ne0\), it consumes a separate row: \(m=14\) and
  all six contrasts are physically distinct. If none of
  them has forward clock zero, the two extra nonzero pools
  are seed-only roots of \(Q\): six distinct contrast
  pools are nonzero by the zero signed \(d\)-pools and
  there are at most two further seed roots. The lower
  bound of eight nonzero \(yb\)-pools gives exactly eight.
  Their degree-eight hull in forward orientation lies in
  the weight-\((1-X)\) \((J_8,J_7)\) pencil. The true first,
  second and last contrast give the four outer and one
  left inner tests, with \(X\) masking the dead origin,
  and the actual \(Z_6X^j\) give the five global
  weight-\((1-X)\) moments. This is the
  [dead-origin six-contrast scalar exclusion](../erk16-width25-seven-seeds-six-contrast-dead-origin/README.md).

In the remaining six-contrast case the origin is dead and
one of the six true contrast labels has **numerical forward
zero away from the origin**. This is the actual possibility
allowed by the literal hyperplane argument, not a true
contrast origin. Let \(u,a_\ast\) be the first two nonzero
contrast clocks. The masks \(X,X^2\) at \(u\) and \(X(X-u)\)
at \(a_\ast\) kill every earlier numerical zero, including
the dead origin. If the last contrast is nonzero, it is
distinct from these two and gives the same six-contrast
scalar system as above, with five beta moments. If the last
contrast has clock zero, its two reverse reads become the
whole interval moments against \(1-X,(1-X)^2\); the previous
contrast \(b_\ast\) has the true mask \(Y-1\), so its read
is, up to sign, \(I_{b_\ast,1}(X(1-X)q)=0\).
Together with the three just earned left reads and the
original five beta moments for \(XZ_5X^j\), these are exactly
Section 2 of the
[numerical-zero six-contrast scalar proof](../erk16-width25-seven-seeds-six-contrast-repeat-zero/README.md).
Only this scalar section is used, not its original shear
dispatch or its full-annihilator assumption.

Finally, seven numerical contrasts requires \(n=7,m=14\);
the true origin is seed or contrast, and the forward cubic
test rules out seed. Each of the seven contrast pools is
nonzero by its unique offseed contribution and the zero
signed seed pool, and at most two further pools are
seed-only roots of \(Q\) by the five active seed labels.
At eight pools the true origin earns the fixed beta grid,
three genuine right tests and two left outer tests, as in
the [fixed-grid arithmetic](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
At nine it earns the beta pencil with the two missing
roots and all six true primitive stops. These are exactly
the [direct \(103\) pencil test](../erk16-width25-seven-seeds-seven-contrast-nine-pools-103/README.md)
and [its separated characteristic-zero lift](../erk16-width25-seven-seeds-seven-contrast-nine-pools-charzero/README.md).
Their hypotheses are re-earned by the rank of \(W\), the
physically distinct clocks, the true grade-seven masks
and the literal transpose ports. This finishes \(h=3\).

## 3. Blind rank four: ordinary transfers, then the literal grade-twelve veto

For \(h=4,m=14,n=7\), use the actual distinctness of \(J\),
\(W\) of rank eight, and \(F_6|_J=F_7|_J=0\).
The seed trace of \(W\) has rank \(\min(5,r)\) for \(r\)
the number of active seed labels, so \(r\ge4\).
For either \(v=5\) or \(6\), every contrast label therefore
has nonzero \(yb\)-pool, and there are at most three
seed-only pools at distinct roots of \(Q\). At five
contrasts there is one spare physical row and at most
one further offseed pool. At six contrasts all physical
roles are occupied and the origin is seed or contrast.
Thus there are eight or nine pools in exactly the
chronological cases of the
[ordinary blind-four transfer](../erk16-width25-eighth-nine-terminal-slack-blind-four-ordinary-pools/README.md).

For clarity, every extra forward input in that transfer
is valid here. The \(YQ\) lift and \(Yw\) differ by an
element of \(U\), so \(Yw\in F_5\) and \(Y^2w\in F_6\).
The same two masks \(Y-\eta,Y(Y-\eta)\) send the compensated
blind representative into \(U\), for the reflected
clock action \(\eta\) on the one-dimensional \(\mathcal H/U\).
Its advance lies in \(F_6\), and the primitive correction
is in \(F_7\), both invisible at the first contrast.
In the \(Q(1)=0\) arms the origin is not an additional
supported row, so these two masks earn precisely the old
undivided determinant \(D_0D_2-D_1^2=0\).
The same scalar padding is a polynomial only, never a
physical stage. The three reverse stops (1) and the same
global contrast or genuine hull moments therefore exclude
all five-contrast cases, all six-contrast eight-pool cases,
and the six-contrast nine-pool seed-origin case.

For the last six-contrast nine-pool true-origin case,
the three missing pool labels force exactly four active
seed labels, so \(\mathcal H=\ker(W|_{\rm seed})\subset E_8\).
Use the [actual unit-pool proof](../erk16-width25-eighth-nine-terminal-slack-unit-cancelled/README.md),
Sections 1–3, **up to** the grade-twelve identity. Its
inputs here are the equal physical count and true \(W\),
the three actual seed-only roots \(M_3\), the original
reverse monomial primitives on \(J\) through degree six,
and the exact rank-one signed fibre trace on \(F_8\).
Consequently \(P=\kappa M_3\) with \(\kappa\ne0\)
by its same three-node quadrature fallback; for an
actual \(v_*\in F_8\) some \(\rho(v_*)\ne0\), with
\(\Theta_\alpha(v_*)=\rho(v_*)/(M_3P_4)'(\alpha)\).
Here \(P_4\) is the monic hull on the four nonzero
active labels, and nonzeroness is earned from the
pointwise seed relation and \(\kappa\ne0\).
The same paid identity reads
\[
        0=b^T(v_*\odot w)
          =w_t\sum_{y_i=0}b_i(v_*)_i
                    -\frac{\kappa\rho(v_*)}{P_4(0)} .
\]
Indeed the blind compensation axes are in \(E_8\) and
force \(w_j=w_t\) at each live blind clock. The signed
seed terms and the sign are given by the four-node
Lagrange formula. Now \(w_t=0\) directly, because the
original terminal **is** literal and \(w\in F_4\).
Thus the displayed nonzero quotient is a contradiction;
no opposite-weight scalar test or unit-pool cancellation
is needed here.

This proof only excludes the literal extra-row geometry
stated at the front, with the exact reverse-port guard.
No additional field transfer, zero or repeated weight
exclusion, width floor, or new Lean verification is claimed.
