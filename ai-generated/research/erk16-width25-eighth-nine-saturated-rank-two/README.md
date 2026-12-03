# The saturated affine fifth fit is impossible in rank-nine terminal slack

Let an original strictly explicit 25-stage tableau have ordinary
rooted order sixteen over a field with \(16!\ne0\).
Use the original \(F_j,E_j,f_j\) at rooted grade \(j\) (size minus
one), true forward clock \(c=A\mathbf1\), reflected clock \(y=1-c\),
and original first and last stages \(o,t\). Write \(Y=\operatorname{diag}(y)\),
\(s=A^{\mathsf T}b-yb\), and \(d=2A^{\mathsf T}(yb)-y^2b\).
Assume \(f_8=9,\ s=0,\ \dim L_6=6,\ e_t\notin E_8\).
At actual fifth-fit rank two, let \(m\) count physical seed rows,
and \(h\) the original compensated blind rank. Then **neither**
\[
                 (m,h,f_5)=(16,3,5)\quad\text{nor}\quad(15,4,6)
                                                               \tag{1}
\]
is possible. In particular this excludes \(m\ge16\) or \(f_5=6\)
in the stated positive rank-two branch.
Both single and double sixth-to-seventh advances are covered
within these counts. No other positive rank-two counts,
rank-one fit, or unrestricted width is excluded here.

## 1. Strip two actual fifth lifts without identifying the terminal

The [positive terminal-band ingress](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md)
gives a nonzero actual degree-at-most-\((4,3)\) pair \((Q,P)\),
its literal \(Y\)-multiple, the actual contrast
\(V=ybQ(y)-dP(y)\) with at least five numerical labels,
and the disjoint physical count
\(m+h+|\operatorname{supp}V|+1\le25\).
If \(m\ge16\), \(h\ge f_5-2\ge3\) forces the first case
of (1). If \(f_5=6\), the exactly-seven seed census cannot
apply, so \(m\ge15\); \(h\ge4\) forces the second case.
In either case the physical count is saturated: five distinct
physical contrasts, the seed rows, blind rows, and terminal
are all the original rows. The origin is a seed or a contrast.

Let \(\mathcal H\) be the compensated blind carrier.
Its dimension equals the rank \(f_5-2\) of the true
fit kernel; hence \(\mathcal H=F_5\cap\mathcal H\)
and is \(C\)-invariant, where \(C=\operatorname{diag}(c)\).
Choose the actual \(F_5\) lifts of \((Q,P)\) and
\((YQ,YP)\), stripping each one's values at all physical
blind coordinates using its own column of \(\mathcal H\).
Call the resulting columns \(w,w_1\in F_5\).
Their seed reads are \(Q(y_i),y_i Q(y_i)\) respectively,
their actual blind values are zero, and both vanish at
the contrast rows by their second fit. Thus \(w_1-Yw\)
has support only at the terminal. No statement about the
individual stripped terminal value or any individual blind
weight is needed. The strict original last column gives
\(Ae_t=0\), and \(Y e_t=0\) since \(y_t=0\). Consequently
\[
               Aw,\ A(Yw)\in F_6,\qquad A(Y^2w)\in F_7 :
\]
the second is \(Aw_1\) and the third is \(A(Yw_1)\).

Put \(q(X)=Q(1-X)\). Choose \(g\in\mathcal H\) matching
\(q(c)\) on the actual blind sites and define
\(\theta\coloneqq q(c)-w-g\in E_5\).
It is supported on the five original contrasts and possibly
the terminal. At each actual contrast \(i\),
\(\theta_i=q(c_i)\ne0\), and \(y_i b_i\ne0\).
The [single-clock leakage lemma](../erk16-width25-eighth-nine-one-clock-leakage/README.md)
now makes **every** \(F_7\) read vanish at these five
distinct sites. Its individual test uses \(b^{\mathsf T}(u\odot
Y\theta)=0\) for \(u\in F_7\): the terminal contribution
vanishes by \(y_t=0\), not by an assumption on \(\theta_t\).
This includes the actual double sixth-to-seventh step.

## 2. All forward masks cost only genuine grade seven

For \(\deg R\le2\), the polynomial \(Rq\) has degree at
most six, so its actual forward primitive defect is in
\(F_7\) by the
[paid primitive law](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean).
Also \(A(R(c)w)\in F_7\) by the three paid advances above,
and \(R(c)g\in\mathcal H\subseteq F_5\). Thus
\[
                A(R(c)\theta)-I_{0,c}(Rq)\in F_7,
\]
where the \(i\)-th coordinate of the last column is
\(\int_0^{c_i}R(X)q(X)\,dX\).
The original correction vanishes at each contrast by
Section 1. The terminal, even if in the support of
\(\theta\), is later than every reading contrast.

If the physical origin were a seed, its pure value gives
\(Q(1)=0\), so \(q=XL\) with \(\deg L\le3\).
No contrast has clock \(c=0\) in this case, because
\(q(0)=0\). At the earliest original contrast \(u\),
strictness and the support give the first three cubic
tests for \(L\) with \(R=1,X,X^2\); at the next original
contrast \(a\), \(R=X-u,X(X-u)\) kills the only earlier
contrast and gives the other two tests.
The two stops are distinct and nonzero, so the
[paid cubic two-stop gate](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements)
contradicts \(L\ne0\). Hence the actual origin is a contrast.

## 3. Earn the four outer and two inner weak-five stops

Write \(u,a,h',z\) for the four nonorigin contrast clocks
in original physical order. They are distinct, nonzero,
and different from one, and the actual contrast gives
\(q(u)q(z)\ne0\).
At \(u\) the two forward multipliers \(X,X^2\) kill the
only possible earlier contrast, the origin. At \(a\)
the degree-two multiplier \(X(X-u)\) kills both earlier
contrast clocks. These are the two left outer reads and
the left inner read.
On the right use the **terminal-zero** transpose
identity from the positive ingress: the unmasked \(1,Y\)
at the last contrast \(z\) and the latest-different mask
\(Y-(1-z)\) at \(h'\) give the two right outer reads and
the right inner read, respectively. Their two degree
caps are \(\deg(Y RQ)\le6\) and \(\deg(RP)\le4\).
Physical reflection \(Y=1-X\) turns them into the exact
right weak-five integrals from the corresponding contrast
clock to one. Thus none of the reverse reads requires
\(e_t\in E_8\).

Let \(Z=(X-u)(X-a)(X-h')(X-z)\).
The genuine contrast moments with multipliers \(XZ X^j\)
in forward coordinates, \(0\le j\le5\), have reflected
degree at most ten and kill all five actual contrast
labels, including the origin. Their two original budgets
are \(4+10+2=16\) and \(3+10+3=16\); they give
\(\int_0^1 X(1-X)q(X)Z(X)X^j\,dX=0\).
This is exactly the all-paid weak-five scalar system
collected in the [paid field proof](../erk16-arbitrary-ring-floor25/README.md#1-the-actual-tableau-over-a-paid-field)
and explicitly enumerated in the
[fourth-mask scalar transfer](../erk16-paid-reflected-rank-two-fourth-mask/README.md).
The two genuine inner reads cover its exceptional
quartic characteristics. That scalar contradiction is
independent of the width and of whether the original
terminal axis is literal. This finishes (1).
