# Terminal-zero positive fifth-fit ingress at width 25 and eighth rank nine

Consider an original strictly explicit 25-stage tableau of ordinary
rooted order sixteen over a field with \(16!\ne0\).
Use \(F_j,E_j,f_j\) at rooted grade \(j\) (size minus one), and
\(c=A\mathbf1,\ C=\operatorname{diag}(c),\ y=1-c,\ N=A^{\mathsf T}\).
Write \(t\) for the physical last stage,
\(s=Nb-yb,\ d=2N(yb)-y^2b\), and \(S=\{y_i:d_i\ne0\}\).
Assume
\[
             f_8=9,\qquad s=0,\qquad\dim L_6=6,\qquad e_t\notin E_8 .
\]
Then the true fifth-fit rank is one or two. Rank one requires
\((f_5,f_6,f_7)=(5,7,8)\) and \(|S|\ge8\). In rank two,
a single actual pair of degree at most \((4,3)\) and
its literal \(Y\)-multiple are both realized in \(F_5\);
the base pair has at least five distinct numerical contrast
labels. This is structural ingress, **not** an exclusion of
either positive fit rank.

## 1. Why the stopped ports survive the missing terminal axis

The [rank-nine census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(b_t\ne0,\ y_t=d_t=0,\ |S|\ge7\) and
\((E_8^\perp)_{t=0}=L_6=dK[Y]_{\le5}(y)\).
The [compensated zero-fit proof](../erk16-width25-eighth-nine-compensated-zero-fit/README.md)
earns the original fifth fit
\(dw=dQ(y),\ ybw=dP(y)\), with degrees at most \(5,4\);
its zero case is excluded there. Use the same compensated
carrier \(\mathcal H\) on \(G\cup\{t\}\) with zero \(b\)-mass,
where \(G=\{i\notin\{o,t\}:d_i=0,\ y_i b_i=0\}\).
The common fit kernel is \(F_5\cap\mathcal H\): zero \(Q\)
kills the seed reads and implies zero \(P\) on at least
seven labels; the two pointwise fits, the pure origin
anchor and the pure mass condition give exactly that carrier.
Conversely its support kills both fits. In particular
projection to the first polynomial is injective on the fit.

For any pair \(Q,P\) satisfying \(ybQ(y)=dP(y)\) on
the seed sites, let \(V=ybQ(y)-dP(y)\) be its true contrast.
Every \(V_i\ne0\) has \(d_i=0,\ y_i b_i Q(y_i)\ne0\).
For a multiplier \(R\), put \(D=Y RQ\) and \(M=RP\).
The [paid physical reverse primitive](../erk16-paid-physical-weak-ingress/README.md)
gives \(N(bD(y))-b(JD)(y)\in L_6\) whenever \(\deg D\le6\),
where \(J\) integrates from zero in the reflected coordinate.
When \(\deg M\le4\), \(N(dM(y))\in E_8^\perp\):
transfer \(N\) to the actual advance of an \(E_8\) vector,
then multiply by \(M(y)\) before the \(d\)-pairing.
Its greatest size is \(8+1+4+3=16\).
In addition the physical last column of \(A\) is zero,
so \(N(dM(y))_t=0\). Thus this row belongs to **the
terminal-zero band**, not merely the full annihilator,
and vanishes at each zero-seed site. Consequently
\[
                  (N(R(y)V))_i=b_i(J(YRQ))(y_i)
      \quad\text{if }d_i=0,\quad \deg(YRQ)\le6,\quad\deg(RP)\le4.
                                                               \tag{1}
\]
The accompanying moment identity
\(\sum_i R(y_i)V_i=\int_0^1 YQ(Y)R(Y)\,dY\) holds when
\(\deg Q+\deg R\le14\) and \(\deg P+\deg R\le13\).
These are the true scalar order and signed seed budgets.

A nonzero degree-at-most-\((3,2)\) pair is impossible,
even without a pure lift, if it satisfies the pointwise
seed relation above. With at most one contrast label,
testing its monic hull times enough consecutive powers
would make the \(Y\)-weighted Cauchy Gram in degrees at
most four kill the nonzero product of \(Q\) and that hull.
At the latest original contrast, (1) pays \(R=1,Y,Y^2\);
at the latest original contrast of a different clock \(a'\),
it pays \(Y-a,Y(Y-a)\), where \(a\) is the latest clock.
Strictness kills all later repeats of \(a\). These are exactly
the two-stop cubic tests in Section 4 of the paid physical
ingress, hence impossible.

For \(F_j\), \(j=4,3\), the actual \(Y\)-mark in \(F_{j+1}\)
refines the fifth fits to degrees \((j,j-1)\): compare the
marked fits with \(YQ,YP\) on the at least seven distinct
seed labels, with degrees of the compared expressions at
most six. Work downward one grade at a time.
The cubic exclusion therefore gives \(F_3\subseteq\mathcal H\).
Since \(f_3\ge2\) by paid pure growth, \(h=\dim\mathcal H\ge2\).

## 2. The actual fit rank and its rank-two affine base

If \(|S|\ge8\), let \(m\) be the number of physical seed rows.
Then \(m\ge15\); for \(|S|\le14\), the paid signed powers
isolate each \(d\)-pool by its Lagrange polynomial of degree
at most thirteen, giving zero pool and \(m\ge2|S|\).
The cross product of any two fifth pairs vanishes on \(S\)
and has degree at most nine. This is already an identity
when \(|S|\ge10\).
For \(|S|=8,9\) use \(m\ge16\) and the zero \(d\)-pools.
There are at least eight numerical labels with nonzero
pooled \(yb\)-value: otherwise their hull of degree at most
seven, tested against the powers through its own degree,
is killed by the paid \(Y\)-weighted Cauchy Gram.
At most \(24-m-h\) such pools receive any nonzero off-seed
\(yb\) contribution, by disjoint original seed, blind and
terminal supports. In at least \(m+h-16\ge h\ge2\) pools
the nonzero contribution is all from seeds. Pooling the
true seed relation there first gives \(Q=0\) for every fit,
then an individual seed row gives \(P=0\).
These are double roots of every cross product, yielding
at least ten roots counted with multiplicity. Thus there
is a common reduced polynomial ratio in every \(|S|\ge8\) case.

All pairs are multiples of a coprime pair (use \((1,0)\)
if the partners vanish). If the multiplier space had rank
at least three, killing its two highest coefficients would
supply a nonzero degree-at-most-\((3,2)\) pair, already
excluded. In rank two, divide two independent multipliers
by their common gcd. The divided base pair still satisfies
the pointwise seed relation: the two remaining multipliers
are coprime and so cannot both vanish at any seed label.
If the larger remaining degree were at least two, this
would again give a forbidden degree-at-most-\((3,2)\) pair.
The remaining two independent polynomials therefore span
all affine polynomials. In particular the actual fifth fit
contains the base pair and its literal \(Y\)-multiple, and
the base degrees are at most \(4,3\).

In any single fifth advance \(f_6=f_5+1\), the
[paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
forces \(F_6=F_5+CF_5\).
If \(\mathcal Q\) is the positive first-fit space, this
clock advance has seed trace \(\mathcal Q+Y\mathcal Q\),
separated in degrees at most six. The largest degree adds
a new mark and the step is one, so its dimension is \(r+1\)
for \(r=\dim\mathcal Q\). The kernel of the trace at \(F_6\)
is \(F_6\cap\mathcal H\), since the advance preserves zero
reads on live nonunit zero-seed rows. This kernel remains
\(F_5\cap\mathcal H\), making it clock-invariant. Its
outgoing gain gives \(f_5-r+3\le f_6\), hence \(r\ge2\).

In particular for \(|S|=7\), the rank-nine census earns
\(f_5=5,f_6=6\), so this single-step argument applies.
The unique new clock direction of \(\mathcal Q+Y\mathcal Q\)
has degree one higher than every element of \(\mathcal Q\).
Multiplying any lower-degree element by \(Y\) therefore
stays in \(\mathcal Q\). Starting from a lowest-degree
element and successively canceling leading terms gives
the consecutive-multiple basis of \(\mathcal Q\).
The partner of its first, and if present second, \(Y\)-mark
is the corresponding literal \(Y\)-multiple, by the
pointwise comparison on the seven distinct labels (degree
at most six). Rank at least three would again give degrees
at most \(3,2\); hence rank two and the same affine conclusion.
Since \(f_5\ge5,\ f_6\le7,\ f_7\le8\), rank one can
therefore occur only with \(|S|\ge8\) and
\((f_5,f_6,f_7)=(5,7,8)\).

## 3. Five actual contrast labels, not merely five slots

In rank two, \(h\ge f_5-2\ge3\).
For the true affine base pair just earned, a hull \(Z\) on at
most three contrast labels has \(\deg(QZ)\le7\).
Equation (1)'s accompanying moment law, tested on the hull
times powers through degree seven, would kill \(QZ\) by
the \(Y\)-weighted Cauchy Gram. Thus there are at least four
labels. At exactly four, the original seven moments of
\(YQZ\) through powers zero to six and the two latest
stopped reads \(1,Y\) give the
[low-degree weak-four exit](../erk16-paid-low-degree-weak-ports/README.md)
if \(Q\) has degree at most three. At degree four the
additional latest-different read \(Y-a\) gives the
[all-paid quartic weak-four exit](../erk16-paid-weak-four-quartic-second-stop/README.md).
All these reverse multipliers obey (1), and the stop labels
are nonzero with \(Q(a)\ne0\) by their physical contrast
definition. Hence the base pair has at least five
**distinct numerical** contrast labels.
Its physical supports give
\(m+h+|\operatorname{supp}V|+1\le25\).
This count does not identify numerical labels with physical
rows except when independently saturated.
