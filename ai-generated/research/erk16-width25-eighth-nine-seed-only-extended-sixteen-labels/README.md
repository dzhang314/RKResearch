# Sixteen labels are impossible in the extended seed-only bands

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen in characteristic zero or
\(103\). Use original rooted grades, \(c=A\mathbf1,\ y=1-c\),
\(N=A^T,\ s=Nb-yb,\ d=2N(yb)-y^2b\), and clock mark \(Y\).
Assume \(f_8=9,\ s=0\), an entirely seed-supported \(E_8^\perp\),
and exactly sixteen distinct numerical labels on physical
\(d_i\ne0\) rows. Assume one of the extended forms
\[
                 E_8^\perp=gK[Y]_{\le6}(y),\qquad d=gD(y)
\]
where \(D=1\) or \(D=Y-\xi\) for an unshared numerical clock
\(\xi\), and \(g\) is supported on exactly the original
physical seeds. These two extended forms are impossible.
The localized extra row and the seventeen-label extended
charts are separate cases.

## 1. The whole uniform restriction is exactly the scalar degree-eight space

The [extended physical reduction](../erk16-width25-eighth-nine-seed-only-extended-band-residual/README.md)
gives seventeen physical seeds, the positive rank-two
first numerator fit, and a base \(Q_0\) of degree at most
five. In the polynomial case \(D=1\) that degree is
exactly five. This reduction has not assumed the
vanishing of signed pools.

Let \(\alpha\) range over the sixteen distinct seed labels
and set \(G_\alpha=\sum_{i:\ d_i\ne0,\ y_i=\alpha}g_i\).
In the polynomial case \(g=d\), the actual degree-six
row of the extended band paired with the scalar eighth
power pays the signed scalar moment through degree 14.
In the unshared divided case, \((Y-\xi)g=d\) and
\(g\in E_8^\perp\); its constant moment and the true
\(d\)-moments through degree 13 give every \(g\)-moment
through degree 14 by induction. These are the
[extended-band pool budgets](../erk16-width25-eighth-nine-seed-only-activated-extra/README.md).
At least one \(G_\alpha\ne0\), since zero pools on
sixteen labels with all actual \(g_i\ne0\) would
require at least thirty-two physical seeds. The
fourteen-degree moment window then forces every
\(G_\alpha\ne0\), by interpolation on at most
fifteen labels if any were missing.

Because the full annihilator is seed-supported,
any column prescribed on the physical seeds
and annihilating those seven restricted rows
does extend to an \(E_8\) vector (extend by
zero elsewhere and use the exact annihilator).
On the **uniform** seed columns, which may be
indexed by their value \(u(\alpha)\) on each
of the sixteen numerical fibres, the seven
conditions are precisely
\[
                   \sum_\alpha G_\alpha\alpha^j u(\alpha)=0
                                                   \qquad(0\le j\le6).
\]
They have rank seven by weighted Vandermonde
and \(G_\alpha\ne0\), so their kernel has rank
nine. All scalar polynomials through degree
eight belong to this kernel by the paid
fourteen moments, and are independent on the
sixteen distinct values. Thus the uniform
part of the full \(E_8\) restriction is **exactly**
those scalar degree-eight polynomial evaluations.
This does not claim that every seed-restricted
\(E_8\) column is uniform at the extra physical
site.

## 2. The actual numerator lifts contradict that equality

In either form the actual polynomial fit
\(D(y_i)w_i=Q_w(y_i)\) is uniform after division
by the nonzero \(D(y_i)\) at the seeds.
The two true degree-five basis lifts \(w_0,w_1\)
have numerators \(Q_0,YQ_0\). In particular
\(Y^3w_1\in F_8\) by **three actual clock
marks**, and its seed trace in the two forms
is \(Y^4Q_0\) or \(Y^4Q_0/(Y-\xi)\),
respectively. No grade-eight polynomial
interpolation is used to manufacture that lift.

If \(D=1\), the trace \(Y^4Q_0\) has degree
exactly nine by the paid degree-five base
bound. It is uniform, hence would agree
with a degree-eight polynomial on sixteen
different labels, a contradiction.

If \(D=Y-\xi\), the uniform seed trace
\(Q_0/(Y-\xi)\) of the actual \(w_0\in F_5\)
already belongs to the degree-eight space.
Thus \(Q_0=(Y-\xi)P_8\) as polynomials,
by comparison through degree nine on the
same labels. This makes the first trace
and its consecutive first mark ordinary
polynomials through degree five, since
\(\deg Q_0\le5\). All fifth trace columns
are in their span. This contradicts the
[ordinary seed-polynomial exclusion](../erk16-width25-eighth-nine-seed-only-sixteen-physical/README.md).
The argument uses no zero pool and excludes
only the two extended forms at sixteen labels.
