# Five free parameters for the ninth donor row; a second real rank-preserving pilot

Keep the first **eight** physical rows of either [radical-clock donor](../dirk14-degree-seven-cauchy-zero-whole-pool-radical-five/README.md). A ninth lower-triangular row retaining \(\dim F_6=4\) has five genuinely free real parameters; the remaining entries are obtained by one fixed linear solve. Retaining also \(\dim F_7=5\) is far more restrictive: its abscissa can take **at most 24 values**. At the original exceptional abscissa there are **exactly two** such physical rows in each seed. The first is the published pilot, with negative diagonal. The other has positive diagonal in \((0.20882,0.20883)\) and also supports a nonsingular degree-four decoder. Both pass an independent replay of the original rooted trees through size seven. These are nine-row donor prefixes, not complete methods or stage-count bounds.

Here \(F_n\) is the span of the genuine stage defects through size \(n\), as in the [four-profile criterion](../dirk14-degree-nine-four-measured-ninth-conditions/README.md). Write \(C=\operatorname{diag}(\mathbf c)\) and put
\[
 \boldsymbol\rho_k\coloneqq A\mathbf c^{\odot k}-\mathbf c^{\odot(k+1)}/(k+1),
 \qquad \mathbf h\coloneqq\boldsymbol\rho_2,\qquad\mathbf t\coloneqq\boldsymbol\rho_4. \tag{1}
\]

## The four constraints through size six

On the fixed eight rows \(\boldsymbol\rho_1=0\). The successive defect spaces through sizes four, five, six and seven have respective bases obtained by stopping the following list after one, two, four and five entries:
\[
 \mathbf h,\quad C\mathbf h,\quad C^2\mathbf h,\quad\mathbf t,\quad C^3\mathbf h. \tag{2}
\]
These are the [previous rank statements](../dirk14-fourteen-old-degree-nine-seven-measured/README.md) restricted to eight rows; the replay checks invertible minors at all the dimensions used. Consequently the coefficients of two linear polynomials \(a,b\), a quadratic \(d\), and a scalar \(d_*\) in the following old identities are determined uniquely:
\[
 A\mathbf h=a(C)\mathbf h,\qquad \boldsymbol\rho_3=b(C)\mathbf h,\qquad
 A C\mathbf h=d(C)\mathbf h+d_*\mathbf t. \tag{3}
\]

A ninth row preserves \(\dim F_6=4\) **if and only if** it preserves \(\boldsymbol\rho_1=0\) and the three equations (3). Necessity follows because restriction from the new \(F_6\) to the old \(F_6\) then has zero kernel. For sufficiency, under \(\boldsymbol\rho_1=0\) the first defect is \(\mathbf h\), at size four. At size five the possibilities, besides clock multiples, are \(A\mathbf h\) and \(\boldsymbol\rho_3\). At size six, equations (3) reduce their clock and unary extensions to (2); the only additional scalar primitive is \(\boldsymbol\rho_4\). No size-six tree can contain two copies of the cubic defect. This directly covers branching trees as well as extensions.

Let \(y,\sigma,H,T\) be respectively the new abscissa, diagonal, \(\mathbf h\) entry, and \(\mathbf t\) entry. Choose these values and the coefficient of the sixth old stage **arbitrarily**. In the eight old coordinates prescribe the row action on
\[
 \mathbf1,\quad\mathbf c,\quad\mathbf c^{\odot2},\quad\mathbf c^{\odot3},
 \quad\mathbf c^{\odot4},\quad\mathbf h,\quad C\mathbf h. \tag{4}
\]
The full-row targets (before subtracting the diagonal contribution) are
\[
 y,\quad y^2/2,\quad y^3/3+H,\quad y^4/4+b(y)H,\quad
 y^5/5+T,\quad a(y)H,\quad d(y)H+d_*T. \tag{5}
\]
Subtract \(\sigma(1,y,y^2,y^3,y^4,H,yH)\) and the contribution of the freely selected sixth old stage. On the seven other columns (4) is invertible in both original seeds. Thus the remaining seven row entries are uniquely determined for **every** real parameter tuple; conversely that tuple can be recovered from the row. There are no hidden nonlinear gate conditions at size six.

## What changes at size seven?

At size seven the further columns to check are
\[
 C\mathbf t,\quad \mathbf h^{\odot2},\quad A C^2\mathbf h,\quad A\mathbf t,\quad \boldsymbol\rho_5, \tag{6}
\]
in addition to the new basis direction \(C^3\mathbf h\). Indeed extension applies \(A\) to the four columns of \(F_6\), clock multiplication adds powers already listed or \(C\mathbf t\), and the only nonlinear new product is \(\mathbf h^{\odot2}\). Hence retaining rank five is equivalent to retaining the five unique old expansions of (6) in the five columns of (2). Otherwise the rank is six, since only one coordinate was appended.

In particular the first two old expansions have the forms
\[
 C\mathbf t=p(C)\mathbf h+\tau\mathbf t,\qquad
 \mathbf h^{\odot2}=s(C)\mathbf h, \tag{7}
\]
where \(p,s\) have degree at most three. The second equation follows pointwise from the actual old construction: \(h_i=0\) or \(h_i=s(c_i)\), with
\(s(y)=\lambda^3\mu[16-120(y/\lambda)+240(y/\lambda)^2-140(y/\lambda)^3]\)
and the original scale and amplitude. Thus rank five requires
\[
 (y-\tau)T=p(y)H,\qquad H\bigl(H-s(y)\bigr)=0. \tag{8}
\]
For \(y\ne\tau\), either \(H=T=0\), or \(H=s(y)\) and \(T=p(y)s(y)/(y-\tau)\). The other three equations in (6) are now **affine in the diagonal and the free sixth-stage coefficient**: their old parts are given by (4)–(5), while their diagonal parts involve only the already specified \(H,T,y\). Their three augmented columns must have zero determinant. They give nonzero polynomials of degrees 10 and 14 on the two branches, respectively, after clearing the indicated denominator. The second polynomial vanishes at \(\tau\) because its entire free-sixth-stage coefficient column contains \(y-\tau\). The exceptional clock is therefore already counted in the upper estimate \(10+14=24\). We do not assert that every polynomial root is realizable.

## The exceptional clock really has a second pilot

At \(y=\tau\), \(p(\tau)>0.57\) in both seeds, so (8) forces \(H=0\) while leaving \(T\) free. This is the original ninth abscissa: the old pilot satisfies (8), its \(H\) is separated from \(s(y)\) and hence zero, and its \(T\) is nonzero. The equations for \(AC^2\mathbf h\) and \(\boldsymbol\rho_5\) determine the diagonal and the free coefficient as affine functions of \(T\), with a two-by-two determinant of absolute value greater than \(6\cdot10^{-6}\). The \(A\mathbf t\) equation then contains the product \(\sigma T\) and is a true quadratic, with leading coefficient between 63 and 64 and discriminant between 0.067 and 0.069 in the replay's normalization. It has exactly two real roots. The smaller gives the original row (checked entry by entry); the larger gives an alternative physical row with \(T\in(0.00413,0.00416)\) in each seed. The outward replay separately verifies its scalar degree-four decoder and all 85 original stage profiles through size seven. No high-grade completion is inferred; the second pilot and the five-parameter rank-six branch require their own later-stage and output checks.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
