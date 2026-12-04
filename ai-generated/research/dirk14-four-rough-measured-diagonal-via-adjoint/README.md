# Why the first measured diagonal is zero after four rough stages

**Theorem.** Consider the one-hidden DIRK prefix with a zero initial row, one hidden stage, four distinct rough stages with nonzero marks and a first nonorigin measured stage at clock $s$. Assume the genuine low actions specified below. Then the measured diagonal $d$ is zero. The fourth rough clock cannot be zero. The conclusion does not require nonzero measured-row taps to individual rough stages, the measured clock to differ from a rough clock, a nonsingular seven-stage reconstruction, or prescribed polynomial marks.

Consequently, if a quartic $P$ gives the rough marks up to one common scale, the scalar rule must satisfy $\int_0^s xP(x)\,dx=0$. This condition can be applied before looking for the individual early rough clocks. The [earlier seven-row proof](../dirk14-seven-row-four-rough-forward-inlet-rigidity/README.md) obtained zero diagonal on its regular reconstruction with nonzero final rough tap; here it follows without those regularity assumptions. The proof is algebraic and works over any ordered field, using polynomial antiderivatives rather than analytic integration. It is not a restriction on all DIRK tableaux.

## The measured row and the four-dimensional rough space

Suppose $A\mathbf1=\mathbf c$, $A\mathbf c=\mathbf c^{\odot2}/2$, $\mathbf h=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3$ is supported on the single hidden row and is nonzero there, and $\mathbf f=A\mathbf h$. On the four rough coordinates require $A\mathbf c^{\odot3}-\mathbf c^{\odot4}/4$ to be a constant multiple of $\mathbf f$, and $A\mathbf c^{\odot4}-\mathbf c^{\odot5}/5$ and $A\mathbf f$ each to be $\mathbf f$ times an affine polynomial in the clock, entrywise. The measured row integrates the scalar powers $1,X,\ldots,X^5$ on $[0,s]$ and annihilates $\mathbf h,\mathbf f,\mathbf c\odot\mathbf f$. Its hidden tap is therefore zero. Let $\rho$ be its row of four rough taps; then $\rho \mathbf f=\rho(X\mathbf f)=0$ on the rough coordinates. Let $D$ be the four-rough block of $A$ and $JV(x)=\int_0^x V(t)\,dt$.

The tap of any rough row to the unique hidden stage is proportional to its mark. The origin clock and mark vanish. Therefore the rough equations, paired with $\rho$, give
$$
 \rho D(X^j)=\rho J(X^j)\quad (1\le j\le4),\qquad \rho D\mathbf f=0 .
$$
Here polynomials inside $\rho$ or $D$ mean evaluation on the four rough sites. The hidden corrections are multiples of $\mathbf f$; every other correction is a multiple of $\mathbf f$ or $X\mathbf f$. These are precisely the terms that $\rho$ annihilates.

First suppose all four rough clocks are nonzero. There is a unique polynomial $F$ of degree at most four with $F(0)=0$ and the four prescribed rough marks. By linearity $\rho JF=\rho DF=\rho D\mathbf f=0$. The measured row integrates $F,XF,JF$, all of degree at most five and all vanishing at the origin. Its three quadrature equations thus read
$$
 \int_0^s F=dF(s),\qquad
 \int_0^s xF(x)\,dx=dsF(s),\qquad
 \int_0^s JF=d\,JF(s).
$$
The first two give $\int_0^s JF=\int_0^s(s-x)F(x)\,dx=0$. Substitution into the third gives **$d^2 F(s)=0$**. This argument still holds if $s$ equals a rough clock: both physical donor entries are kept, and $F$ at their common scalar abscissa is the same.

If $F(s)=0$, the first two equations force $\int F=\int XF=0$. Because $F$ vanishes at $0,s$ and is nonzero of degree at most four, it must be a nonzero scalar multiple of
$$
 X(X-s)(X^2-sX+s^2/5).
$$
Indeed divide out the two endpoint factors and solve the two successive moment equations on quadratics; their linear and constant coefficients are $-s,\,s^2/5$ times the leading coefficient. Equivalently, after scaling the interval to $[0,1]$, the moments of $X(1-X)$ are $1/6,1/12,1/20,1/30$. The same moment equations immediately exclude an interpolant of degree three or less. It remains to eliminate only this one quartic shape.

## The quartic exceptional shape cannot even realize the first three roughs

Scale the measured clock to 1 and let $N=X(X-1)(X^2-X+1/5)$. Write $x,xy,xz$ for the first three rough clocks in these units and divide their marks by the first one. By the [three-rough classification](../dirk14-three-rough-clock-classification-and-center-inlet-veto/README.md), also including its singular branches,
$$
 z=-y(y+1)/L,\quad p=y^3(y-2)/(1-2y),\quad
 r=y^3(y-2)(y+1)^2(5y^2-14y+5)/L^4,\quad L=y^2-4y+1.
$$
If the mark polynomial were proportional to $N$, we would need $N(xy)=pN(x)$ and $N(xz)=rN(x)$ with $xN(x)\ne0$. Clear the guarded denominators, divide both equations by $x$, take their primitive parts as polynomials in $x$, and eliminate $x$. The exact resultant in $y$, up to the factor $-1728/625$, is
$$
 y^6(y-2)^3(y-1)^3(y+1)(y^2-3y+1)^2
       (y^2-y+1)(5y^2-14y+5).
$$
The first four linear factors are zero marks or aliases; $y=-1$ would give $z=0$. The factor $5y^2-14y+5$ gives $r=0$, and $y^2-y+1>0$ in any ordered field. At each $y=(3\pm\sqrt5)/2$ the gcd of the two cubics in $x$ is $(x-(1/2\mp\sqrt5/10))^2$. These two potential first roughs are **zeros of $N$**, contrary to the required nonzero first mark. This rules out $F(s)=0$ and proves $d=0$ in the nonzero-rough case.

## A zero fourth rough is not a missing case

The first rough cannot have zero clock: its $X$ equation would kill the hidden tap and hence its mark. A zero second or third rough is excluded by the original moment equations in the [three-rough proof](../dirk14-three-rough-clock-classification-and-center-inlet-veto/README.md). Suppose the fourth is zero and now normalize the first rough clock to 1. Let the next two be $y,z$ as above, and $H=X(X-1)(X-y)(X-z)$. In the first-column normalization from the cited proof the rough block sends $X^j$, $1\le j\le3$, at a rough clock $q$ with relative mark $m$ to $JX^j(q)-mJX^j(1)$. Its fourth-moment target has the additional term $\eta m(q-1)$, with $\eta=-(y-1)^2/[10(y-2)]$. At the zero fourth site $H$ vanishes on every available rough donor. Since the fourth mark is nonzero, $\int_0^1 H+\eta=0$. Substitution gives
$$
 \int_0^1 H+\eta=
 \frac{y(y+1)(3y^2-7y+3)}{20(y-2)(y^2-4y+1)} .
$$
Thus only the two roots of $3y^2-7y+3$ remain.

Put $B=(X-1)(X-y)(X-z)$ and let $C$ be the quadratic interpolating the first three relative marks $1,p,r$. Write $e$ for the measured clock in this normalization. Scalar degree-five exactness and its annihilation of the clocked mark require
$$
 \int_0^e X(X-e)B(X)\,dX=0,\qquad
 B(e)\int_0^e X C(X)\,dX-C(e)\int_0^e X B(X)\,dX=0.
$$
The first integrand vanishes at every scalar donor. The second equation evaluates the quartic $X[B(e)C-C(e)B]$: it vanishes at both zero-clock stages and at $e$, and at each of the three remaining roughs it is $B(e)$ times the clocked mark. There is no division by $B(e)$, so measured/rough coincidences are covered. In each quadratic field specialization $y=(7\pm\sqrt{13})/6$, the gcd of these two polynomials in $e$ is exactly $e^3$. This contradicts $e\ne0$. All small resultant and gcd checks are reproduced by **python -B algebra.py** (SymPy); see [expected.txt](expected.txt).

Finally, for any quartic $P$ whose rough values give the marks up to a nonzero scale, apply the measured row to $XP$. The hidden tap and measured diagonal are zero, the origin contributes zero, and the remaining contribution is proportional to $\rho(X\mathbf f)=0$. As $\deg(XP)\le5$, this proves $\int_0^s xP(x)\,dx=0$ without any regularity assumption on an individual rough quadrature coefficient.
