# The first three rough DIRK rows: an exact classification and a fixed-center exclusion

The [fourteen-cut spectral center](../dirk14-four-rough-spectral-center-fourteen-cuts/README.md) has compatible physical supports but did not supply the early rough rows. At that particular $s=4/7$ center these rows and the first nonorigin measured stage are **incompatible for every choice and ordering of four distinct roughs**. The obstruction does not depend on the hidden clock or the pole. The first three rough rows alone are realizable: there are six ordered clock triples, but none can be extended by a fourth rough followed by the required measured stage at $s$. This does not exclude other centers, other forward spaces, or any unrestricted order-fourteen DIRK stage count.

## Normalize the first rough clock, not the hidden clock

The prefix starts with a zero origin, a hidden stage, then the rough stages. Assume the hidden defect $h=A c^2-c^3/3$ is supported on that single stage and nonzero there; $f=A h$ equals a nonzero constant times a fixed quartic $P(c)$ on the roughs. The required low actions there are $A c=c^2/2$, $A c^2=c^3/3$, $A c^3-c^4/4$ a constant multiple of $f$, and $A c^4-c^5/5$ and $A f$ each $f$ times an affine polynomial in $c$. Products and powers of stage vectors in this paragraph are componentwise. The measured row later must integrate scalar polynomials up to degree five and annihilate $f,c f,h$. These are specific hypotheses of the proposed construction, not universal order conditions on early individual stages.

Let $x\ne0$ be the first rough clock. It cannot be zero if $P(0)\ne0$: the two scalar moment conditions at that stage force the only possible preceding nonzero-clock tap, to the hidden stage, to vanish, giving $f=0$. Scale all clocks by $x$ and the matrix by $1/x$. Denote the now normalized first three rough clocks by $1,y,z$ and their marks divided by the first mark by $1,p,r$. Their physical positions are stages 3, 4, 5. The hidden tap of every rough stage is proportional to its mark because $h$ is supported at one coordinate. Removing the hidden and origin columns therefore gives a rough lower-triangular block with constant marked correction in powers $1,2,3$, affine marked correction in power 4, and affine output for the marked input after division by that mark. Subtract its first diagonal times the outer product of the normalized mark column and the first rough coordinate row. This changes each target only by a constant multiple of the mark, leaves lower triangularity, and sets the first row to zero. Denote this auxiliary block by $D$.

At a rough site $q$ with relative mark $m$, write $I_q(V)=\int_0^q V(t)\,dt-m\int_0^1 V(t)\,dt$. Reading the first row fixes the constants: $D$ evaluates $I_q(t^k)$ for $k=1,2,3$. Its fourth-power output is $I_q(t^4)+\eta m(q-1)$ and its marked output is $\zeta m(q-1)$ for fixed $\eta,\zeta$. This reduction makes it explicit why varying the hidden clock supplies no missing freedom in these tests.

## Two exact eliminations

At row two, the polynomial $t(t-1)(t-y)$ vanishes at both available rough donors. Therefore
$$
 (1-2y)p=y^3(y-2).
$$
Neither $y=1/2$ nor $y=2$ is admissible since marks and the first clock are nonzero. A repeated first clock is outside this distinct-rough chart; $y=0$ would force $p=0$. The second auxiliary row and both affine slopes are
$$
 (D_{21},D_{22})=\frac{y-1}{2(2y-1)}(y^3,y),\qquad
 \eta=-\frac{(y-1)^2}{10(y-2)},\quad
 \zeta=\frac{y^2-4y+1}{2(y-2)(2y-1)} .
$$

At the third rough stage put $B=t(t-1)(t-y)(t-z)$. The fourth-power requirement gives $I_z(B)+\eta r(z-1)=0$. Let $T$ be the cubic taking values $0,1,p,r$ at $0,1,y,z$ respectively. The marked condition is $I_z(T)=\zeta r(z-1)$. A third rough at zero would already violate the cubic moment, since $t(t-1)(t-y)$ vanishes at all its donors, while $r\int_0^1 t(t-1)(t-y)\,dt=r(2y-1)/12\ne0$. The other repeated rough clocks are excluded by the chart.

The fourth-power equation is linear in $r$. Up to a nonzero factor its coefficient is
$$
 H=4y^2z+y^2-13yz+y+4z .
$$
When $H\ne0$, substitute its unique value of $r$ into the marked equation. The original residual is exactly
$$
 \frac{3z^3(y-z)(z-1)\,[z(y^2-4y+1)+y(y+1)]^2}{(2y-1)H^2}.
$$
The square, not a rounded double root, forces
$$
 z=-\frac{y(y+1)}{y^2-4y+1},\qquad
 r=\frac{y^3(y-2)(y+1)^2(5y^2-14y+5)}{(y^2-4y+1)^4}.
$$
The denominator of $z$ cannot vanish in this branch since then $y(y+1)$ would vanish as well.

If $H=0$, the constant coefficient of the same equation must vanish. Their exact resultant in $z$ is
$$
 -18y^4(y-2)(y+1)^3(2y-5)(5y-2)(y^2-3y+1).
$$
For $y=-1,5/2,2/5$ the third clock is respectively $0,y,1$, all excluded. For $y=(3\pm\sqrt5)/2$ the coefficient of $r$ forces $z=(5\pm\sqrt5)/2$; the remaining marked equation is a nonzero constant times $(r-(5\pm5\sqrt5)/2)^2$. These values agree with the displayed rational formulas, whose denominators do not vanish there. Zero and 2 were already handled. **classification.py** checks each identity symbolically including both exceptional real branches. Conversely the regular substitution makes both original equations vanish; the separately checked exceptional pairs do so too.

## Test every triple at the spectral center

For the specific monic quartic $P(X)=\sum p_jX^j$, physical clocks $x,xy,xz$ require $P(xy)=pP(x)$ and $P(xz)=rP(x)$. The two equations are quartics in $x$. With $L=y^2-4y+1$, $Z=-y(y+1)$ and $R=y^3(y-2)(y+1)^2(5y^2-14y+5)$, their coefficients before division by common powers of $y-1$ are
$$
 p_j[(1-2y)y^j-y^3(y-2)],\qquad p_j[Z^jL^{4-j}-R].
$$
Take their resultant in $x$ with symbolic independent $p_0,\ldots,p_4$. **roughresformal.py** uses exact integer multivariate polynomials. Apart from a nonzero numerical factor, the result is
$$
 p_0p_4\,y^{12}(y-1)^6(y+1)^2(y-2)^4(2y-1)^4\,U(y),
$$
where $U$ has degree 16 and 198 monomials before specialization. The removed $y=-1$ would give the inadmissible $z=0$ in the regular formula as well. No admissible clock ratio has been divided out.

**fixedroughveto.py** specializes $U$ to the certified real center, isolates all 16 simple complex roots using outward complex balls, brackets six real sign changes, and separates the imaginary parts of all other ten from zero. At each real root both quartics retain degree four; Euclidean division ends in a linear remainder with nonzero leading coefficient, fixing $x$ uniquely. Since the resultant is zero, this is their common root (not an inference from a tiny residual). None of its three marks vanishes. Up to interchange of the first two clocks the physical triples are approximately
$$
 (0.02728653,-22.15118608,-0.02711925),\quad
 (0.15443928,0.05568689,0.24261902),\quad
 (0.38300547,0.14523241,0.53703536).
$$

These are actual three-rough prefixes, not only formal roots. In normalized coordinates choose the hidden trapezoid clock $2/3$. Its defect is $h_2=4/81$. On a rough row of relative mark $m$ use tap $3m/4$ to the hidden stage, the above auxiliary weights on the roughs, and the residual row sum to the origin. For the third rough the three powers $1,2,3$ uniquely determine the weights on its three distinct nonzero rough donors. This gives $f=m/27$ on each rough, $A c=c^2/2$, $A c^2=c^3/3$, $A c^3=c^4/4-3f/4$, $A c^4=c^5/5+m[-7/135+\eta(c-1)]$, and $Af=f[1/3+\zeta(c-1)]$. Multiplying the normalized matrix and clocks by $x$ gives the physical prefix. The source checks those original rows for all six branches.

To add an arbitrary fourth rough clock $w$ before a measured stage at $s$, let $V$ be the monic hull of the three physical rough clocks and $B=(X-w)V$. The necessary marked quadrature equations of the predecessor are $\Lambda_0(B)=\Lambda_s(B)=0$, where
$$
 \Lambda_0(B)=P(0)\int_0^s(s-X)B-B(0)\int_0^s(s-X)P,\qquad
 \Lambda_s(B)=P(s)\int_0^s XB-B(s)\int_0^s XP.
$$
Necessity even permits the fourth rough to coincide with either measured endpoint: apply scalar degree-five exactness to $(s-X)(B(0)P-P(0)B)$ and $X(B(s)P-P(s)B)$. They equal the corresponding marked data times constants at every donor, and vanish at the measured endpoints, without dividing by $B(0)$ or $B(s)$. The single hidden tap is zero because the measured row annihilates $h$. A necessary condition eliminating $w$ is therefore
$$
 \Lambda_0(V)\Lambda_s(XV)-\Lambda_s(V)\Lambda_0(XV)=0 .
$$
For the three unordered-prefix cases these determinants are enclosed near $-2.2157612\cdot10^{-8},-1.7841249\cdot10^{-15},+4.7604070\cdot10^{-16}$ respectively. All six ordered branches are excluded without assuming a nonzero individual linear coefficient or choosing a fourth-rough row. This excludes only this spectral center in the stated architecture, not the one-parameter spectral family or general width 20.

Run **python -B fixedroughveto.py** with python-flint, SymPy and the pinned sibling packets. See the [replay](expected.txt). This is an algebraic proof with an interval computation over a specified real coefficient tuple, not a Lean-native theorem.
