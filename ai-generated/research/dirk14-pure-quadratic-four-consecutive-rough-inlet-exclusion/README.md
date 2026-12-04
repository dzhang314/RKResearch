# A pure quadratic marked profile cannot support four consecutive rough stages

The conclusion does not require a particular scalar quadrature or a double-pole formula. Consider a real lower-triangular tableau whose first rows have clocks $0,r,1,x,y,z$, after rescaling the first rough abscissa to $1$. The first row is zero, $r$ is the single hidden stage, and $1,x,y,z$ are four distinct rough abscissae with nonzero marks. Use entrywise powers and products. Assume the genuine equations $A\mathbf1=c$, $Ac=c^2/2$, $h=Ac^2-c^3/3$ supported on the second stage, and $f=Ah$. On these rough coordinates impose
$$
 Ac^3-c^4/4=kf,\quad Ac^4-c^5/5=fB(c),\quad Af=fL(c),
 \qquad Ac^5-c^6/6=fU(c),\quad A(cf)=fV(c)
$$
where $k$ is constant, $B,L$ are affine, and $U,V$ are quadratic at most. **No such fourth rough stage exists.** Earlier hidden abscissae may coincide with later rough abscissae. No positivity assumption is made on coefficients or order of the abscissae. The first row is zero, not just of zero abscissa. This says nothing by itself about a method whose first measured stage interposes among the four roughs.

In the [quintic chart](../dirk14-quintic-both-squares-forbid-fourth-forward-direction/README.md), the degree bounds are necessary rather than optional once the genuine hypotheses above are in force. Indeed multiply any lower-grade zero-model defect by enough clock powers to reach grade six. If its grade is $j\le6$ and its rough values are $f p_2(c)$, the resulting values must again equal $f$ times a quadratic at fourteen distinct nonzero-mark sites. The compared polynomials have degrees at most eight, hence agree identically. This gives a zero weighted defect in grades at most three, a constant times $f$ in grade four, an affine multiple in grade five, and a quadratic multiple in grade six. Thus a size-seven fourth direction cannot be hidden by retuning the first four original rough rows.

## Use the original causal equations, not a formal interpolation at the hidden clock

Write $Jp(t)=\int_0^t p(x)\,dx$. The hidden stage is necessarily trapezoidal, so $h_r=r^3/6$ and $f_r=r h_r/2$. A rough tap on this stage equals $f(t)/h_r$ from the definition of $f$. At a new rough stage, interpolate any input's values on the previous rough clocks, the origin, and the new clock (assumed distinct for this calculation); denote its interpolating polynomial by $I$. If $I$ has degree at most four the true action is
$$
 JI(t)+f(t)\left(k[X^3]I+B(t)[X^4]I+
             \frac{v_r-I(r)}{h_r}\right).
$$
This formula keeps the separate physical hidden tap and does **not** require its clock to be distinct from the roughs.

The first two roughs fix $f_1,f_x,k,B,L$. At the first rough, $r=0$ cannot give a hidden mark and $r=1$ would require the same two-node row to integrate $X$ and $X^2$ at $1$, which is impossible. More generally an initial rough at zero cannot have a nonzero hidden tap by the $X$ equation, so the normalization is legitimate. For the second rough, the scalar equation for $X(X-1)(X-x)$ gives $f_x[H(r)/h_r-k]=JH(x)$. Its left coefficient has factors $r-1,2x-1$ and the right side has factors $x^3(x-2)$. Hence $x=1/2$ cannot occur, $x=2$ would have zero mark, and $x=0$ gives a zero mark as well (also directly from the first two scalar moments). $x=1$ repeats the first rough.

At the third rough let its mark be the variable $F f_1$ and $H=X(X-1)(X-x)(X-y)$. Its scalar equation is linear in $F$, and its marked equation $Af=fL$ is quadratic. Eliminating $F$ *before dividing by its scalar coefficient* gives, up to a nonzero rational scalar,
$$
 (x-2)y^4(y-1)^2(x-y)^2
 \big((x^2-4x+1)y+x^2+x\big)^2.
$$
At distinct nonzero roughs this forces $y=-x(x+1)/(x^2-4x+1)$. The pole $x^2-4x+1=0$ cannot also satisfy $x(x+1)=0$. The value $x=-1$ aliases $y=0$. If the third rough were at zero, applying the original $X^3$ rule to $X(X-1)(X-x)$ forces $H(r)/h_r-k=0$ and thus the already impossible $x=1/2$; no division by the aliased zero clock is used here.

The third-stage scalar equation determines its normalized mark except at $x^2-3x+1=0$. At **both** these Lobatto parameters the remaining original marked quadratic has nonzero leading coefficient and zero discriminant, and its one double root equals the continuous rational formula for $f_y/f_1$. Thus no exceptional free mark was lost. The numerator of that formula contains $5x^2-14x+5$; at those parameters the third mark vanishes and is not rough.

## The fourth original row cannot satisfy its three equations

The three genuine early values determine $U,V$ by quadratic interpolation. At $z$ let $F=f_z/f_1$. For a new nonzero abscissa the scalar condition for $Ac^5$ has the form $a_0+D F=0$. The two original conditions for $Af$ and $A(cf)$ are quadratics $K_0(F)=K_1(F)=0$. Their normalized coefficients do not depend on $r$. The replay derives these equations directly with the preceding hidden-tap formula; no guessed model of the seventh-size profiles is used.

* If $D\ne0$, substitute $F=-a_0/D$ in the two quadratics. After removing $z=0,1,x,y$, their remaining factors are a linear and a quadratic polynomial in $z$, each of degree six in $x$. Their resultant, up to a nonzero rational constant, is
$$
 x^2(x-1)^2(x+1)^2(x-2)^3(2x-1)^3(x^2-4x+1)^3 .
$$
Every factor is a previously ruled-out alias, zero-mark case or impossible shape; none is a fresh fourth row.

* If $D=0$, never divide by it. Eliminate $F$ from the two original marked quadratics instead. After the same aliases and earlier exceptional $x$ values their resultant has just $x^2-x+1>0$ and a polynomial $J(x,z)$ linear in $z$ and quartic in $x$. Its $z$ coefficient and constant term are coprime over $\mathbb Q[x]$. Thus $J=0$ gives a single rational $z$. Substituting this $z$ into $D$, the only new numerator factor is $x^2-3x+1$. At each such root the numerator of $z-y$ vanishes, with nonzero denominator: it is again the third rough abscissa. This dispatch treats the simultaneous vanishing of $a_0,D$ and does not assume that either original marked quadratic has a nonzero leading coefficient.

* If the fourth rough abscissa is zero, use the actual two scalar moments on $H=X(X-1)(X-x)(X-y)$ and $XH$ rather than interpolating two rows at zero. Only the hidden tap can contribute; the integral targets at zero vanish. After canceling the nonzero fourth mark the two necessary equations are
$$
 H(r)/h_r=k[X^3]H+B(0),\qquad
 rH(r)/h_r=k[X^2]H+B(0)[X^3]H+U(0).
$$
Their numerator gcd has only $x,x+1,r-1$, all already excluded. This last argument remains valid with an additional measured donor at an abscissa of one of $0,1,x,y$.

Run **python -B replay.py** with Python 3 and python-flint 0.9.0. [Exact transcript](expected.txt). The source pins the [previous low-rough inlet](../dirk14-seven-row-four-rough-forward-inlet-rigidity/README.md) and independently forms the new equations over $\mathbb Q(r,x,y,z,F)$. This is an algebraic exclusion, not a Lean-native result or an unrestricted width-twenty lower bound.
