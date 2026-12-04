# A twenty-stage two-hidden DIRK tableau of exact order twelve

The one-hidden quintic architecture is [excluded at order fourteen](../dirk14-interposed-measured-closes-quintic-one-hidden-chart/README.md). Here are **two distinct physical hidden stages**, thirteen rough stages and five measured stages, with a simple, rather than double, pole. The resulting real lower-triangular tableau has **exact ordinary order twelve**. It realizes a genuinely non-polynomial fourth forward direction at tree size seven; unlike its one-hidden predecessor, that direction satisfies both the ordinary and clocked signed-square conditions. It does not attain order thirteen or improve the unrestricted DIRK14 bounds.

## Start with actual physical rows

Use normalized clock $x=c/\ell$ and $\widehat A=A/\ell$. Use a zero origin followed by two independent trapezoidal stages at $r=1/3,s=2/3$. Write
$$
 h=\widehat A x^2-x^3/3,\qquad f=\widehat A h .
$$
We make $h$ supported on those two hidden rows; there $h_d=d^3/6$, $f_d=d h_d/2$. The first two roughs have clocks $1,1/2$. Their actual rows are interpolatory quadratures from zero to the current clock on all available sites through the diagonal (four, then five distinct nodes); their marks are $1/48,37/3840$. They fix a constant $k$ and affine polynomials $B,L,D$ such that, on weighted sites,
$$
 \widehat A x^3-x^4/4=kf,\quad \widehat A x^4-x^5/5=fB(x),\quad
 \widehat A f=fL(x),\quad \widehat A(xh)=fD(x).
$$
For any subsequent weighted site $t$ with trial mark $F$, the actual two hidden taps are uniquely determined by their actions on $h,xh$:
$$
 a_r=\frac{F(s-D(t))}{(s-r)h_r},\qquad a_s=\frac{F(D(t)-r)}{(s-r)h_s}
$$
in normalized coordinates. With those taps fixed, interpolate on the separate origin and the available rough coordinates. Apply $Jp(t)=\int_0^t p(x)\,dx$ plus the indicated additions to monomials of degree three and four; explicitly restore $a_r[v_r-p(r)]+a_s[v_s-p(s)]$ whenever the hidden input values differ from this polynomial. This computes the physical lower-triangular row, not a scalar profile without a tableau.

The third rough clock is the bracketed real root $y=1.1481611727427\ldots$ of $4875y^3-9546y^2+9007y-5136$. Its fourth degree scalar moment determines its mark; substitution in $\widehat A f=fL$ vanishes in the cubic algebra. At the fourth rough clock $13/125$ this marked equation is quadratic; choose its nonzero real root $-0.00019770156311264\ldots$. The source checks both original constraints in the resulting successive cubic and quadratic algebras as identities.

## A confluent fifth rough site and the scalar rule

The high targets at a rough site will be
$$
 \widehat A x^5-x^6/6=g U_3(x),\qquad \widehat A(xf)=g V_3(x),\qquad
 g=f/(x-\tau).
$$
For each of the four old rough sites, compute the two left-hand sides using its actual row. Interpolate their ratios to $f$ by cubics $U,V$, and let $N$ be the monic hull of these four sites. Then the uniquely matching cubics on the right are
$$
 U_3=(X-\tau)U-[X^3]U\,N,\qquad V_3=(X-\tau)V-[X^3]V\,N .
$$
At a fifth rough clock $t$ introduce the scalar $W=F N(t)/(t-\tau)$. The scalar fifth-moment correction is $F U(t)-[X^3]U\,W$, and the other high target is $F V(t)-[X^3]V\,W$.

For clarity about the apparent double root, put $H=XN$ and interpolate the old values of $f,xf$ on the origin and four roughs by quartics $m_f,m_t$. At the new site the interpolants are $m_f+(F-m_f(t))H/H(t)$ and $m_t+(tF-m_t(t))H/H(t)$. Acting by the specified scalar moments and the two actual hidden taps gives the original residuals for $\widehat A f$ and $\widehat A(xf)$ after multiplying by $H(t)$. Each is quadratic in $F$ plus an affine multiple of $W$. Subtracting $t$ times the first residual from the second cancels the $F^2$ and $FW$ terms, giving $a+bF+dW=0$. Substitute in the first residual. Its quadratic in $F$ has identically zero discriminant for this inlet, so an ordinary isolated-root numerical test on the unmodified two equations would be invalid.

The identity is exact, not based on a nearly zero discriminant. In **twoliteral.py** the residual coefficients before subtraction have degree at most eleven in $t$: the two interpolants' fixed quartics, the degree-five $H$, its degree-six primitive, the cubics and the affine hidden-tap coefficients give this bound directly in **fifth**. After subtraction the bounds are twelve; before taking the discriminant each quadratic coefficient consequently has degree at most twenty-three. The discriminant has degree at most forty-six. It vanishes exactly at 61 distinct rational inputs in the actual cubic-quadratic algebra; all rational differences are units, so this proves the polynomial identity. The coefficients needed for the double-root formula and the hidden-tap equation are checked nonzero on the final box. This yields the exact fifth mark $F$ and $\tau=t-FN(t)/W$ rationally in $t$ over that algebra.

The five rough marks now specify a genuine quartic $P_0$ by interpolation on their physical normalized sites. Set $P(c)=P_0(c/\ell)$. In physical coordinates let the three further measured internal sites be the roots of a monic cubic $M_3$. The other measured clocks are $0,1$. Require
$$
 \int_0^1 x(1-x) P(x)M_3(x) x^j\,dx=0\qquad(0\le j\le4).
$$
The first three linear equations give $M_3$; the last two give a strictly contracting two-dimensional interval solve for $t,\ell$. It proves $t=0.42254838816275\ldots$, $\ell=0.64130307868333\ldots$, $\tau=1.5234577654332\ldots$ in normalized coordinates. The quartet of virtual roots of $P$ and the three internal roots of $M_3$ are separately bracketed. All nine scalar nodes are real, simple and distinct with nonzero weights; both the nonzero quartic leading coefficient and $P(\ell\tau)\ne0$ are checked. The interpolatory rule on them is exact through degree thirteen by the five orthogonalities. Eight weighted nonorigin nodes in later arguments means these **four measured plus four virtual nodes**, not eight physical roughs.

## The physical support and causal completion

On thirteen distinct rough clocks with monic hull $G$ use $Q(c)=c/\ell-\tau$ and
$$
 f_i=P(c_i),\qquad g_i=P(c_i)/Q(c_i),\qquad
 b_i=\frac{\kappa Q(c_i)^2}{P(c_i)G'(c_i)} .
$$
Measured marks are zero and measured scalar weights are retained. The two hidden weights are zero. All roughs avoid the virtual roots and pole. The sixth rough, at physical stage nine, is found by a sign bracket on the *actual* ten-row determinant of eight old donor profiles, the new input profile, and its prescribed target profile. At normalized $0.4332336074258\ldots$ a nine-column minor is invertible; its row has genuine self-tap $0.08797374952\ldots$ in normalized coordinates. A nonorigin measured stage at physical stage ten gives ten independent forward donors. The ten inputs are
$$
 1,\ x,\ x^2,\ x^3,\ x^4,\ h,\ xh,\ f,\ x^5,\ xf.
$$
The two hidden corrections to each previously specified target are fixed by its actual first three rows and represented on $h,xh$ (the hidden abscissae differ). Later stages use the invertible ten-donor system.

To complete the support, supplement the six initial roughs by four extra real roughs with hull of all ten denoted $B$. At the four virtual sites interpolate the cubic taking values $-Q(z)^2/(\omega_zP'(z)B(z))$. Its three bracketed real roots complete the rough support; $\kappa$ is the inverse of its leading coefficient. The rough and virtual residues of $\kappa Q^2/(PG)$ are the physical rough weights and the negatives of the virtual weights. Because this rational function decays as $O(X^{-15})$, the transfer is exact for scalar monomials through degree thirteen. The chart also gives $bg\mathcal P_{10}=bg^2\mathcal P_7=0$ by the thirteen-node cardinal identity: the numerators on the roughs are $\kappa Q,\kappa P$, respectively.

Use $y=1-c$ now for the physical reverse coordinate. Enforce the seven complete reverse equations on $b,by,by^2,by^3,bg,by^4,bgy$ by the pinned triangular adjoint interpolation. In particular the correction in $by^2 A-by^3/3$ is a **nonzero** multiple of $bg$. The scalar rows have the ordinary reverse integral target and all corrections are $bg$ times polynomials, of successive maximal degrees $-1,-1,0,1,2,3,4$ (degree $-1$ means zero). Their discrepancies against the ten previously fixed forward inputs vanish by scalar integration and the cardinal moments just given. The seven-row correction therefore preserves the forward actions and lower triangularity. The source repeats all ten forward and seven complete reverse equations on the final physical tableau.

## What the extra direction buys, and what order actually follows

For a prospective order-fourteen completion in this chart, any zero-model tree combination $v$ through grade six must vanish against $b\mathcal P_7,bg\mathcal P_4,bgf$ (actual context costs at most seven). The zero origin gives $v_0=0$; the two hidden entries carry zero weight. On thirteen distinct roughs the five marked equations force $Qv=H$ there for some polynomial of degree at most seven: this is the complement of the degree-four evaluations under the cardinal pairing. The $bgf$ test is then automatic, as its numerator is $P H$ of degree at most eleven. For the eight scalar tests, sum the residues of $\kappa QH X^j/(PG)$ for $0\le j\le7$. The numerator has degree at most fifteen, denominator seventeen; there is no residue at infinity. The five physical measured weights and virtual residue matching reduce the tests to eight equations on the **eight distinct nonorigin scalar nodes**. Hence each mass is zero by the square Vandermonde matrix. Every measured nonorigin entry is zero and $H$ vanishes at all four virtuals. Thus $H=Pp_3$ and the full kernel on the seventeen weighted nonorigin coordinates is $g\mathcal P_3$. This argument also tolerates a measured/rough abscissa coincidence, since their contributions are separate physical masses. The two rough square moments for any such vector vanish even without further tuning: their numerators $\kappa P X^k p_3^2$, $k=0,1$, have degree at most eleven. The present tableau *realizes* the extra direction: $U_3(\tau)\simeq-0.429207194500\ne0$, so its actual $\widehat A x^5-x^6/6$ is not merely $f$ times a quadratic on the roughs.

The rooted-tree recurrence puts the actual size-at-most-seven columns in $\mathcal P_6(x)+g\mathcal P_3(x)+\operatorname{span}(h,xh)$. At cost four the weighted defect is a multiple of $f$; at cost five it belongs to $f\mathcal P_1$; at cost six it belongs to $g\mathcal P_3$. Any product involving a hidden column remains hidden. Impose the extra projection $(bgy^2)^\top A=0$ on this thirteen-dimensional space. It already holds on the ten inputs by the cardinal identities; only $x^6,x^2f,g$ remain. Choose a correcting column on the final eight stages annihilated by the seven complete rows and paired to $1$ by $bgy^2$. Choose the correcting row on the first thirteen stages to kill the ten inputs and cancel the three remaining projected residuals. Both square restrictions are invertible. The sole overlap is the permitted diagonal at stage thirteen. This rank-one correction is made on the actual tableau.

For trees through order twelve, follow the unique child of size greater than six, if any. Before applying $A$ at such a child at most four vertices have already been spent. The complete reverse equations cover all row extensions except $bgy^2$ at cost four; in this case the child has size seven, exactly the paid projection. The resulting actual left rows are scalar polynomials of degree at most the cost, with marked part $bg\mathcal P_0,bg\mathcal P_2,bg\mathcal P_4$ at costs three, four, five. Multiplication by a small marked factor first costs four and introduces $f=Qg$, consistent with these ranges. When all children have size at most six, use the proved forward forms above. With a scalar row, one marked factor has maximum total multiplier degree eight on $bg$ (cost-six $g\mathcal P_3$ and five additional clocks); two marks have degree at most five on $bg^2$. With a marked left row the largest second-mark degree is seven, from cost-five $bg\mathcal P_4$ against cost-six $g\mathcal P_3$. The remaining case of three marks is cost-three $bg$ against two cost-four $f$ factors: $bgf^2$ has cardinal numerator $\kappa P^2 Q$ of degree nine and therefore also vanishes. Hidden parts are invisible. Scalar parts are exact by scalar integration. This proves all order-twelve equalities analytically.

Run **python -B replay.py** and **python -B export.py** (Python 3, python-flint 0.9.0). [Original replay](expected.txt): 7,813 trees through twelve, worst residual enclosure below $7.7\cdot10^{-74}$; 5,900 original size-thirteen residuals separated from zero, first approximately $5.48379\cdot10^{-7}$. The [tableau](tableau.tsv) displays outward enclosures of $c,b,A$; the formulas and certified real choices specify the exact coefficients. This is not a Lean-native verification, an order-fourteen method, or a new unrestricted stage bound.
