# Two hidden stages, one causal integral, and a real twenty-stage DIRK tableau of order thirteen

The [two-hidden order-twelve construction](../dirk14-two-hidden-simple-pole-real-order-twelve/README.md) can be lifted to **exact order thirteen**. There are ten genuine forward actions, seven complete reverse actions of the required degrees, and two projected actions on a thirteen-dimensional space. A naive rectangular correction would have one forbidden upper entry. A separate continuous integral, enforced on the front of the tableau, makes that entry *exactly zero*. The physical tableau is not order fourteen.

## Let the fourth rough clock vary

Retain the physical normalized prefix $0,1/3,2/3,1,1/2,y$, with the same independent hidden trapezoidal rows and the same cubic third rough $y$, but now the fourth rough clock $a$ is unknown. The following fifth rough has normalized clock $t$. At the fourth site the original quadratic gives its actual mark; at the fifth the original quadratic in the mark after eliminating the correction $W$ has a *double* root. The previous calculation at fixed $a=13/125$ is not enough when $a$ varies. **variable_identity.py** works over the rational function field $\mathbb Q(a)$, adjoins the cubic $y$, then the quadratic fourth mark with its actual $a$-dependent coefficients. It constructs the same physical rows and tests the fifth-mark discriminant at the **47 distinct rational values $2,\ldots,48$ of $t$**, identically in $a$.

Here is the degree audit. The two residuals are first multiplied by the monic fifth-degree hull of the old scalar donors. Their coefficient functions in $t$ involve that hull and its primitive, quartic interpolants and their primitives, the cubics of the high corrections, and affine hidden taps. In the displayed function **fifth** in the predecessor, each coefficient of $1,F,F^2,W,FW$ has degree at most eleven; the subtraction $K_1-tK_0$ raises this bound to twelve. Its $F^2$ and $FW$ coefficients cancel. Multiplying out the one affine substitution for $W$ therefore gives a quadratic in $F$ with coefficient degrees at most $11+12=23$. The discriminant degree is at most 46. All 47 evaluations vanish identically over the actual coefficient algebra, proving the polynomial identity. No finite-field inference or floating discriminant is involved. At the chosen real point the denominators of the double-root and $W$ formulas are certified nonzero. Consequently the actual fifth mark and pole are rational in $t$ over the inlet algebra even while $a$ varies.

The scalar construction is as before: the five prescribed rough marks determine the quartic $P$ in physical clock $c=\ell x$; the three further measured sites are the roots of a cubic $M_3$, with $0,1$ also measured. The original scalar rule is exact through degree thirteen by $X(1-X)P M_3\perp\mathcal P_4$ on $[0,1]$. Let $Q(c)=c/\ell-\tau$ and $f=P$, $g=P/Q$ on all roughs; both marks vanish on measured coordinates. The first two remaining scalar orthogonalities and the sixth-rough/ninth-physical-row minor from the original ten forward targets give three equations on $(a,t,\ell,t_9)$. We now describe the fourth one.

## The chronological obstruction is one integral

The first twelve physical stages will be the origin, two hidden stages, six roughs, and all three nonorigin internal measured sites. The last eight comprise seven other roughs and the terminal measured stage at $1$. The actual space $V_7$ of weight vectors through tree size seven is spanned by $\mathcal P_6(c),g\mathcal P_3(c)$ and the two hidden columns. Indeed the ten forward identities give inclusion; $f,cf,c^2 f$ are actual zero-model columns and the high correction $gU_3$ has $U_3(\tau)\ne0$ in normalized coordinates. The two hidden columns $h,xh$ are independent. The forward minor below verifies the independence of the displayed thirteen columns.

Seek a nonzero vector in $V_7$ whose **first twelve** components vanish. At the measured rows its scalar polynomial component must vanish, so put $p=X M_3(X)R_2(X)$ with monic quadratic $R_2$. At the six early roughs impose $p(c_i)+g_i q_3(c_i)=0$. These six equations determine the other two coefficients of $R_2$ and the four coefficients of $q_3$. The two hidden entries can be made zero using the two hidden columns. This gives the desired nonzero vector $v$ with scalar model $p$. The reverse scalar row we need is also forced. A combination $b(\pi(1-c)+g\rho(1-c))$ with $\deg\pi\le5,\deg\rho\le2$ vanishing on the last eight must satisfy
$$
 Q(X)\pi(1-X)+P(X)\rho(1-X)=0
$$
on their seven distinct rough clocks. The degree is at most six, so this is a polynomial identity. As $P,Q$ are coprime, the remaining freedom is an affine common multiplier. Vanishing at the nonzero-weight terminal $1$, where $P(1)\ne0$, reduces that to a single line. Use
$$
 r=b(1-c)P(c)-bg(1-c)Q(c).
$$
It is supported only on measured coordinates and vanishes at the terminal. Its last possibly nonzero entry, at the twelfth stage (the third internal measured site), is nonzero.

For a lower-triangular $A$ we necessarily have $r A v=0$: the two supports are on opposite sides of the cut. The desired order-thirteen evaluations give the same expression the scalar value
$$
 \int_0^1 p(x)\int_x^1(1-s)P(s)\,ds\,dx .
$$
In fact the scalar reverse model of $r$ is $(1-s)P(s)$ and its marked part has zero model. Every complete or projected forward/reverse correction needed here pairs to zero by the proved cardinal moments; the scalar polynomial pairings are exactly the ordinary integral by the degree-thirteen scalar rule. We impose the vanishing of this integral as the **fourth independent input equation**, not an implied numerical fit.

The four-variable derivative enclosure in **fourgeo.py** proves a strict contraction at
$$
 (a,t,\ell,t_9)\simeq(0.102476140944,0.412415170193,0.648302226667,1.342717458422).
$$
Its determinant is approximately $-3.62\cdot10^{-16}$, separated from zero. The original hidden, mark, donor, and quintic/hull denominators used by the calculation are all retained. The quartic is nonzero at the true pole, its four real virtual roots are separately bracketed, and the three internal measured roots are real and distinct from them.

## Realize the reverse suffix and the two remaining physical roughs simultaneously

Five real terminal rough sites must enforce the seven complete adjoint equations with the minimal marked degrees. Use reverse distance $u=(1-c)/d$. Set $\mu_0=1$, $\mu_j=j\mu_{j-1}/(\theta+j)$. Write $P_b(u)=P(1-du),\ Q_b(u)=Q(1-du)$, and
$$
 K(z)=\mu\!\left[X\frac{P_b(X)-P_b(z)}{X-z}\right].
$$
For each virtual point $\zeta$ let $z=(1-\zeta)/d$. The usual four-site moment construction now has only *four* virtual interpolation conditions, because $P_b$ has degree four. Interpolate a cubic $J$ with values $-zQ_b(z)/K(z)$ at those four $z$. Subtract $J(1)P_b/P_b(1)$ to obtain the quartic proportional to the first-four-site hull and vanishing at $1$. The first four moment tests are the basis $XP_b(X)/(X-z)$ of $X\mathcal P_3$. The remaining degree-five test $XP_b$ reduces exactly to $\mu[XP_b]=0$: the four-node cardinal sum of $XQ_b(X)$ is zero. Thus these five tests are equivalent to the four-site beta moments. For the fifth site $w$ use $N_1=-K(w)/P_b(w)$, $N_{j+1}=wN_j+\mu_j$ and the same sufficient fifth-site determinant
$$
 \det[N_j,\mu_j,\mu_{j+1},N_{j+1}/(j+1)]_{j=1}^4=0
$$
as in the [regulated five-site reverse construction](../dirk14-isotropic-delayed-quintic-real-order-thirteen/README.md).

There are six prescribed early roughs and five late ones, leaving only two of the required thirteen. The four virtual values $-Q(\zeta)^2/[\omega_\zeta P'(\zeta)B_{11}(\zeta)]$ must therefore be interpolated by a **quadratic**, not a cubic. The vanishing of their third divided difference, upon substituting the previously prescribed values of the four-site hull, is
$$
 \sum_{P(\zeta)=0}\frac{Q(\zeta)K(z)}
 {z\,\omega_\zeta P'(\zeta)^2 B_6(\zeta)(z-w)}=0 ,
$$
where $B_6$ is the early rough hull. All divisions are checked; the simplifying factors common to the four summands are nonzero. A **separate three-variable contraction** proves the beta equation, fifth-site determinant, and this support equation at $\theta=-0.622475843744\ldots,d=0.907467861651\ldots,w=0.856215625441\ldots$. These signed moments require no positive beta measure. All four hull roots are real and the five original moment identities are independently evaluated. The two remaining real physical roots are bracketed near $0.503646160037$ and $0.573253671050$. The quadratic matches all four virtual residues, so the actual weights have the scalar and marked moments from the two-hidden predecessor.

## The single upper entry is analytically zero

Use the ten characteristic forward inputs and seven complete reverse input rows $L=(b,by,by^2,by^3,bg,by^4,bgy)$, where $y=1-c$. The actual complete adjoint acts with scalar target $by^{j+1}/(j+1)$ on $by^j$, zero scalar target on a marked input, and marked corrections inside $b$ of degrees $-1,-1,0,1,1,2,2$ in $g\mathcal P_d(y)$. Their physically triangular construction follows from the earned five-site moments above. The lower-triangular adjustment on the last seven rows enforces these equations without altering the ten forward targets.

On $V_7$ also require $(by^5)^\top A=(by^6/6)^\top$ and $(bgy^2)^\top A=0$. These already hold on the ten forward inputs by the scalar and cardinal moments; only $x^6,x^2f,g$ remain. Solve on the last nine coordinates for two columns $U$ that vanish against $L$ and pair to $I_2$ with the two new rows. Solve on the first thirteen for two rows $W$ that vanish on the ten inputs and cancel the desired two residuals on the other three. Their square determinants are about $1.040\cdot10^{-33}$ and $-7.3284\cdot10^{-17}$. The rectangular correction $UW$ therefore satisfies all seven complete and two projected equations and preserves the ten forward actions. Its **only possible** strict upper entry is $(12,13)$.

To see why that entry is really zero, use exactly the $r,v$ from the cut. The vector $v$ is nonzero on the thirteenth coordinate; otherwise it would vanish on the first thirteen despite the invertible thirteen-column minor. And $r_{12}\ne0$. The corrected rectangular tableau satisfies the prescribed equations, so its evaluation $r(A+UW)v$ equals the cut integral, which the four-variable contraction makes **exactly zero**. All contributions except the possible upper one vanish by the two supports and lower triangularity of the original $A$. Hence $r_{12}(UW)_{12,13}v_{13}=0$, proving $(UW)_{12,13}=0$ over the reals. The arithmetic uses an exact zero in that physical location and separately checks the unrestricted value's enclosure (radius below $3.4\cdot10^{-81}$). A tiny residual by itself would not justify overwriting a nonzero coefficient. All ten forward, seven complete reverse and two projected identities are rechecked on the final lower-triangular array.

## Ordinary tree order

For a tree of size at most thirteen, follow its unique child of size greater than six when there is one. Before applying $A$ at such a child at most five vertices have been spent. At cost $j$ the reverse rows are scalar $b\mathcal P_j$ together with marked $bg\mathcal P_{j-3}$ when $j\ge3$. The seven complete equations give this bound at every required step; a sibling's first marked factor costs four and is $f=Qg$. At cost five the two further rows are $by^5,bgy^2$, and the remaining child then has size exactly seven, so the two projected equations suffice. When all children have size at most six their weighted corrections start with $f$ at cost four, $f\mathcal P_1$ at five and $g\mathcal P_3$ at six; hidden terms stay on the zero-weight sites. Pure scalar contributions integrate correctly. One forward mark paired with a scalar needs at most $bg\mathcal P_9$; two marks need at most $bg^2\mathcal P_6$. One marked left factor and one right mark likewise cost sufficiently many vertices for $bg^2\mathcal P_7$ to suffice. With three marks, the only possible types are $bf^3$ and $bg f^2$ times at most one additional clock. Their cardinal numerators are $\kappa Q^2P^2$ and $\kappa QP^2$, with the resulting degrees at most eleven; hence their sums vanish on thirteen rough sites. This proves every order-thirteen tree equality on the exact real solution.

Run **python -B variable_identity.py**, **python -B tableau.py**, **python -B export.py** (python-flint 0.9.0). The [variable identity](identity.txt) and [original replay](expected.txt) have separate transcripts. All 20,299 original rooted-tree conditions through thirteen pass on the final twenty-stage tableau, with maximum outward residual below $8.39\cdot10^{-74}$. At size fourteen 18,941 residuals are separated from zero; the first is approximately $-1.90188094308\cdot10^{-7}$. The [tableau](tableau.tsv) is an outward display of the exact isolated coefficients. This is not a new stage bound or Lean-native order theorem.
