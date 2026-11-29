# An explicit seventeen-stage Runge–Kutta method of exact ordinary order eleven over the reals

**Theorem.** There is a strict 17-stage explicit Runge–Kutta tableau with real algebraic coefficients satisfying **all 3,047 ordinary rooted order conditions through eleven**. It fails the size-twelve bush condition. Thus the real minimum stage count at order eleven is at most 17; this construction neither proves minimality nor claims rational coefficients.

The exact tableau is the rational circuit [model.py](model.py), [primitives.py](primitives.py), [head.json](head.json), [finish.py](finish.py) evaluated at the unique root in [root.json](root.json). [tableau.json](tableau.json) lists **every** strict coefficient, weight and abscissa with rigorously bounded absolute error below $10^{-35}$. Its 17 clocks lie in $[0,1]$, but its coefficients are signed. This is an existence construction, not a recommendation about stability or floating-point performance.

We use normalized derivative profiles $F_\bullet=\mathbf1$ and
$F_{[t_1,\ldots,t_s]}=\prod_j (|t_j| A F_{t_j})$ componentwise. Their nominal monomial is $X^{|t|-1}$. Write $c=A\mathbf1$, $C=\mathrm{diag}(c)$, $Y=I-C$, and $\ell_m f=\int_0^1(1-X)^mf(X)\,dX/m!$. In particular $\ell_m X^j=j!/(j+m+1)!$; $\ell_0$ is ordinary order. At size $n$, unary extension is $n A F_t$; adding a root leaf multiplies by $C$. The three intermediate prefixes on this **same** tableau pay $\ell_{1,2,3}$ through eight at stage 14, $\ell_{1,2}$ through nine at stage 15, and $\ell_1$ through ten at stage 16. The endpoint argument below turns them into an **ordinary** output.

## 1. A strict repeated clock carrying two different errors

Use seven low stages followed by seven high stages. On the old unscaled low core the last two clocks coincide at $w$. Replace its seventh *incoming row* by $(m A_6+A_7)/(1+m)$ with $m=-(w^2-6w+4)/(w(w-2))$ (padded incoming rows). Both old rows have the same primitives through child size two. Hence all products at the seventh site through size six coincide with the same affine mixture of the old derivative values: there cannot be two children of size at least three in this range. The literal rational-function checker [head_release.py](head_release.py) independently verifies this assertion, the following source formula, and all polynomial tap identities directly on the seven physical stages over $\mathbb Q(w)$.

Write $E=2e_4^T+e_5^T$ and let $\Delta_t$ be the unscaled old seven-stage profile defect from its nominal monomial. The physical $E$ defect is zero through size five and also on nonunary size six. On the modified seventh coordinate the defects through five vanish; all grade-six defects are $L_*(w)E\Delta_t$, where
$$
L_*(s)=5ws^2/4-5(3w+2)s^3/12+5(w+3)s^4/16-s^5/4.
$$
In particular $L_*(w)=w^3(3w^2-15w+20)/48$. There is a literal polynomial row $B(s)$ on the modified seven coordinates such that $B(s)F_t=s^n/n+L_*(s)d_t$ for **each** child $n=|t|\le5$. Here $d_t=E\Delta_{[t]}/5$ for size five and is zero otherwise. The basis changes on the two last polynomial coefficients are $B_6\leftarrow B_6-mB_7$, $B_7\leftarrow(1+m)B_7$.

Set $z=1/3$, $h=z/w$, and scale the old core by $h$. The seven chronologically appended clocks are $r,a,b,d,t,u,u$ with $d=19/25$. There are **eight distinct scalar sites** $S=(0,z,r,a,b,d,t,u)$ on **nine active physical coordinates** $1,7,8,9,10,11,12,U=13,V=14$. Others carry no output. In a later formula we write $v=1-u$ only for the scalar complement, not another clock. Put
$$
P_5=X(X^4-2X^3+4X^2/3-X/3+1/42),\qquad
P_6=X(X^5-5X^4/2+25X^3/11-10X^2/11+5X/33-1/132).
$$
Both have $\ell_1 X^jP_i=0$ for $0\le j\le3$ by exact rational integration. Choose $G$ proportional to $(P_6(u)P_5(X)-P_5(u)P_6(X))/(X-u)$ with $G(z)=L_*(w)$. Thus $G$ has degree at most five, $G(0)=0$, and $P=(X-u)G$ is annihilated by $\ell_m$ for $1\le m\le4$, also by $\ell_m(XP)$ for $m\le3$. Set $g_m=\ell_mG$; then $v g_m=(m+1)g_{m+1}$ for $1\le m\le4$.

On active coordinates let $H=G(c)$ except $H_U=G(u)+s$, $H_V=G(u)-s$ with $s\ne0$. All active profiles through five are pointwise true; at size six exactly
$$
 F_t=c^5+H\varepsilon_t,\qquad \varepsilon_t=h^5 E\Delta_t
$$
on the active coordinates. Indeed the first direct equation is $G(r)=L_*(r/h)$. For high-to-high couplings $T_{ij}$ and high clocks $x_i$, the low block is $hB(x_i/h)-\sum_{j<i}T_{ij} B'(x_j/h)$. The first-high tap in each later row enforces $\sum_{j<i} T_{ij} L_*'(x_j/h)=h(L_*(x_i/h)-H_i)$. Differentiating the displayed polynomial identity for $B$, then inducting over the high receivers gives $nA_iF_t=c_i^n$ for child $n\le4$ and $5A_iF_t=c_i^5+H_i h^5 E\Delta_{[t]}$ for child five. Nonunary size six has only small children, hence is true. The seventh site was checked physically above. In particular the two last inputs at clock $u$ are *not* interchangeable copies.

## 2. Exact shifted prefix at fourteen from six direct physical gates

For $m=1,\ldots,5$, compute the unique scalar degree-seven interpolatory weights for $\ell_m$ on $S$. Keep them unchanged except splitting the pooled $u$ weight $B_m(u)$ into
$$q_{m,U}=(B_m(u)-g_m/s)/2,\qquad q_{m,V}=(B_m(u)+g_m/s)/2.$$
Then $q_mH=0$. Write $N=\prod_{x\in S}(X-x)$ and $\omega_i=1/N'(x_i)$. On simple sites put $\theta_i=2\omega_i/\omega_u$, and $\theta_U=\theta_V=1$; this row kills all scalar polynomials of degree $\le6$ and also $H$. Set $\Lambda=\theta(C-uI)$; it annihilates all actual profiles through six by $CH=uH+P(c)$. There is a second null row $\sigma$. Put $e=2h$, $s_0=3G(e)-1$, include rough physical row $E$ and give $U$ mass $s_0/s$. On $0,z,r,a,b,d$ add the degree-five evaluation weights for the functional $-3f(e)-(s_0/s)f(u)$; leave $t,V$ empty. The rough $E$ contributes $3f(e)$ nominally and $\varepsilon_t$ at size six. The remainder has $H$-sum $-3G(e)+(s_0/s)s=-1$. Thus $\sigma$ kills all actual profiles through six, not just scalar polynomials.

A flat tree here means each immediate child has size at most five. Through eight there is at most one size-five child, giving only the error $C^jH\varepsilon$, $j\le2$. From $CH=uH+P(c)$ and $C^2H=u^2H+uP(c)+(XP)(c)$, the first three $q_m$ pay all such flats through eight, $q_4$ pays flats through seven, $q_5$ pays every tree through six, and $\theta$ kills flats through seven. The differences $q_mY-(m+1)q_{m+1}$ for $m=1,2,3$ are multiples of $\theta$: they annihilate degree $\le6$ and $H$ on nine active coordinates. Those eight constraints are independent by the seven-dimensional polynomial evaluations at eight distinct sites and the nontrivial split $H_U-H_V=2s$.

The five literal row identities imposed on the complete matrix are
$$
\begin{split}
 q_m A&=q_{m+1}-q_{m+1,V}\theta\quad(m=1,2,3),\\
 \theta A&=\beta\Lambda+\gamma\sigma,\\
 q_4 A&=q_5-q_{5,V}\theta+L\Lambda+\mu\sigma.
\end{split}
$$
At donor $U$ solve the first adjoint for the only future tap. Adjoints two and three are **two defining residuals**; solve for $\gamma,\mu$ using $\Lambda_U=0$ and $\sigma_U\ne0$. At donor $t$ solve the first two adjoints for its two future taps; the third is **one residual**. Solve for $\beta,L$ using $\sigma_t=0$, $\Lambda_t\ne0$. At donor $d$ solve three adjoints; the two lower rows are **two residuals**. At donor $b$ solve four rows; the final row is **one residual**. At donor $a$ solve all five. The final donor $V$ is automatic. Exactly these six *direct* physical residuals, not a simplified moment system, enter the root certificate. Every intermediate determinant, pivot and denominator is separated from zero on its box.

The remaining first eight columns are exact, too. The difference in each proposed vector identity is supported there and kills all profiles through five: for its left side use the verified flat unary payouts/nulls at the next size, and on the right use the true lower-shift and null rows. The first eight physical stages have rank eight on these very profiles, by a rigorously separated minor (zero-based multiset-tree row IDs $0,1,3,7,16,11,2,5$). Therefore all five identities hold on the actual physical space. They pay the missing unary over size six for $q_1,\ldots,q_4$ and give zero for $\theta$ there. Hence $q_1,\ldots,q_4$ are true and $\theta$ null through seven. At eight an isolated seven-child is paid by the first three adjoints. A six-child plus one leaf uses $q_m C=q_m-(m+1)q_{m+1}-\delta_m\theta$ on its true size-seven unary ($\delta_m$ is a scalar). These two cases and the previous flats exhaust all 200 trees. This establishes the 600 base payouts by equality.

## 3. Appending two fresh scalar clocks, with literal adjoints

Append $x=1/2$ at stage 15 then $y$ at stage 16, both different from all preceding active clocks. At each step there are $k=8$ or $9$ old distinct scalar sites $S_k$, one physically doubled. Let $D(X)=\prod_{c_i\in S_k}(X-c_i)$. For a fresh clock $\xi$, let $h_\xi$ be the degree-$(k-1)$ scalar interpolation weights at $\xi$, splitting the old $u$ weight equally, and let $\Delta_\xi=e_{\rm new}^T-h_\xi$ (all old rows padded). Let $\Theta$ be the old null row, initially $\theta$, then $\Delta_x$. Define the new **strict** incoming row to be $h_\xi A_{\rm old}+\eta\Theta$. Thus $\Delta_\xi A_{\rm new}=\eta\Theta$ and the new clock is $\xi$. The new degree-$k$ scalar weights of $\ell_m$ with the same fixed physical split correction $\mp g_m/(2s)$ are
$$
 q'_m=q_m+\alpha_m\Delta_\xi,\qquad \alpha_m=\ell_mD/D(\xi).
$$
This is ordinary interpolation with one additional node. Also $\Delta_\xi(C-\xi I)$ is a multiple of $\Theta$: on old simple sites its entries are $(\xi-c_i)(h_\xi)_i=D(\xi)/D'(c_i)$ with equal splitting at $u$. Initially $\theta$ is exactly such a scaled barycentric row; after appending $x$, $\Delta_x$ itself is the scaled barycentric row of the enlarged node set (normalized to one at $x$).

At fifteen choose $\eta=q_{2,V}/\alpha_1$. It simultaneously satisfies $\eta\alpha_2=q_{3,V}$, as follows directly from the certified repeated-clock physical adjoints. Put $J(X)=N(X)/(X-u)$, $K_m=\ell_mJ$, and let $a_*=A_{V,U}\ne0$. The $U$ column of each of the first three adjoints gives $a_* q_{m,V}=-g_{m+1}/s$. Since $2q_{m,V}=\omega_u K_m+g_m/s$, with $\lambda=s\omega_u$ one has $\lambda K_m=-2g_{m+1}/a_*-g_m$, $m=1,2,3$. Consequently $\lambda\ell_m N=\lambda(vK_m-(m+1)K_{m+1})=-2g_{m+2}/a_*$ for $m=1,2$ by the $g$ recurrence. This gives exactly the two required proportions. Therefore the actual new adjoints are $q'_1 A_{15}=q_2$ and $q'_2 A_{15}=q_3$ on the old fourteen, last coordinate zero. At sixteen use $\eta'=q'_{2,x}/\alpha'_1$, where $\alpha'_1$ is the new $y$ weight. Since $q'_1 A_{15}=q_2=q'_2-q'_{2,x}\Delta_x$, this gives $q''_1 A_{16}=q'_2$ exactly. All divided masses are nonzero.

For completeness, here is the common nonunary argument, not an extrapolation from the adjoints. The new site is pointwise honest through five; on every size-six tree it has error $G(\xi)\varepsilon_t$. For primitive children through five the term $\eta\Theta$ vanishes, $h_\xi$ reproduces scalar powers up to degree five, and $h_\xi H=G(\xi)$ since it splits the double node equally. Taking products proves the claim. Write $p=8$ at the first extension, $p=9$ at the second. The old $\Theta$ kills profiles through $p-1$. Then $\Delta_\xi$ kills **all** profiles through $p$: for a unary use $\Delta_\xi A=\eta\Theta$; for a nonunary, there must be a child of size $j\le4$, since $p\le9$. On every active site that child's primitive is exactly $c^j$. Replace the child by $j$ leaves and remove one leaf, reducing the size by one; use $\Delta_\xi C=\xi\Delta_\xi+\kappa\Theta$ and induction, starting with $\Delta_\xi\mathbf1=0$. It follows that each $q'_m$ retains its old predecessor's lower payouts.

On the newly active support of $k+2$ physical coordinates, $q'_mY-(m+1)q'_{m+1}$ annihilates degree $\le k-1$ and $H$: scalar quadrature pays degree $k$, while $CH=uH+P(c)$ and $\ell_mP=0$. These $k+1$ constraints are independent by unequal leakage at the two $u$ sites. The difference is therefore a multiple of $\Delta_\xi$, which kills the same constraints. At the newly claimed size $p+1\le10$, a nonunary again has a child of size $\le4$. Use the same replacement/removal and $q'_m C=q'_m-(m+1)q'_{m+1}-\kappa_m\Delta_\xi$: the two shifted rows are true on the smaller tree and $\Delta_\xi$ is zero there. The scalar payout is correct by $\ell_m(Xf)=\ell_m f-(m+1)\ell_{m+1}f$. Unaries are covered by the literal adjoints above. Thus the first two rows at stage fifteen really pay all 486 trees each through nine; the first row at sixteen pays all 1,205 through ten.

## 4. Ordinary endpoint and the only new nonlinear shape

Write $p=q''_1$ for the sixteen-stage first shift. On the old active stages put $b_i=p_i/(1-c_i)$ and leave other old $b_i=0$. Put $b_*=1-\sum b_i\ne0$ and append the strict seventeenth row $A_*=(p-b_{\rm old}A_{16})/b_*$. It has clock one, because $p\mathbf1=1/2$, $b_{\rm old}(1-c)=p\mathbf1$, and $\sum b=1$ (equivalently $b_*+b_{\rm old}c=1/2$). Thus literally $bA=p$ and $bY=p$ with $p$ padded. The latter shows $b$ pays ordinary scalar degree ten: start with constants and use $bC=b-p$ together with $p$'s scalar degree nine.

The endpoint is honest through five. For any child $t$ of size $n\le4$, use $n b_* A_*F_t=n pF_t-\sum_{\rm old} b_i c_i^n=b_*$ by $n\ell_1 X^{n-1}=\ell_0 X^n$. Products give all claimed sizes. For a size-five child the same computation makes its endpoint primitive $1+H_*\varepsilon_{[t]}$, where $H_*=-\sum_{\rm old} b_i H_i/b_*$; in particular $bH=0$. Every unary through eleven is paid by $bA=p$. Every nonunary with a child of size at most four is paid by replacing that child with leaves, removing one leaf, and applying $bC=b-p$ and induction. These cases cover everything below eleven and everything at eleven except a root with precisely **two size-five children**.

For such children $s_1,s_2$ the supported profile is
$$
 c^{10}+(\varepsilon_{[s_1]}+\varepsilon_{[s_2]})c^5 H+\varepsilon_{[s_1]}\varepsilon_{[s_2]}H^2 .
$$
Each linear term has zero payout: the shape consisting of that same size-five child and five leaves is already paid by the preceding leaf argument, and $c^{10}$ is paid. It remains only to require $b H^2=0$.

The pooled ordinary scalar masses are the unique degree-ten cardinal weights on the eleven nodes $S\cup\{x,y,1\}$. Denote their weights at $u,1$ by $B_u,B_1=b_*$. Write $d_0=-g_1/(1-u)$ and $s_e=g_0+d_0$. From the physical split and $bH=0$ one gets $s(b_U-b_V)=d_0$ and $B_1(H_*-G(1))=-s_e$. Since $G^2$ has degree at most ten,
$$
 bH^2=C_0+s^2 B_u+s_e^2/B_1,\quad C_0=\ell_0 G^2+2G(u)d_0-2G(1)s_e.
$$
Put $p_u=J(X)(X-x)(X-1)$, $p_e=N(X)(X-x)$, $I_u=\ell_0[(X-y)p_u]$, $I_e=\ell_0[(X-y)p_e]$, $k_u=p_u(u)$, $k_e=p_e(1)$. Then $B_u=I_u/[k_u(u-y)]$, $B_1=I_e/[k_e(1-y)]$. Clearing these nonzero denominators gives the single final defining equation
$$
 C_0 k_u(u-y)I_e+s^2 I_u I_e+s_e^2 k_e(1-y)k_u(u-y)=0.
$$
It is quadratic in $y$ for fixed earlier stages. This proves all ordinary conditions, including the first genuinely nonlinear $H^2$ condition, by exact implication from the eight certified equations.

## 5. Existence, failure at twelve, and independent checks

The eight unknowns $(r,a,b,u,w,t,s,y)$ have center approximately
$$
(.19425433807992892,.09907508522989091,.79792285977815216,.66094552063851897,
 .86275686068441898,.88428521937981355,.59343221212821530,.72098521940066996).
$$
The equations are the one first-high leakage match, six original late-donor residuals, and final scalar quadratic, from [finish.py](finish.py). The discovery-stage nodal factors, alternative quadratic root and minimization are *not* proof assumptions. [certify.py](certify.py) encloses the rational map $F$ and its full derivative with outward-rounded integer dyadic arithmetic at 800 bits. On the closed radius-$2^{-230}$ cube prescribed in [root.json](root.json), the center offset of $x\mapsto x-MF(x)$ is below $2^{-519}$ of the radius and its derivative infinity norm below $2^{-171}$. The map contracts this cube into itself. Its fixed point is a zero, since $MD F$ is invertible; the root Jacobian is nonsingular, and thus this isolated root of a rational polynomial system after clearing nonzero denominators is real algebraic. The size-twelve bush has the rigorously separated normalized defect $-0.00000521<12\sum_i b_i c_i^{11}-1<-0.00000520$. The method's **ordinary order is exactly eleven**.

All source and inputs for this packet are local. Run:
```
python3 -B head_release.py
python3 -B certify.py
python3 -B guards.py
python3 -B literal.py
python3 -B replay.py
sha256sum -c manifest.sha256
```
The head check uses SymPy; the root, guard and decimal-literal checkers use the Python standard library only; the independent numerical replay uses mpmath. Optional [fit.py](fit.py) regenerates the same root and preconditioner from short decimal seeds; it is not needed to trust the certificate. [replay.py](replay.py) separately generates ordinary trees by repeated leaf insertion, with canonical unordered children, unnormalized child recursion, and independent tree factorials. Every finite rooted tree occurs since removing a leaf from any nontrivial tree gives a smaller rooted tree, and the generator adds a leaf at every vertex. It runs all $600+972+1,205+3,047=5,824$ conditions on the literal physical tableau at the dyadic center. The largest normalized ordinary discrepancy there is below $5\cdot10^{-171}$, a validation check **not** the reason the exact conditions vanish. No native Lean all-tableau claim is made.
