# Fourteen real explicit stages with all three positive Beta shifts through size eight

There exists a **single** strictly explicit real-algebraic fourteen-stage tableau with three actual output rows paying $\ell_1,\ell_2,\ell_3$, respectively, through every rooted tree of size at most eight (200 per row). Its first eleven are a genuinely dense size-six opening. Its literal first thirteen simultaneously support $\ell_1,\ldots,\ell_4$ through seven; its first twelve support shifts one through five through six. This realizes the positive-shift targets just before the final three stages in the [general prefix theorem](../erk11-fourteen-dense-second-beta/POSITIVE-SHIFTS.md). It does **not** construct ordinary order eleven or its missing fifteenth through seventeenth stages, and changes no unrestricted stage minimum.

The constructive data are [the actual eight-stage opening and decoder](opening.json), [a Newton center/inverse with integer coordinates](root.json), [the full rational clock/tap circuit](circuit.py), and [the physical assembly](physical.py). These are a finite exact specification of algebraic numbers, not a decimal matrix offered as a certificate.

## Geometry and existence of the real point

The distinct scalar sites, in forward chronology, are $0,\xi,s_1,s_2,s_3,t,u,v_*$. Fix $t=3/4$ and, for the displayed tableau, $v_*=9/10$. The isolated variables are approximately
$$ (\xi,s_1,s_2,s_3,u,\theta)=(.1018615752,.3152567104,.5954305534,1.0672703755,.4921230754,.1884891692).$$
The three true opening evaluations at $s_1,s_2,s_3$ need not lie in $[0,1]$. The physical stages consist of eight low rows and seven raw high rows, sharing the genuine low eighth at $\xi$; hence $8+7-1=14$. For $y=1-X$, use $\ell_k(f)=\int_0^1 y^k f(X)dX/k!$.

At the unscaled horizon $\theta$, the [symbolic opening verifier](head.py) proves identities in the rational-function field $\mathbb Q(\theta)$. It constructs the strictly explicit low rows and the full dense size-five decoder $\Pi$ from physical rooted values. Its eighth row is an honest size-six derivative evaluation, its incoming data are $J_\theta\Pi$ and its coordinate is precisely $\operatorname{ev}_\theta\Pi$, where $J_x f=\int_0^x f$. After scaling by $\xi/\theta$, let $D_s=X^{n-1}-\Pi\Phi^{lo}_s$ for a size-$n$ tree with normalized derivative $\Phi_s$. For each of the twenty size-six trees,
$$D_s\in H=\{X(X-\xi)P(X):P\in\mathcal P_3,\ D_s(a)-\lambda D_s(b)=0\},$$
where $a=\xi w/\theta$, $b=2\xi/\theta$, $w=\theta(12\theta^2-45\theta+40)/(15(\theta-2)^2)$ and $\lambda=w^3(3w^2-15w+20)/16$. Here the displayed last equation defines the same linear relation for every member of $H$. The three added high evaluations detect $H$ independently: its one possible simultaneous zero polynomial is a multiple of $X(X-\xi)\prod_{i=1}^3(X-s_i)$, whose $a,b$ contact is certified nonzero. These observations plus $\Pi$ reconstruct every degree-five model on actual first-eleven data, proving the claimed dense opening.

Write $E$ for evaluations at the seven high clocks, including their shared $\xi$, ordered forward. Let $B$ be their strict coupling: the low incoming part is $(EJ-BE)\Pi$. Let $q_j$ be the scalar cardinal weights at the eight sites for $\ell_j$ and $\omega$ their barycentric cofactor vector. In $q_j B$ and $\omega B$ only the seven high coordinates act. The actual fourteen-site output assigns the old origin its own cardinal weight, zero to old rows 2–7, and the seven cardinal weights to the later physical rows starting at 8. All 24 weights for $j=1,2,3$ are nonzero.

### The twenty-one exact linear demands

At fixed geometry it suffices to pay
$$\begin{aligned}
q_k B E f &=\ell_{k+1}(f) &&(k=1,2,3;\ f\in F=X(X-\xi)\mathcal P_4),\\
\omega B E h&=0,\qquad q_4 B E h=\ell_5(h) &&(h\in H).
\end{aligned}$$
The dimensions are 5 and 3, so these are fifteen plus six scalar tests, not sampled trees. No reverse coupling into the first merged $\xi$ is needed: its arbitrary column does not affect these spaces and is set to zero. There are fifteen remaining strict high taps.

For their explicit linear elimination, put $x_0=\xi,x_1=s_1,x_2=s_2,x_3=s_3,x_4=t,x_5=u,x_6=v_*$. Let $G_j(X)=X\prod_{i=0}^{j}(X-x_i)$ and $S_7=\{0,\xi,s_1,s_2,s_3,t,u\}$. At donor $x_j$ for $1\le j\le5$, after dividing the target column by its barycentric weight on $S_7$, the span of future donor columns consists of
$$\big(\ell_1(G_jP),\,\ell_2(G_jP),\,\ell_3(G_jP),\,[X^{5-j}]P,\,\ell_4(G_jP)\big),\qquad \deg P\le5-j.$$
Indeed Lagrange polynomials on the future sites provide a basis, and the fourth coordinate is their common leading coefficient. The first three target entries are $\ell_2,\ell_3,\ell_4$ applied to $\prod_{z\in S_7\setminus\{x_j\}}(X-z)$, respectively, by cardinal interpolation on $F$. A baseline for the last two is zero and $\ell_5$ on that same product. Each of these last two targets can change by an arbitrary member of the two-dimensional nullspace obtained by interpolating the three-dimensional $H$ over the five donors. In the normalized barycentric coordinates it is spanned by the constant vector and
$$ A_j=a(a-\xi)\prod_{i\ne j}(a-x_i)-\lambda b(b-\xi)\prod_{i\ne j}(b-x_i)\quad(1\le i,j\le5).$$
The latter is cardinal interpolation of the low contact; these two rows are independent on $t,u$ by the certified $A_5-A_4\ne0$.

At $j=5,4$ solve the first one/two coordinates and retain the remaining two/one strictness residuals from the top three. The resulting bottom two values on those stages fix the two free nullspace coefficients in each bottom row. At $j=3,2$ solve the first three/four coordinates, retaining two/one more residuals. At $j=1$ all five coordinates solve. These are the six scalar equations in the clock circuit. All fixed pivots are separated from zero, and all $21$ demands follow by the actual linear solves, not by rounding. With the resulting $P_j$ the literal taps are
$$B_{ij}=\widetilde\omega_j G_j(x_i)P_j(x_i)\quad(i>j\ge1),$$
where $\widetilde\omega_j$ is the barycentric weight on $S_7$.

The six equations do not contain $v_*$: only the number of future sites and the old seven-site weights entered. The old first thirteen are consequently unchanged when the final high clock moves. The argument works for any new $v_*$ distinct from $S_7$; no vanishing cardinal weight is divided by in this formulation. The displayed nonendpoint choice $9/10$ has all the stated guards.

The [integer enclosure](certify.py) evaluates the rational six-equation circuit and its full Jacobian using 448-bit outward-rounded dyadic arithmetic. On the radius-$2^{-125}$ box about the integers in [root.json](root.json), for the accompanying fixed matrix $M$, the scaled center displacement is less than $2^{-285}$ and $\|I-MJ\|_\infty<2^{-80}$. Every used divisor is invertible throughout the box. The contraction $x\mapsto x-Mf(x)$ has a unique fixed point there; the norm bound makes $M$ invertible, giving an actual zero and nonsingular Jacobian. An isolated nonsingular zero of this rational polynomial system after clearing the guarded denominators is real algebraic. The eight scalar sites are pairwise separated by more than $1/20$. These are strict inequalities and a genuine existence proof, not tests of equality by zero-containing intervals.

## Why the twenty-one conditions suffice for all 600 rooted outputs

Put $Y=I-C$, and $z_k=q_kB$. For each $k=1,2,3$ the vector $q_kY-(k+1)q_{k+1}$ is a multiple of the full scalar cofactor $\omega$: it annihilates all polynomials through degree six by cardinal exactness through seven. Also $z_k-q_{k+1}$ kills $EF$ by the first group of conditions. On the six sites different from $0,\xi$ this annihilator is one-dimensional, spanned by the restriction of the same $\omega$, since $F$ vanishes at those two sites. The merged $\xi$-row of $B$ is zero. The twenty-one conditions therefore imply, on $h\in H$,
$$q_kCB\,Eh=\ell_{k+1}(h)-(k+1)\ell_{k+2}(h),\qquad
z_kB\,Eh=\ell_{k+2}(h).$$
This pays the two-leaf/edge shapes without assuming a global transpose identity. The scalar equality $q_k C E J h=\ell_k(XJh)=\ell_{k+1}(h)-(k+1)\ell_{k+2}(h)$ is formal integration by parts; all polynomial degrees paid here are at most seven.

All high stages are true through size six. A root whose children have size at most five has exactly its ideal high-stage values, so its scalar payout holds. If a size-six child is present, there can be at most one other child, a leaf. Its high derivative error divided by six is $(BE-EJ)D_s$, optionally multiplied by $C$. The first linear demand and the displayed first identity pay both cases. A possible size-seven child must be unary at the new root. If it is flat, $D_s(0)=D_s(\xi)=0$ (the true old eighth is the $\xi$ coordinate), so $D_s\in F$ and the first demand pays it.

Otherwise the size-seven child itself is unary on a size-six child $t$. Its high error is $6(BE-EJ)D_t$ and $D_s(\xi)=6J_\xi D_t$. On all degree-at-most-six polynomials vanishing at zero, the functional $z_kE-\ell_{k+1}$ is a multiple $\eta_k$ of evaluation at $\xi$, because it vanishes on its codimension-one subspace $F$. Applied first to $D_s$ and then to $JD_t$, its two extra contributions cancel exactly:
$$\eta_k D_s(\xi)+6\big[z_kB E D_t-\ell_{k+1}(JD_t)-\eta_k J_\xi D_t\big]=0.$$
Here $z_k B E D_t=\ell_{k+2}(D_t)=\ell_{k+1}(JD_t)$. These exhaust all genuine rooted trees through size eight. The [independent formal shape replay](exact_cases.py) regenerates them by growing leaves, verifies every required opening contact as a symbolic identity in $\mathbb Q(\theta)$, and counts each of the 600 reductions. It does not use the discovery tree generator. As a separate numerical diagnostic [physical.py](physical.py) reconstructs the full strictly lower triangular $A$, recomputes the 21 demands directly on $B$, and checks the ordinary leaf-grown tree factorial normalization for all three actual rows on the high-precision center. Tiny physical residuals there are *not* the proof of the equalities.

Finally, for any paid row for shift $k$ on the first fourteen, its actual $rA$ and $r(C-v_*I)$ both drop the last stage. Since $v_*=9/10\ne1$, their combinations supply both shifts $k,k+1$ through size seven. This gives all four first-thirteen outputs. Lower first-twelve requirements already follow from the first-eleven dense head. The ordinary extension question is separate.

## Reproduce

From this directory run **python3 -B head.py**, **python3 -B certify.py**, **python3 -B exact_cases.py**, **python3 -B physical.py**, and **sha256sum -c manifest.sha256**. SymPy is used only for symbolic opening/shape work; mpmath is used for the diagnostic physical-center replay. The interval existence and clock reconstruction use only Python's standard library. No simulation, browser, external solver, compiled binary or native Lean claim is required.
