# A sole invisible defect cannot have a multiclock reduced-reverse seed

Over the reals, or over any ordered field, a fourteen-stage strict explicit order-ten tableau with a **sole zero output weight carrying its original quadratic defect** cannot have its actual reduced-reverse quadratic defect supported at two or more numerical clocks. This completes the multiclock case, **not** the one-reverse-clock case, other zero-weight configurations, or the unconditional lower bound.

The [balanced case](../erk10-single-invisible-balanced-exclusion/README.md) was excluded algebraically. In the unbalanced case at least nine reverse clocks are needed and at most eleven fit the [earlier census](../erk10-single-invisible-unbalanced-singletons/README.md). [Eleven](../erk10-single-invisible-four-site-front/README.md), [ten](../erk10-single-invisible-real-ten-exclusion/README.md) and the [other two nine-clock patterns](../erk10-single-invisible-real-nine-ends/README.md) have been excluded. The last nine-clock, three-pair case has the [degree-57 projection](../erk10-single-invisible-three-pair-field/README.md). The exclusions using ordered positivity occur in these cited reductions, not in the remaining algebra below.

## 1. Actual tail reads force another clock in the field

Use the conventions of that projection: $t=p/2$, the three pairs are $p$ at old 4/5, $w$ at 6/7, $q$ at 10/11, with $0,t,p,w,q$ distinct, $q\ne1$. Let $K=\mathbb Q(p)$ with $[K:\mathbb Q]=57$. Fix the projective normalization of the quadratic $G$ by its stated cross product, scaling the represented old column $r$ and $\lambda$ by the same nonzero constant. On all nonterminal stages $r=\lambda X u$; at a nonzero singleton $r=XG(X)$ and $\lambda u=G(X)$. Here $X$ denotes the forward physical clock. The old origin is the unique singleton at zero, so all the tail indices used as singleton readings are eligible. In the actual reflected clock variable $y=1-X$ write
\[
 a=y_{13},\quad b=y_{12},\quad c=y_{11}=y_{10}=1-q,\quad d=y_9,\quad
 \widehat G(y)=G(1-y)=A+B y+C y^2 .
\]
The four $a,b,c,d$ are distinct; $a,c\ne0$, whereas **$b=0$ is allowed**. The leading coefficient $C$ and constant $A$ are nonzero in $K$ by the good finite place below. Write $v=ab$, $s=a+b$, $T=y^2-sy+v$.

The genuine three-site contrast uses $\rho_i=y_i/u_i$. Its [quadratic divided differences](../erk10-single-invisible-terminal-census/README.md#4-the-q10-second-pair-is-at-1110-not-just-somewhere-in-1013) give, with $m\ne0$,
\[
 12\rho_a=m c^2(2b-c),\quad 12\rho_b=m c^2(2a-c),\quad
 12\rho_c=m c(3c^2-4cs+6v).
\]
Indeed apply that note's three moments to $(y-b)(y-c),(y-a)(y-c),(y-a)(y-b)$ respectively; $\rho_c$ is the **earlier reversed** reading, physical 11. Eliminating $m$ between the first two equations gives $b\widehat G(a)(2b-c)=a\widehat G(b)(2a-c)$. Divide only by $a-b\ne0$ and the unit $A$ to get, with $k=(2B+cC)/(2A)$,
\[
 s=c/2-kv,\qquad F=A-Cv,\qquad D=3c^2-4cs+6v .
\]
Here $D\ne0$ since $\rho_c\ne0$. For $v\ne0$, interpolation at $a,b$ gives $\widehat G(y)=F y(c-2y)/(2v)$ at both sites. Hence $F\ne0$, as $\widehat G(a)\ne0$, and the ratio of the first and third readings gives
\[
 g_q:=\lambda u_{11}= -\,\frac{c^2F(2kc+4)}{2D}.
\]
For $v=0$ necessarily $b=0,\ c=2a,\ D=c^2,\ F=A$. The same ratio reads $g_q=-2\widehat G(a)$, exactly this formula. In particular $g_q\ne0$ and its displayed constant numerator prefactor is nonzero.

Apply the **true** reverse matrix to $(y-c)(Fy(c-2y)-2v\lambda u)$. The input is zero at the true reverse origin and at both singleton $a,b$ and both differently valued $c$ peers. This includes $b=0$, using $c=2a$. Its genuine output is zero through the next physical stage, old 9. By the [paid linear bank](../erk10-single-invisible-four-site-front/README.md#1-the-true-linear-bank) its model is a nonzero multiple of $y^2(y-c)^2$, with error $\lambda u$ times a polynomial of degree at most two. The two different readings at $c$ force that error's polynomial to vanish at $c$. Therefore some polynomial
\[
      L_1(y)\widehat G(y)-\gamma y^2(y-c),\qquad \deg L_1\le1,\quad\gamma\ne0,
\]
vanishes at each of $a,b,d$, using their literal singleton readings and dividing by $y-c$ only off that pair. This polynomial is not identically zero: a quadratic with nonzero constant cannot divide $y^2(y-c)$. It is therefore a nonzero multiple of $T(y)(y-d)$.

In the two-dimensional quotient by $\widehat G$, use square brackets for the determinant of the remainder coefficient pairs in the basis $1,y$. Put $U=y^2(y-c)$ and $\ell=1+ky$. Directly $T\bmod\widehat G=(v-A/C)\ell$. Consequently
\[
                         d=\frac{[U,y\ell]}{[U,\ell]}\in K .
\]
The denominator is nonzero: $U\bmod\widehat G\ne0$, and $\ell$ is invertible in this quotient because $T$ is coprime to $\widehat G$ (its two actual roots have nonzero readings) and $F\ne0$. If $[U,\ell]=0$, the proportionality implied by $T(y)(y-d)$ would also give $[U,y\ell]=0$, impossible since $\ell,y\ell$ are independent. The finite place below also directly checks this denominator.

## 2. An old grade-six kernel forces one common scalar

Write $H=XL_4$, $L_4=42X^4-84X^3+56X^2-14X+1$. On the nonterminal live rows the exact trace is $H=T_2r+\beta z$, $\deg T_2\le2,\ \beta\ne0$. The [old grade-five flag](../erk10-single-invisible-balanced-exclusion/README.md#1-shared-forward-reduction-independent-of-balance) has $z_4=0,\ z_5\ne0$ at its $p$ pair. The old pure $F_6$ has dimension seven. In the old grade-five pair space the numerical column $V=H(C_{\rm old})-T_2(C_{\rm old})r-\beta z-H(c_2)e_2$ has model $H$. The trace cancels its nonterminal live coordinates, and the last term cancels the ghost coordinate (both $r,z$ vanish there by strictness). Thus $V$ is supported on the terminal only. Strictness gives $AV=0$, so its primitive discrepancy $AV-(JH)(C_{\rm old})=-(JH)(C_{\rm old})$ is a pure grade-six column with terminal value $-JH(1)=-1/30$. Hence the terminal-evaluation kernel in $F_6$ has dimension six. The six vectors $e_2,\ r\mathcal P_3,\ (C_{\rm old}-1)z$ belong to this kernel. Here $r_{14}=0$ and $C_{\rm old}$ is the forward diagonal clock, not the leading coefficient of $\widehat G$. The first five are independent since at least four distinct clocks carry $r$. The last is independent: at row 4 any attempted $rP$ representation forces $P(p)=0$, contrary to row 5 since $p\ne1$, $z_5\ne0$. Thus these six numerical directions fill the kernel, without paying any reverse nonlinear input.

In particular the genuine pure $r^2$ (two grade-three factors) is in the kernel. Substituting the trace for $z$ exhibits **one** scalar $\alpha$ and one cubic-or-less $S$ with
\[
               r_i^2=r_iS(X_i)+\alpha(1-X_i)H(X_i)
                 \quad\text{at all nonterminal live rows}.
\]
For the four distinct knots $(t,p,w,q)$ choose, respectively, actual rows 3,4,6,11. Their nonzero readings are
\[
       R_t=tG(t),\quad R_p=-4tG(t),\quad
       R_w=-G(t)w^2(w-p)/t^2,\quad R_q=qg_q .
\]
The $w$ reading is the [first-new-clock cubic calibration](../erk10-single-invisible-balanced-exclusion/README.md#2-two-actual-primitive-inputs-force-a-second-interior-overlap), not a pooled pair mean. The parameter $S$ is determined by cubic interpolation: $S=S_0+\alpha S_1$, where $S_0(j)=R_j$ and $S_1(j)=-(1-j)H(j)/R_j$ at these knots. For a regular nonzero singleton the two coefficient polynomials
\[
 E_0(X)=XG(X)^2-G(X)S_0(X),\qquad
 E_1(X)=-G(X)S_1(X)-(1-X)L_4(X)
\]
must satisfy $E_0(X)+\alpha E_1(X)=0$. Both individually vanish at $t$ by its literal calibration.

## 3. Projecting the remaining contact without a spurious prime-fibre inference

The degree-at-most-four polynomials in $y$
\[
 P_0(y)=D\,E_0(1-y)/(1-y-t),\qquad P_1(y)=F\,E_1(1-y)/(1-y-t)
\]
have coefficients of degree at most one in $v$ over $K$: the only nonconstant interpolation reading is $R_q$, a constant times $F/D$; its reciprocal enters only $S_1$. Distinctness of the original labels ensures the divided-out $t$-factor is nonzero at $a,b,d$. Thus there is one common linear relation between the two columns evaluated at $a,b,d$ (for instance use coefficients $1/D,\alpha/F$). Replace the first two evaluations by the constant/linear coefficients of the remainder modulo the monic $T$.

At $v=A/C$ one has $T=\widehat G/C$. At that specialization the two remainder coefficients of **each** $P_j$ vanish: $D E_0(1-y)$ is divisible by $\widehat G$; in $F E_1(1-y)$ the term $F(1-X)L_4$ disappears, and all surviving terms are multiples of $\widehat G$. Division by the known $1-y-t$ preserves this divisibility because $G(t)\ne0$. This argument uses the cleared formulas and remains polynomial if $D$ happens to vanish at that point. Hence divide both remainder coefficients of each column **exactly** by $F$; they were of degree at most four in $v$ (remainders of $y^4$ have coefficients of degree at most three), and are now of degree at most three. The third row $P_j(d)$ has degree at most one. Each minor of the third row with either of the first two is consequently a polynomial in $K[v]$ of degree at most **four**, and both must vanish.

The [standalone replay](replay.py) first regenerates the previous exact degree-57 field and triangular relation for $q$, then takes the good place $p=55\pmod{103}$. The defining primitive polynomial has leading coefficient 50 there and vanishes at 55; the triangular $q$ relation has coefficients integral at 103, leading 56, and root $q=100$. The previous $N,D$ for $w$ reduce to $72,57$, so $w=88$; the quadratic cross product becomes $(33,58,95)$ in ascending powers of $X$. All divisions by field constants actually used are by units at this place, including the knot gaps, $G(t)$, $A,C$, the constant numerator prefactor of $g_q$ and $[U,\ell]$; the replay gives $d=27/31$. Monic polynomial remainders and exact division by $F$ (unit leading coefficient) commute with this specialization. With coefficient rows in the order just specified, the two minor reductions in descending order are
\[
 (4,45,-37,46,23),\qquad (-9,27,30,-32,41).
\]
Both have their full maximum degree four and their Sylvester resultant is **51 modulo 103**. Thus their fixed-size resultant over the exact number field is nonzero. They have no common root even in an algebraic closure, contrary to the actual $v=ab$. This is not a claim that a failed finite-field root search excludes a real solution. The [stock Lean receipt](../../lean/RKCert/ReviewedNative/ERK10SingleGhostMulticlockExit.lean) independently verifies a polynomial Bezout identity for the two reduced quartics; the stage deductions and characteristic-zero specialization are the mathematical proof, not a formalized RK theorem.
