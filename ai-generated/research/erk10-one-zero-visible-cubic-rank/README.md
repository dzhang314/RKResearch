# A sole zero output weight also forces cubic rank two when the defect is visible

Over any characteristic-zero field, a strict fourteen-stage rooted order-ten tableau with exactly one zero output weight has $f_3=2$, whether or not any live quadratic defect is nonzero. The [sole entirely invisible result](../ERK10-SOLE-INVISIBLE-GHOST-CUBIC-RANK-TWO.md) handles the hidden case; this proof excludes $f_3=3$ with a **visible** quadratic defect. Together with the [two-through-four](../erk10-two-through-four-zero-cubic-rank/README.md) and [five-zero](../erk10-sparse-cubic-rank/README.md) results, cubic rank two is unconditional whenever one through five weights vanish. The remaining visible tableaux at cubic rank two are not excluded by this proof.

Let $g$ be the one zero-weight stage, $B=\operatorname{diag}(b)$, $d=Ac-c^2/2$, and suppose $f_3=3$. Then $f_4=4$. The ranks of $V_2=\operatorname{Ann}(E_6)$, $V_3=\operatorname{Ann}(E_5)$ are two and three. Since $BF_3\subset V_2$, $BF_4\subset V_3$, and the entire ghost coordinate space is one-dimensional, necessarily
$$
     e_g\in F_3,\qquad BF_3=V_2,\quad BF_4=V_3 .
$$
In particular $g$ is internal, since every pure original value at the origin vanishes. The [full-row uniformity](../erk10-full-row-clock-rigidity/README.md#uniformity-at-every-live-dirty-stage-with-arbitrary-ghosts) gives one nonzero defect amplitude $\delta$ on all dirty live sites, at one clock $\theta=c_{13}$, and $Bd$ spans $Kh=V_1$. The literal indicator $s=(d-d_g e_g)/\delta$ of the live dirty sites is an original grade-three pure, with $Cs=\theta s$. It is zero at the ghost. At least two live carriers of $s$ are needed since $bs=0$.

Write $G=\langle e_g,s\rangle$. It is clock-invariant. Choose $x\in F_3$ complementing $G$, subtracting the two genuine old pures to set $x_g=x_{13}=0$. Then the noninvariant $F_3,F_4$ and their consecutive unit gains give
$$
  F_3=G+Kx,\qquad F_4=G+x\mathcal P_1(c),\qquad F_5=G+x\mathcal P_2(c)
$$
over the coefficient field $K$. As usual noninvariance is forced by the old outgoing Hermite bounds. In the clock-diagonal quotient by $G$, $x$ has at least four distinct spectral components; otherwise $F_5$ is invariant, contrary to the fifth outgoing bound. Since $x_g=0$ and $s$ is supported only at $\theta$, at least **three different labels outside $\theta$** have $x$ nonzero on genuinely live sites (not merely modulo $G$).

Now $F_5$ vanishes at the terminal; the old pair $(e_{14},H)$ is exact with $H=XL_4$, $b_{14}=1/30$. The six independent $G+x\mathcal P_3(c)$ fill the terminal-zero part of $F_6$, since $JH(c)$ is pure with nonzero terminal entry. Hence $x^2=xR(c)$ for a cubic-or-less $R$: the possible $e_g,s$ coefficients both vanish at the two gauged physical readings. This holds on **all** coordinates. At live nonterminal sites off the $s$ carriers the terminal trace gives $H(c_i)=T(c_i)x_i$ for $\deg T\le2$.

## The ordinary census after paying for both carrier sums

Let $I_0$ be the live $s$-dormant sites (not necessarily $x$-dormant). Removing the live $s$-carriers from ordinary $b$ and $bx$ polynomial measures changes neither: all carriers have one actual clock, and $bs=bsx=0$ are genuine old tests (the latter at grade at most six). The full old $bx$ moments through degree six vanish since $x$ costs grade three. There are at most eleven $I_0$ slots, including the physical terminal. Among them $x$ is active at at least three labels outside $\theta$. All active readings on any one label equal $R(c_i)\ne0$. If all $I_0$ active $bx$ pools vanished, the active ordinary weights in at least three groups would cancel, removing at least six $I_0$ sites; at most five remaining, including 14, would supply degree-nine ordinary quadrature. This contradicts the rational $(1-X)$-Gram (multiply the monic product of the at-most-four other labels by $1-X$ and the powers through its degree). This proof remains valid if some remaining dormant happens to share an active label.

Thus the seven $bx$ zero moments require at least eight effective $I_0$ active labels. On them $H=TR$, hence this is a polynomial identity; $T,R$ have degrees two and three, with simple complementary roots in $H$. The $I_0$ $x$-dormant weights integrate $RP$ for $\deg P\le6$, by subtracting the zero $I_0$ $bx$ moments from ordinary quadrature. Their nonterminal labels are roots of $H$ by their actual terminal trace. A degree-five cardinal at each root of $T$ on the six Lobatto sites has nonzero integral against $R$ by the Lobatto rule. Each complementary root therefore needs an actual separate nonterminal $I_0$ $x$-dormant stage.

Eight $I_0$ actives, two such dormants, and the terminal exhaust all eleven $I_0$ slots. As the entire tableau has thirteen live weights, exactly **two** actual $s$-carriers remain, one being 13. Their weights oppose by $bs=0$, and $bsx=0$ with $x_{13}=0$ makes the other carrier's $x$ value zero too. Old physical 1 is live (the ghost is internal), $s_1=x_1=0$ by the actual origin, so it is the earlier of the two complementary dormants, necessarily at $a=0$. The other real physical dormant has clock $b\ne0$ among roots of $L_4$; “real physical” here means an actual stage, with no field-order assumption.

## A paid true input clears both live carriers and the ghost

Set
$$
          K_0=R(c)-x-R(c_g)e_g-R(\theta)s .
$$
It is an original grade-three input with model $R$. It vanishes at every $I_0$ active (where $x=R$), at the separate physical ghost, and at both opposing **live** carriers because they have $x=0,s=1$. Its only possible nonzero numerical readings are the two old complementary dormants and the terminal, even if a carrier shares one of their clocks. The grade-four $(C-a)K_0$ kills the earlier dormant, so its strict advance is zero at the later one. All $F_5$ readers are zero there ($e_g=s=x=0$). Point exactness forces
$$
             0=J[(X-a)R](b)\ \propto\ J[H/(X-b)](b) .
$$
This is impossible at every nonzero root $b$ of $L_4$ by the [previous exact cleared primitive and integer Bézout identity with constant 137](../erk10-three-zero-two-clock-cubic-rank/README.md#multiclock-leading-row), verified in four stock Lean versions. Thus the cubic-rank-three assumption fails. The root/census deductions are mathematical consequences of the genuine graded flags, not an end-to-end formal ERK theorem.
