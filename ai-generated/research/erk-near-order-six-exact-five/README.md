# Exact order five with arbitrarily small sixth-order residual at six stages

**Theorem.** There is a rational one-parameter family of six-stage explicit RK tableaux satisfying all 17 order conditions through order five **exactly**, including for nonzero parameter. For a positive parameter $t\le1/10$, the maximum factorial-cleared order-six residual and largest absolute coefficient obey
$$
 \delta\coloneqq\max_{|\tau|=6}
  |\tau!\,\mathbf b^\mathsf T\!\boldsymbol\Phi_\tau(A)-1|=t,
 \qquad
 M\coloneqq\max(1,\max_{i,j}|a_{ij}|,\max_i|b_i|)
  =5/t+O(1).
 \tag{1}
$$
In particular the sixth-order target lies in the closure of the order-six elementary weights of the **exact order-five**, six-stage class. The six-stage lower bound for exact order six is unchanged: no member of this family has order six.

This is stronger than the earlier [uniform head approximation](../erk-near-order-uniform-euler-head), which only has exact order two. It is a simultaneous first-pair and last-pair coalescence, not a perturbation of the uniform three-node head.

## 1. Choose the clocks, quadrature, and strictly lower triangular matrix

Write
$$
 u\coloneqq t,\qquad v\coloneqq1/4,\qquad
 w\coloneqq2/3,\qquad x\coloneqq1+t,\qquad
 \mathbf c\coloneqq(0,u,v,w,x,1)^\mathsf T .
 \tag{2}
$$
Set $b_2=0$. Choose $b_1,b_3,b_4,b_5,b_6$ as the five Lagrange quadrature weights on the nodes $0,v,w,x,1$, integrating polynomials over $[0,1]$. Define
$$
 \begin{aligned}
 r_3&\coloneqq b_3(1-v),&r_4&\coloneqq b_4(1-w),&
 r_5&\coloneqq b_5(1-x),\\
 X&\coloneqq\frac{5w-2}{120v(w-v)},&
 Y&\coloneqq\frac{2-5v}{120w(w-v)}.
 \end{aligned}
 \tag{3}
$$
The nonzero-stage entry of row two is $a_{21}=u$. Give the remaining entries in columns 3 through 5 the following values:
$$
 \begin{aligned}
 a_{43}&=\frac{w(w-v)}{3v^2(2-5v)},&
 a_{54}&=Y/r_5,&
 a_{53}&=(X-r_4a_{43})/r_5,\\
 a_{65}&=r_5/b_6,&
 a_{64}&=(r_4-b_5a_{54})/b_6,&
 a_{63}&=(r_3-b_4a_{43}-b_5a_{53})/b_6 .
 \end{aligned}
 \tag{4}
$$
For each row $i=3,4,5,6$ choose $a_{i2}$ to make its second simplifying condition exact, and then $a_{i1}$ to give its prescribed row sum:
$$
 a_{i2}=\frac{c_i^2/2-\sum_{3\le j<i}a_{ij}c_j}{u},
 \qquad a_{i1}=c_i-\sum_{2\le j<i}a_{ij}.
 \tag{5}
$$
Equations (2)--(5) specify the rational family without expanding lengthy entries. All divisors are nonzero for $t>0$; the explicit rational entries and pole residues are also included in the replay receipt.

## 2. Why these formulas pay the lower order exactly

The construction permits the first stage-order defect only at stage two:
$$
 A\mathbf c-\mathbf c^{\odot2}/2=-u^2\mathbf e_2/2.
$$
The quadrature gives $B(5)$, and (4) gives the $D(1)$ identities in columns 3 through 6 of $A$:
$$
 \mathbf b^\mathsf T\!A=\mathbf b^\mathsf T(I-C),
 \qquad C\coloneqq\operatorname{diag}(\mathbf c).
$$
The remaining two columns follow by applying both sides to $\mathbf c$ and $\mathbf1$, using $B(5)$, (5), and $u\ne0$.

There are two additional moment equations of interest:
$$
 \mathbf b^\mathsf T\! CA\mathbf e_2=0,\qquad
 \mathbf b^\mathsf T\! CA\mathbf c^{\odot2}=1/15.
 \tag{6}
$$
They are equivalent, after using (5) and $D(1)$, to the two linear equations $Xv+Yw=1/24$, $Xv^2+Yw^2=1/60$ for the weighted column sums $X=r_4a_{43}+r_5a_{53}$ and $Y=r_5a_{54}$. Solving gives (3). This explains all the coefficients in (4) except $a_{43}$. That free parameter is chosen to pay the six-vertex chain exactly:
$$
 \mathbf b^\mathsf T\!A^5\mathbf1
 =b_6a_{65}a_{54}a_{43}a_{32}a_{21}
 =Y a_{43}v^2/2=1/720.
$$

The root-product and extension rules now verify the 17 order conditions through order five. To see the organizing mechanism, set $\mathbf d_j=A\mathbf c^{\odot(j-1)}-\mathbf c^{\odot j}/j$. The grade-three deviation from the reference polynomial weight is supported at $\mathbf e_2$; grade-four deviations additionally use $A\mathbf e_2$ and $\mathbf d_3$. At grade five one applies $A$ and $C$ to these deviations and introduces $\mathbf d_4$; products of two grade-three defects are again supported at $\mathbf e_2$. The functional $\mathbf b^\mathsf T$ annihilates all these deviations by $b_2=0$, $D(1)$, $B(5)$ and (6). For example $\mathbf b^\mathsf T C\mathbf d_3=1/15-(1/3)(1/5)=0$, and $D(1)$ gives $\mathbf b^\mathsf T\!A\mathbf d_3=0$. The symbolic replay also checks every one of the 17 original tree equations directly.

## 3. Exact expressions for the sixth-order defects

The particular relation
$$
 5vw-2v-2w+1=0
$$
holds at $v=1/4,w=2/3$. This makes it possible for all residuals of the next order to tend to zero while retaining the paid identities. Direct application of the rooted-tree recursion gives the following complete multiset of the 20 normalized sixth-order defects, where the sign convention is $\tau!\,\mathbf b^\mathsf T\!\boldsymbol\Phi_\tau(A)-1$:

| Normalized defect | Number of trees |
|---|---:|
| $0$ | 6 |
| $-t/120$ | 3 |
| $-t(35t+4)/60$ | 2 |
| $t/30$ | 2 |
| $t/5$ | 1 |
| $t/24$ | 3 |
| $t(35t+4)/12$ | 1 |
| $-t/6$ | 1 |
| $-t$ | 1 |

Each equation is an identity in the rational function field $\mathbb Q(t)$, not an approximate fit. The last row is the tree obtained by extending the two-leaf bush three times. The replay lists the individual trees as well as the rational residual expressions. The absolute maximum is exactly $t$ on $0<t\le1/10$; this proves exact order five and (1).

The leading coefficient poles include
$$
 ta_{51},ta_{61}\longrightarrow-5,\qquad
 ta_{52},ta_{62}\longrightarrow5,\qquad
 tb_5\longrightarrow-1/180,\quad tb_6\longrightarrow1/180.
 \tag{7}
$$
The residues of every other coefficient are no larger in magnitude. Hence $M=5/t+O(1)$ and $\delta M\to5$ on this family.

## 4. Conditioning penalty from the two different collisions

The large signed output weights and the large signed internal coefficients overlap: both occur at stages 5 and 6. Independent relative perturbations to the raw coefficients of $A$, leaving $\mathbf b$ fixed, can therefore cause a greater penalty than their single largest pole suggests. For uncertainty $\eta$, the exact worst possible second-order residual change is
$$
 \eta\,2\sum_{i>j}|b_i a_{ij}|,
 \qquad
 t^2\left(2\sum_{i>j}|b_i a_{ij}|\right)\longrightarrow2/9.
 \tag{8}
$$
The first equality follows from the linearity of the equation $2\mathbf b^\mathsf T\! A\mathbf1=1$ in those entries. Its limiting constant follows directly from (7): there are four products with absolute leading coefficient $5/180$.

This is also the correct exponent for the maximum relative Jacobian sensitivity of every order residual through six. The unperturbed stage weight vectors stay bounded: the first two stage values differ by $O(t)$ on every fixed tree, and each remaining row has opposing $1/t$ poles only in its first two entries, all other row entries being bounded. Induction over stages then shows boundedness. Independent relative perturbations of size $\eta$ change these bounded vectors by $O(\eta/t)$ when $\eta/t\le1$; the perturbation of the first-pair difference remains of this size even if its exact cancellation is lost. The output weights have at most simple poles, so every normalized elementary weight changes by $O(\eta/t^2)$. The lower bound (8) matches this exponent.

Consequently minimizing the maximum actual adversarially perturbed order residual (through order six) on this one-parameter family gives $\Theta(\eta^{1/3})$: balance the exact residual $t$ against $\Theta(\eta/t^2)$. The unsigned tree monomial mass is far larger, $\Theta(t^{-6})$, attained in exponent by the six-vertex bush at the last stages. These statements concern deterministic independent coefficient uncertainty, not ordinary nearest-even rounding or accumulated time-stepping error. No optimality over all exact-order-five tableaux is claimed.

## Exact replay

    python -B near6.py

Requires Python, SymPy, gmpy2, and the shared rooted-tree enumerator in the earlier [all-order approximation packet](../erk-near-order-p-stage-closure). The replay verifies all 37 tree identities in $\mathbb Q(t)$, all coefficient-pole limits, the exact second-order sensitivity constant, and 185 additional exact rational tree checks at five finite parameter values, including $10^{-30}$. No Lean formalization or new exact stage-count bound is claimed.
