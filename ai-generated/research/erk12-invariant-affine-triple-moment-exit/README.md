# An affine triple excludes its nondegenerate first- and second-moment chart

**Scope.** Work over a characteristic-zero field, with a strict width-eighteen, ordinary order-twelve ERK tableau of minimum pure sextic rank. Set \(p=17,t=18\) in one-based physical coordinates. Assume the original first residual \(\boldsymbol{\ell}^{\mathsf T}\) is a nonzero multiple of the contrast between stage \(t\) and its earlier mate \(x\), at one actual clock. The true annihilator of \(E_9(A)\) is spanned by this contrast and the one affine contrast between the actual stage \(p\) and earlier stages \(a<d\) of a second common clock, distinct from the first. The three stages \(a,d,p\) agree on \(E_4(A)\). More precisely, define the row contrasts by

$$
D_x\coloneqq \mathbf e_t^{\mathsf T}-\mathbf e_x^{\mathsf T},\qquad
D_z\coloneqq \mathbf e_p^{\mathsf T}-(1-\theta)\mathbf e_a^{\mathsf T}
                -\theta\mathbf e_d^{\mathsf T},\qquad\theta\notin\{0,1\}. \tag{1}
$$

This is the nonalgebraic three-site shape of the separate distinct-clock eigen chart. Here \(x,a,d\) all lie in the literal first sixteen; \(\boldsymbol{\ell}^{\mathsf T}=\alpha D_x\) with \(\alpha\ne0\). Define

$$
M_1\coloneqq b_d+b_p\theta,\qquad M_2\coloneqq b_d+b_p\theta^2. \tag{2}
$$

The stated chart is impossible if both \(M_1\) and \(M_2\) are nonzero. The proof leaves the two zero-moment cases separate. This is a new written guarded result, not a new unconditional stage count or an end-to-end Lean theorem.

## 1. Fold the true numerical space and locate the only nonlinear defect

The original \(E_9(A)\) is exactly the image of the linear map \(S\) taking a retained first-sixteen column and setting the two later coordinates to its \(x\) value and to the affine combination \((1-\theta)a+\theta d\), respectively. This is just the common kernel of the two independent displayed contrasts (1). It preserves the constant column and intertwines the original and retained diagonal clock maps. Let \(B\) be the actual strict first-sixteen matrix and \(\mathbf w^{\mathsf T}=\mathbf b^{\mathsf T}S\). Strictness preserves all retained values of all rooted profiles; the two affine equations are only asserted through size ten.

The folded tableau has ordinary order ten. At size eleven the \(x\) term is still exact, since \(D_x\) is a multiple of the first residual and annihilates \(E_{10}(A)\). Thus the entire missing output is \(b_p D_z\boldsymbol{\Phi}_u(A)\). In particular \(b_p\ne0\), since otherwise the width-sixteen folded tableau would already have ordinary order eleven, against the checked field floor.

Write \(\boldsymbol\eta^{\mathsf T}\coloneqq D_z A S\). On an extension of a size-ten child \(v\), the missing amount is \(b_p\boldsymbol\eta^{\mathsf T}\boldsymbol{\Phi}_v(B)\). For a nonunary root, each root branch produces a profile of size one larger than its child. In a size-eleven tree at most two children can have size at least five, and if two do, they are the only children and each has size exactly five. A factor from a child of size at most four is constant across \(a,d,p\), by the assumed equality on \(E_4(A)\). Consequently every nonunary tree has no defect except potentially a binary root with child sizes \((5,5)\). In that case let \(\Delta F,\Delta G\) be the differences, between \(d\) and \(a\), of the two individually extended child profiles. Their value at \(p\) is the affine value with parameter \(\theta\). Multiplying and subtracting its linear interpolant shows the missing scalar output is \(b_p\theta(\theta-1)\Delta F\,\Delta G\).

## 2. A strict affine change cancels exactly the binary error and matches the whole bilinear form

Let \(\mu=M_2/M_1\ne0\). Let \(T\) on the first sixteen coordinates be the identity except at physical row \(d\), where it takes \((1-\mu)a+\mu d\). Both \(T\) and \(T^{-1}\) are lower triangular, because \(a<d\), and \(T\mathbf1=\mathbf1\). They commute with the actual diagonal clock, since \(a,d\) share a clock. Define the changed data by

$$
B'\coloneqq TBT^{-1},\qquad
\mathbf w'^{\mathsf T}\coloneqq \mathbf w^{\mathsf T}T^{-1},\qquad
\boldsymbol\eta'^{\mathsf T}\coloneqq \boldsymbol\eta^{\mathsf T}T^{-1},\qquad
J\coloneqq ST^{-1}. \tag{3}
$$

The matrix \(B'\) is strict. Through size ten, its numerical profiles are precisely \(T\) times the old profiles: in the rooted recursion \(B'T=TB\), and an affine change preserves a product when at most one of the two component factors varies between \(a\) and \(d\). The same child-size count as in section 1 shows this holds through size ten, and at size eleven except for the two independent large branches \((5,5)\). Unary size-eleven profiles transform exactly, since their child has size ten and the outer operation is ordinary matrix multiplication.

For a binary root with child sizes \((5,5)\), the new weighted output minus the old folded output is \(w'_d\mu(\mu-1)\Delta F\,\Delta G=(\mu-1)M_1\Delta F\,\Delta G\). This matches the missing \(b_p\theta(\theta-1)\Delta F\,\Delta G\) because \(M_2-M_1=b_p\theta(\theta-1)\). Thus the changed tableau has ordinary order ten and exactly the unary size-eleven defect \(b_p\boldsymbol\eta'^{\mathsf T}\) acting on the true child profile.

More strongly, for all retained columns \(\mathbf u,\mathbf v\), there is the exact bilinear identity

$$
(S\mathbf u)^{\mathsf T}\operatorname{diag}(\mathbf b)(S\mathbf v)
=(T\mathbf u)^{\mathsf T}\operatorname{diag}(\mathbf w')(T\mathbf v). \tag{4}
$$

To check (4), the first-clock copy just adds \(b_t\) to the earlier mate, and all unaffected coordinates are unchanged. On \(a,d,p\), each \(S\)-lift is the value of an affine function at parameters \(0,1,\theta\). The original mass, first moment and second moment at those three parameters are \(b_a+b_d+b_p,M_1,M_2\). The new two masses at parameters \(0,\mu\) are \(w'_a,w'_d\); they have the same mass, \(w'_d\mu=M_1\), and \(w'_d\mu^2=M_2\). The product of the two affine functions is quadratic, proving (4) on the entire retained space, not only on size-eleven root products. Equivalently \(J^{\mathsf T}\operatorname{diag}(\mathbf b)J=\operatorname{diag}(\mathbf w')\).

## 3. The exact unary repair and bilinear match contradict the full copied space

The first reflected residual of \(B'\) is \(-b_p\boldsymbol\eta'^{\mathsf T}\). Indeed both \(\boldsymbol{\ell}^{\mathsf T}\) and \(\boldsymbol{\ell}^{\mathsf T}A\) annihilate the original image of \(S\). The latter implies \(D_xAS=0\). The difference between \(\mathbf b^{\mathsf T}AS\) and \(\mathbf w^{\mathsf T}B\) is therefore \(b_pD_zAS=b_p\boldsymbol\eta^{\mathsf T}\). Fold the actual reflected diagonal and apply \(T^{-1}\) to obtain the asserted residual.

The row \(\boldsymbol\eta'\) annihilates the true smaller prefix space through size nine, since \(A E_8(A)\subset E_9(A)\). It is nonzero, as otherwise all size-eleven equations would hold for \((B',\mathbf w')\). The actual \(E_8(A)\) has dimension fifteen. It is therefore exactly \(J\ker\boldsymbol\eta'^{\mathsf T}\). For every such vector the actual advance intertwines with the changed prefix: \(AJ\mathbf v=JB'\mathbf v\), because the advance lies in \(E_9(A)\) and its retained physical coordinates are the strict prefix advance. Since \(J\) commutes with the clock, the first three reflected adjoints of \(B'\) vanish on this genuine kernel, by the paid original order-twelve tests.

Use the checked strict unary-gap/floor adapter with the ordinary order-eleven floor at width sixteen. It first earns nonzero literal last weight and reflected clock. Normalize each of the three reflected adjoints at that last coordinate to obtain the required three row identities. The same adapter then forces the last two retained stages to be parallel with a common off-unit clock and both output weights nonzero. Their two \(\boldsymbol\eta'\) coordinates are proportional to their respective weights. Hence their balanced coordinate column \(\mathbf v\), with values \(w'_{16}\) at 15 and \(-w'_{15}\) at 16, lies in \(\ker\boldsymbol\eta'^{\mathsf T}\). The lift \(J\mathbf v\) is an actual single-clock eigenvector in \(E_8(A)\). The two measured backward clock descents make it lie in \(E_6(A)\).

For any \(\mathbf f\in F_5(A)\), there is a unique transformed retained column \(\mathbf f'\) with \(\mathbf f=J\mathbf f'\). The product of \(J\mathbf v\) with \(\mathbf f\) is genuinely paid as a pure grade-eleven product. Thus its true original output is zero, and (4) gives

$$
0=w'_{15}w'_{16}\bigl(f'_{15}-f'_{16}\bigr). \tag{5}
$$

Both weights are nonzero. The two transformed coordinates therefore agree on all such pure columns and on all clock polynomials. The original measured one-clock numerical fibre lift \(E_9\to E_5\) transfers to transformed coordinates, since \(T\) only combines rows of the same clock. This forces the two transformed retained evaluations to agree on every original \(E_9(A)\) column. But \(J\) maps the entire width-sixteen coordinate space bijectively onto \(E_9(A)\), so those two evaluations are independent. Contradiction.

When \(\theta\notin\{0,1\}\) and \(b_p\ne0\), the two moment exceptions \(M_1=0\), \(M_2=0\) cannot occur together. No resolution of either exception, or of the separate same-clock rank-two affine block, is claimed here.
