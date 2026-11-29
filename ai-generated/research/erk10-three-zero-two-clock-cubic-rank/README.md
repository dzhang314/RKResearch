# Two hidden dirty labels at exactly three zero weights force old cubic rank two

Over a characteristic-zero field suppose exactly three weights of a strict fourteen-stage rooted order-ten tableau vanish and the entire quadratic defect $d$ is supported at two distinct numerical clock labels. Then
$$
                  F_3=S=\langle d,Cd\rangle,\qquad f_3=2 .
$$
Here $S$ comprises the indicators of its two genuinely dirty clock blocks, since the [three-zero quartic kernel bound](../erk10-three-zero-quartic-kernel/README.md) gives $F_4\cap\ker B=S$ and $d^2\in S$, hence one uniform nonzero defect amplitude per block. This proof treats both a third clean zero-weight stage and a third actually dirty stage sharing one of the two labels. It does not yet exclude the remaining cubic-rank-two tableaux.

## Cubic-rank-three assumption and the exact 8+2 census

Suppose $f_3=3$, giving $f_4=4$ by strict growth into $f_5=5$. Choose $x\in F_3$ complementing $S$; subtract its readings times the two $S$ indicators so $x=0$ at one representative dirty stage of each block. Its live projection is nonzero by the quartic kernel bound. $F_3$ cannot be clock-invariant by the actual outgoing gain $f_4\ge f_3+2$ in that event. Thus $F_4=S+\langle x,Cx\rangle$; $x,Cx$ remain independent on the live set since the full quartic kernel is just $S$. Exactly two live active labels are impossible since the true $(Bx)^{\mathsf T}\in V_2$ cannot be supported on exactly two clocks by [full-row spectral rigidity](../erk10-full-row-clock-rigidity/README.md). So at least three live labels occur, and $F_5=S+x\mathcal P_2$.

In the clock-diagonal quotient by $S$ the image of $x$ has at least four distinct nonzero spectral components: if only three, $F_5$ would be clock-invariant against the true outgoing bound and $f_6=7$. This point does not assume four live labels before the scalar count; an extra ghost component in the quotient is allowed. The six vectors $S+x\mathcal P_3$ are therefore independent old terminal-zero pures by grade six. The true $e_{14}$ zero numerical advance gives $JH(c)$ with nonzero terminal read, so these six vectors fill the terminal kernel in $F_6$. All $F_5$ entries vanish at 14, giving $b_{14}=1/30$ and the trace $H=T_2x$ on all nonterminal **live** sites for $H=XL_4$, $L_4=42X^4-84X^3+56X^2-14X+1$.

The true old square yields $x^2=xR(c)$ up to $S$, $\deg R\le3$. In the chosen gauge the $S$ coefficients vanish by evaluating at the two physical dirty representatives with $x=0$. Thus **on every physical row**, including a third clean ghost and both readings of a repeated dirty block, $x$ is either zero or the literal $R(c)$. If $bx$ pools to zero, each of at least three live active labels cancels its ordinary active mass by this uniformity and needs two active rows. At most five possible ordinary support rows remain including the terminal, impossible for the anchored degree-nine rule. Hence at least eight effective $bx$ labels are required by its seven zero moments. On them $H=T_2 R$, so this is a polynomial identity: $R$ is cubic and $T_2$ quadratic with complementary simple roots in $H$.

The true scalar rule for $R$ is supported on the live $x$-dormants:
$$
 \int_0^1 R(X)P(X)\,dX=\sum_{i\text{ live},\ x_i=0} b_i R(c_i)P(c_i),
                      \qquad \deg P\le6.
$$
Every nonterminal such site has $H(c_i)=0$. The two roots of $T_2$ must each occur as a genuine live dormant: test the displayed identity against its six-node Lobatto cardinal of degree five, which integrates to its nonzero Lobatto weight times $R$ at that root. It follows that **eight distinct active singleton labels, two separate nonterminal dormants at the $T_2$ roots, and the terminal account for all eleven live sites**. A dormant may share its label with one active singleton, but there are no extra live slots.

The room $V_3$ is not entirely live: otherwise $F_5$ would have all internal ghost axes, and the [full dual-rank consequence](../erk10-invariant-confluent-linear-cap/README.md#further-spectral-restriction-in-the-fully-live-dual-case) gives $\operatorname{rank} BF_4\le1$ at three ghosts, whereas it is two here. Every $V_3$ row annihilates $S$. Its ghost block is consequently supported either on the one clean ghost $g$, or as an **opposing contrast** on the two equal-clock dirty peers; in the latter case it is zero at the other dirty singleton. Call the residual numerical clock $\eta$.

## Multiclock leading row

If $h=2bYA-bY^2$ has more than one active clock, $V_2=h\mathcal P_1$ and $V_3=h\mathcal P_2$. Its residual ghost block is nonzero by the preceding paragraph. Therefore $Bx=\kappa(C-\eta)h$ with $\kappa\ne0$: the affine factor for $Bx$ must vanish at a nonzero $h$ ghost reading. Away from $\eta$, the eight live active singletons are exactly the $h$-active sites, giving eight different labels outside $\eta$; all live $x$ at $\eta$ are zero. There are thus exactly nine physical $h$ labels. Eight have a single nonzero $h$ entry, so the pooled measure is not zero; its eight zero moments show **every** one of the nine pools is nonzero, including $\eta$. The means of $x$ with weights $h$ are a cubic-or-less polynomial by the five $h x$ moments on these nine labels. On the eight singletons it is $R$, hence $R$ everywhere.

If the residual is a dirty pair, the genuine indicator $s_\eta\in F_3$ of that block pays $h(s_\eta x)=0$ (actual grade six), so its two opposite $h$ coefficients see **equal physical $x$**. Their contributions to both $h$ and $hx$ cancel. A nonzero pooled $h$ at $\eta$ needs a live nonterminal dormant there, so $\eta$ is a $T_2$ root and $R(\eta)\ne0$. All live $x$ there are zero, contradicting its nonzero mean $R(\eta)$.

If instead $g$ is a clean ghost, and $\eta$ is not a live nonterminal dormant label, its only $h$ reading is at $g$; the mean gives $x_g=R(\eta)$. If there is a live dormant at $\eta$, then $R(\eta)\ne0$ and the mean still forces $x_g\ne0$, hence $x_g=R(\eta)$ by the actual square. The same mean then forces that live dormant's $h$ reading to be zero. This includes the possible original $g=1$ without setting either its weight or its $h$ read to a different value.

Let $a,b$ be the two complementary-root labels in order of their **physical live dormant** occurrences. The latter $b$ is nonzero. Indeed if 0 is a complementary root then $R(0)\ne0$ whereas $x_1=0$; old 1 cannot be the clean ghost since $x_g=R(\eta)$, and is not a dirty stage. It is therefore the genuine first live dormant. The grade-three input $K=R(c)-x-\sum_{j\text{ dirty}}R(c_j)e_j$ is valid since these two distinct dirty axes belong to $S$; both have $x=0$ in the chosen gauge. At the third, clean ghost the input is zero by the physical equality just earned. On the live sites it can survive only at the two true dormants and the terminal. Multiply by $C-a$ to kill the earlier live dormant; the actual grade-four input has zero predecessors at $b$, where all true $F_5$ errors vanish ($x=0$ there). Its zero advance therefore requires
$$
           J[(X-a)R](b)=0,\qquad (X-a)R\propto H/(X-b).
$$
This scalar is nonzero at **every interior root $b$** of $L_4$: at such a root
$$
        60\,J[H/(X-b)](b)=504b^3-686b^2+259b-24=:P(b).
$$
One computes this by integrating $(H(X)-H(b))/(X-b)$ and reducing in $b$ modulo $L_4$. The coprimeness has the integer certificate
$$
 -7(3816b^2-3754b+721)L_4(b)
 +2(1113b^3-1806b^2+854b-108)P(b)=137 .
$$
The [portable ring receipt](../../lean/RKCert/ReviewedNative/ERK10ThreeGhostCubicRank.lean) verifies both the cleared remainder and this Bezout identity. The nonzero scalar therefore excludes the whole clean-ghost multiclock case.

## Single leading clock

If $h$ has one clock, $V_2=\langle h,Bx\rangle$ and $V_3=\langle h,Bx,CBx\rangle$ by the eight live $x$ labels. Thus $h$ again has a nonzero residual ghost reading, at the sole label $\eta=c_{13}$ (old 13 is live with $h_{13}\ne0$). At this fibre there is at most one live active $x$ and at most one nonterminal dormant, from the eight-plus-two census. If the residual is a dirty pair, $h(s_\eta x)=0$ again equates the two actual ghost $x$ values, so the ghosts cancel from $h1=h x=0$. On the at-most-one active nonzero live $x$ site this forces its $h$ to vanish, and the remaining at-most-one zero-$x$ site likewise. Impossible at 13.

For the clean $g$ case there is at most one live site of each nonzero and zero $x$ type at $\eta$. If $R(\eta)=0$, no live site there could be $x$-active, and any nonterminal live dormant label has $R\ne0$, impossible already at 13. Otherwise $x_g$ is either 0 or $R(\eta)$, and $h1=h x=0$ cancels the $h$ coefficients separately on those two groups. Since $h_g$ and $h_{13}$ are nonzero, the only possible cancellation at 13 is with $g$, so $x_g=x_{13}$. Both rows are quadratically clean, have the same clock, and the actual old $F_4=S+x\mathcal P_1$ gives identical evaluations on **all** $E_4$ there. Physical $g<13$. The [genuine matched-stage revival theorem](../ERK10-REVIVING-MATCHED-ZERO-WEIGHT-STAGES.md) makes both weights nonzero, preserving every rooted test through order ten. It preserves the old quadratic vector here (two equal clean readings and identical clocks), leaving exactly the two original dirty ghosts at their different clocks. Their [characteristic-zero two-distinct-invisible theorem](../ERK10-TWO-INVISIBLE-DISTINCT-CLOCKS-EXCLUSION.md) excludes this tableau. This finishes the old cubic-rank-three assumption.
