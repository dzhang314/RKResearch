# Six zero weights and a visible quadratic defect leave four real clean grids

Over a characteristic-zero field, at strict width fourteen and rooted order ten, a visible quadratic defect is impossible at **seven or more** zero weights. At **six** zero weights, a visible defect requires $f_3=2,f_4=3$ and a zero-weight origin, and **no clean live stage has forward clock zero**. The six clean live stages are individually point exact through grade four. Over the reals their six numerical clock labels must form one of the four explicit algebraic grids below. This is not a full exclusion of those four grids; no real stage endpoint changes.

By [full-row uniformity](../erk10-full-row-clock-rigidity/README.md) the actual visible defects have one nonzero amplitude at a single clock $\theta=c_{13}\ne1$; $B d$ spans $h=2bYA-bY^2$. Their ordinary weights sum to zero, so at least two true carriers are needed and the clean live weights alone integrate all clock polynomials through degree nine. They include the actual physical terminal with clock 1. At least six distinct clean live labels are needed by the rational $(1-X)$-weighted quartic Gram argument. This immediately bounds the zero-weight count by six. At equality there are exactly two actual live carriers (one is 13) with opposing nonzero weights, and exactly six distinct clean live stages, one at the terminal. Thus $h$ is their opposition and its ratio to $b$ is equal on both. They match on all genuine $E_7$. None of this restricts the defects on the six ghosts.

The following application of the [masked reverse five-row proof](../erk10-universal-cubic-rank/README.md#a-five-row-obstruction-with-a-missing-base-and-an-optional-equal-carrier) does **not** require $f_3=3$, a Lobatto premise, or extra old ghost axes. In fact for the singleton $h$, the actual $v=hA$ has $V_3=\langle h,v,Cv\rangle$, with $v_{13}=0$. Remove a physical ghost only when $h_i=v_i=b_i=0$ (here $h$ already vanishes at every ghost). The sources $bY^k,h,v$ of *all* used unary moves are zero there, so their advances on the retained $J$ coincide with those of $D^{-1}A_{JJ}^{\mathsf T}D$ after the actual diagonal normalization. No use of a fictitious reverse product or reciprocal zero weight is needed. If the earlier true live carrier has zero $r$ then delete its duplicate linear state only inside this tested bank; otherwise it is retained as the optional unit carrier with nonzero $r$. Every remaining actual ghost has base zero and nonzero $r$. The five genuine nonterminal clean live labels are distinct and have nonzero reflected clocks $1-c$ because the terminal uses clean clock 1 already.

The head calculation proves the first two regular noncarriers after the initial 13 in this retained reverse bank are in fact **two clean live physical rows**. Their unscaled reflected clocks are necessarily $p,2p$ with $p\ne0$: a fifth retained regular state at a third distinct nonzero clock violates the inhomogeneous determinant; a rough or extra-unit-carrier fifth state forces this doubling in the two preceding true regulars. In particular the five nonzero reflected clean labels contain such a pair. Here $p$ is an actual reflected clean clock, not the normalized $p/t$ used before the four-by-four determinant.

If any clean live forward clock were zero, the six distinct clean quadrature nodes would include both endpoints, hence are the ordinary six-point Lobatto set, contrary to its [full nonzero-node doubling exclusion](../../lean/RKCert/ReviewedNative/ERK10UniversalCubicRank.lean). The standard endpoint uniqueness here follows because the four internal factors are orthogonal for $X(1-X)$ through degree three. Therefore old 1, which is always quadratically clean, has zero weight. Also $b_{14}\ne1/30$. Otherwise subtraction of this terminal weight from the degree-nine rule leaves the same moments as the five nonterminal Lobatto masses. Their degree-four Gram is nonsingular (Vandermonde on five distinct nodes, each with nonzero mass); the unique monic degree-five polynomial orthogonal to 1 through $X^4$ is then proportional to $H=XL_4$ and must also be the nonterminal clean node product. This would give a clean live origin.

By the [universal cubic rank](../erk10-universal-cubic-rank/README.md), $f_3=2$. Since $b_{14}\ne1/30$, $f_4=4$ is impossible: the old outgoing gain would make $F_4$ noninvariant, $F_5=F_4+CF_4$ wholly terminal zero, and the actual terminal model $30b_{14}H$ would give $b_{14}=1/30$. Hence $f_4=3$. Now $F_3$ cannot be clock invariant by its outgoing gain; $F_4=F_3+CF_3$. The [unconditional $BF_3$ rank cut](../erk10-invariant-confluent-linear-cap/README.md#unconditional-rank-cuts-for-two-or-more-zero-weights) gives $BF_3=Kh$ on its one visible dirty clock, hence $BF_4=Kh$ too. All six distinct clean live sites are consequently point exact through grade four.

## The exact four real grids

Use the unscaled reflected variable $Z=1-X$. Write the six clean reflected labels as 0 plus the roots of a degree-five polynomial $P$ with nonzero constant term. Ordinary quadrature makes $P$ orthogonal to $1,Z,Z^2,Z^3$ with weight $Z$ on $[0,1]$. By the nonsingular rational Gram and explicit primitive checks, up to one scalar,
$$
 \begin{split}
 P&=J_5+\alpha J_4,\\
 J_5&=462Z^5-1260Z^4+1260Z^3-560Z^2+105Z-6,\\
 J_4&=126Z^4-280Z^3+210Z^2-60Z+5 .
 \end{split}
$$
The coefficient of $J_5$ is fixed by the nonzero quintic leading coefficient. $J_4,J_5$ have exact resultant $964197696\ne0$. Hence $P(p)=P(2p)=0$ forces $J_4(p)\ne0$ and
$$
 \alpha=-J_5(p)/J_4(p),\qquad
 F(p)=84672p^8-282240p^7+388080p^6-287280p^5
 +125090p^4-32760p^3+5040p^2-420p+15=0 .
$$
Indeed $J_5(Z)J_4(2Z)-J_5(2Z)J_4(Z)=-11ZF(Z)$. The terminal weight on this grid is fixed as well:
$$
   b_{14}=\frac{\int_0^1 P}{P(0)}
          =\frac{6\alpha-5}{30(5\alpha-6)},\qquad \alpha\ne -1,5/6,6/5 .
$$
These guards are respectively no clean forward zero, a genuine nonzero terminal weight, and a nonzero constant term in $P$.

The octic is irreducible over $\mathbb Q$ and Sturm isolation gives exactly four real $p$'s, one in each interval
$$
 (0.260,0.261),\quad(0.475,0.476),\quad(0.694,0.695),\quad(0.937,0.938).
$$
The finite evaluation-system statement does not assert the existence of an RK tableau at any root. In particular the visible six-zero chart is impossible over the rationals. The [exact replay](replay.py) verifies the two degree-orthogonal basis polynomials, integer eliminant, resultant, rational irreducibility and Sturm variations; the causal fifth-header scalar proof has the previous four-release native receipt.
