# The monochromatic many-label ERK16 remainder has fifteen singleton seeds and a quartic-or-lower effective fit

**Theorem.** Use the original real strictly explicit 25-stage ordinary order-sixteen chart with \(f_8=9\), zero first reverse seed, \(L_6=E_8^\perp\) of rank seven, and \(n\ge15\) numerical quadratic-seed labels. Suppose the nonzero extra restriction outside the physical seed support is on a single numerical clock \(\eta\) and reaches an original nonunit live zero-seed site. Then the true fifth seed fit has rank three and exactly fifteen physical seed sites, at fifteen distinct clocks. There is an actual degree-at-most-four effective contrast, with base vanishing at \(\eta\), having five or six numerical labels. This is a reduction, not an exclusion of this single-clock chart.

Write \(y=1-c\), \(Y=\operatorname{diag}(\mathbf y)\), \(\mathbf d\) for the actual quadratic reverse seed and
\[
 D_j=\mathbf d\,\mathbb R[Y]_{\le j-1}(\mathbf y),\quad
 L_6=D_6+\mathbb R\ell,\quad
 S_0=\{i:d_i=0\},\quad
 J=\{i\in S_0:y_i b_i\ne0\},\quad
 M=\{i\in J:\ell_i\ne0\}.
\]
Thus \(M\ne\varnothing\) and \(\eta\ne0\). Let \(G=S_0\setminus(J\cup\{o,t\})\) with \(h=|G|\), where \(o,t\) are literal endpoints. These definitions distinguish the physical \(M\)-sites from other sites at the same numerical clock.

## 1. First fit, actual extra read and an effective polynomial pair

The [literal rank and clock-step inputs](../erk16-width25-eighth-nine-literal-single-clock-zero-fit-all-labels/README.md) apply at either actual reverse rank and give \(f_5,f_6,f_7=5,6,7\) with the true successive clock spans. For \(w\in F_5\), the paid \(dw\in E_8^\perp\) is seed-supported and hence belongs to \(D_6\), giving the actual polynomial first fit \(dw=dQ_w(\mathbf y)\), \(\deg Q_w\le5\). This fit is positive: if \(\ell\) is wholly supported in \(J\) its positivity is in the cited single-clock lemma; otherwise its mixed offseed support falls under the [literal offseed fit](../erk16-width25-eighth-nine-literal-offseed-fit/README.md). The true \(F_6\) trace is its polynomial clock span and has one extra dimension by top degree and separation on the \(n\ge15\) labels. Thus the common seed kernel \(U\) in \(F_5,F_6\) is invariant, of rank \(5-r\), with \(r\) the seed fit rank. The [universal grade-four one-head theorem](../erk16-universal-grade-four-one-head/README.md) gives \(r\ge3\). The consecutive basis of the first fit is \(Q_0,YQ_0,\ldots,Y^{r-1}Q_0\), with \(\deg Q_0\le6-r\), by the same one-dimensional total mark increase.

The true \(\mathbf b\odot F_7\) annihilates \(E_8\) at grade cost \(7+8+1=16\); on \(S_0\) write its restriction as \(\lambda(w)\ell|_{S_0}\). At an actual mark \(\lambda(Yw)=\eta\lambda(w)\), since that restriction has just one numerical clock. If \(\lambda(w)=0\) and \(w\in F_5\), the ordinary fit \(\mathbf b\odot w=\mathbf d B_w(\mathbf y)\) has \(\deg B_w\le3\): its two clock marks are still offseed-zero in \(F_7\), so comparing their degree-five fits on the \(n\ge15\) labels proves the bound. Partners of marked polynomial traces are the corresponding marks, by pointwise comparison on the true seeds.

There are three ways to choose the effective pair \(Q,B\).

* **Inactive** (\(\lambda|_{F_5}=0\)), including mixed support at a silent offseed site: every first fit is realized with \(\lambda=0\). The base's partner \(B_0\) has degree at most \(4-r\), by comparing all \(r\) marked partners. Take \(Q=(Y-\eta)Q_0,\ B=(Y-\eta)B_0\).
* **Vertical** (\(\lambda|_U\ne0\)): every first fit again has some lift with \(\lambda=0\), by subtracting a member of \(U\). The same marked partner bounds hold, so take that same effective pair \(Q,B\). This branch can only occur when the extra restriction is wholly in \(J\): any nonzero offseed entry outside \(J\) at this clock \(\eta\ne0\) has \(b_i=0\) and would kill \(\lambda\) identically.
* **Active graph** (the remaining case, \(\lambda|_{F_5}\ne0\) and \(\lambda|_U=0\)): the read is determined by the original first fit. The seed kernel at \(F_6\) is still \(U\), so its augmented trace with \(\lambda\) is still a graph (all \(Y\)-marks of the lifts have the \(\eta\)-marked offseed read). This yields \(\lambda(Y^jQ_0)=\eta^j\lambda(Q_0)\) for the consecutive basis. The \(r-1\) consecutive polynomials \((Y-\eta)Q_0,\ldots,Y^{r-2}(Y-\eta)Q_0\) therefore have actual lifts with \(\lambda=0\). Take \(Q=(Y-\eta)Q_0\) and its partner \(B\) from these lifts; the partner bound is \(\deg B\le3-(r-2)=5-r\).

In all cases, \(\deg Q\le7-r,\ \deg B\le5-r\), \(Q\ne0\), \(Q(\eta)=0\), and \(b_i Q(y_i)=d_i B(y_i)\) at every physical seed site. Thus the original effective contrast
\[
                 \mathbf W=Y\mathbf b\odot Q(\mathbf y)
                              -\mathbf d\odot YB(\mathbf y)
\]
is supported on \(J\) and has no nonzero entry at numerical clock \(\eta\). The scalar contrast moments are \(I_{0,1}(YQP)\) for multiplier degrees at most ten: the ordinary scalar input has degree at most \(5+10=15\), and the signed seed input at most \(3+10=13\). These are the actual order and reverse seed payments, not moments of a new tableau.

## 2. Paid right ports exclude every rank other than three

At every actual \(J\)-site with \(y_i\ne\eta\), any row in \(L_6=D_6+\mathbb R\ell\) vanishes. Hence for multipliers \(R\) with \(\deg(YRQ)\le6,\ \deg(YRB)\le4\), the paid reverse scalar primitive and the actual \(N(dYRB)\) term give
\[
           (N(R(Y)\mathbf W))_i=b_i I_{0,y_i}(YRQ).
 \tag{1}
\]
The effective contrast only uses such receivers. If \(r\ge4\), its base degree is at most three and its partner degree at most one, so every mask \(R\) of degree at most two is paid in (1).

For \(r\ge4\) there are at least two distinct effective contrast labels: if there were at most one, the square of their nodal hull times \(Q\), used as a multiplier in the scalar moment law, would give the impossible positive integral of \(YQ^2\) times that square. The three true stopped right masks \(1,Y,Y^2\) at the latest contrast and the two true masks \(Y-a,Y(Y-a)\) at the latest different clock give the [paid cubic veto](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements). They kill every nonzero degree-at-most-three fit, contradicting \(Q\ne0\). Thus \(r=3\).

At rank three, \(\deg Q\le4,\ \deg B\le2\), so masks through degree one are still exact in (1). If there are at most three effective numerical contrast labels, the square of their nodal hull times \(Q\) has degree at most ten and again contradicts positivity using the true moment law. If there are four labels, their hull multiplied by powers zero through six gives the seven weight-\(Y\) moments. The two genuine latest right stops and the preceding different-clock stop give the [weak-four quartic exclusion](../erk16-paid-weak-four-quartic-second-stop/README.md) for degree four, and the [low-degree weak-four exit](../erk16-paid-low-degree-weak-ports/README.md) for degree at most three. Thus there are at least five effective labels.

## 3. Original physical saturation and the remaining profiles

In the inactive and graph cases \(U\subseteq\mathcal H\), the compensated blind space of rank \(h\), because its seed trace and \(\lambda\)-read are both zero. Hence \(h\ge2\) and \(|M|\ge1\). In the vertical case \(U\cap\ker\lambda\subseteq\mathcal H\) has rank one, so \(h\ge1\); a seed-null pure column with nonzero \(\lambda\) has its nonzero ordinary weighted entries exactly on \(M\). Its ordinary mass is zero, so \(|M|\ge2\). In both cases \(m+h+|M|\ge18\). The physical sets of seeds, \(G\), \(M\), true effective contrasts and terminal are mutually disjoint, since the effective fit is zero at \(\eta\). They give
\[
                     m+h+|M|+v+1\le25,\qquad v\ge5 .
\]
If \(m+h+|M|=19\), there are exactly five distinct physical effective contrasts and no spare original stage. The literal origin is then seed, in \(M\), or a true effective contrast. If seed, the original \(Q_0\)-lift is anchored at the origin so \(Q_0(1)=0\); if in \(M\), then \(\eta=1\). In either case the effective fit has root 1 and there is no actual effective contrast at 1. The latest two reverse stops and the penultimate different-clock mask from (1), and the six true hull moments (multipliers \(Z_5Y^j\) for \(0\le j\le5\)), give the already checked [root-one reverse-only exclusion](../erk16-width25-five-contrast-root-one-reverse-only/README.md). If the origin is a true effective contrast, its label 1 is the first physical role and the other four are distinct nonzero nonunit labels. The same three right stops and six hull moments give the [characteristic-zero five-contrast reverse-only exclusion](../erk16-width25-five-contrast-reverse-only-charzero/README.md). Neither scalar certificate presumes numerical order, a left stop, or any original weight sign.

This rules out \(m+h+|M|=19\). Thus \(m=15\), \(n=15\), and \(m+h+|M|=18\), with \(v=5\) or \(6\). The inactive/graph profiles have \(h=2,|M|=1\); the vertical has \(h=1,|M|=2\). In the vertical profile a seed-null column with nonzero \(\lambda\) has equal nonzero values at the two original \(M\)-sites: its ordinary mass and that of its square are zero, forcing equality of the two values and opposite weights. Its compensated blind part lies in the rank-one \(U\cap\ker\lambda=\mathcal H\); subtracting this part puts the actual indicator of \(M\) in \(U\). No reduction of a whole tableau or larger unconditional stage floor is claimed.
