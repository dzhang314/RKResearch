# ERK12: the first receiver rules out eleven anchored raw positions

**Scope.** Keep the real order-twelve width-19 earlier-localized aligned invariant-third chart, with \(BF_5=0\), \(U\) clock invariant,
\[
   F_3\subseteq U,\quad F_5=U\oplus\operatorname{span}\{w,Cw\},
   \qquad f_6=7 .
\]
The [invariant two-head rank lemma](../../PROOF-CORE.md#the-invariant-two-head-application)
gives \(f_3=2,\ F_4=U+\mathbb Rw,\ f_4=4\), and
\(\dim V=6\) for \(V=U+wP_2(C)\).
Use the raw-head ledger and \(hE_9=0,\ \sigma E_8=0,\ \operatorname{Ann}(E_6)=hP_3(C)+\mathbb R\sigma\), with localized \(\sigma\) whose last support \(p\) is raw. Assume exactly eleven raw positions excluding the literal origin, and seven living sites outside the literal origin with pairwise distinct clocks. This includes eight distinct living stages and seven living stages with raw literal origin. There is no restriction on whether the pole or a later living clock is zero.

**Goal.** The first living site after the origin is exact through grade five but cannot be exact through grade six. We show that the prefix forces precisely this extra order.

## The true sixth trace and a strict comparison

The anchored raw space has joint kernel \(V\) for \(hP_3(C),\sigma\) by the ledger. Take \(G\in F_6\setminus V\). Its living trace outside the literal origin is nonzero: otherwise \(G\) is raw and anchored, hence in \(V\). Its six moments against \(bC^j,\ 0\le j\le5\), vanish. Since the seven living clocks in question are distinct and \(G_1=0\), Vandermonde forces a nonzero \(G\)-read at **each** of these seven sites.

Use the [one-coordinate comparison](TWO-HEAD-LIVING-ORIGIN.md#one-strict-comparison-for-every-pole) of the localized reconstruction. Delete only \(p\) by \(\pi\), and lift by \(S\) with
\[
 \pi S=I,\qquad S\pi=I-e_p\sigma/\sigma_p,\qquad
 B_*=\pi A S,\qquad h_*=hS .
\]
This is strict: the missing read uses only earlier same-clock donors. Clocks are retained since \(S\mathbf1=\mathbf1\). Products project exactly, and for every \(z\in E_8\), \(B_*\pi z=\pi Az\). Thus all actual profiles through grade nine project by \(\pi\). We need no order-twelve claim about this comparison.

On the ten remaining anchored raw sites the direct sum of the separate \(h_*\)-kernels is exactly \(\pi U\), because \(S\) restores local \(\sigma\)-neutrality and \(U_{\rm loc}=U\) by the eleven-site ledger. There are therefore seven labels having any nonzero \(h_*\)-read. Each is effective: the original seven nonzero head pools are unchanged by \(h_* C^j\pi w=h C^j w\) for every \(j\), using locality of \(\sigma\). Two nonzero weights at one label are impossible by the usual contrast: \(v=H_2 e_1-H_1 e_2\) on those two sites lies in \(\pi U\), and \(h_*(v^{\odot2})=h_*(v\odot\pi w)=0\), since both products project from \(E_8\). This forces opposite weights and equal reads, precluding a third weight and canceling the head. Thus there are three silent axes spanning \(\pi U\), and seven regular raw representatives at distinct labels with nonzero head read. Gauge \(\pi w\) to vanish at the three silent axes.

Write \(A,C,w,U\) for the comparison quantities below. At every living receiver \(x\) outside the literal origin, the taps on the three core axes vanish by \(AU\subset\pi F_5\); also \(Aw=0\) there and its scalar rule is exact through degree four. At regular rows the core taps and \(Aw\) equal \(w\) times affine functions of the clock. These facts are the hypotheses of the three-row Hermite identity and fourth-regular veto in MISSING-PROPER-CLOCK.md: the regular head reads need only be nonzero, not given by a global polynomial fit, since the at most four values can be interpolated.

## The first receiver

Let \(x\) be the first living receiver after the literal origin. At most three regulars precede it by the fourth-regular veto. If \(x=0\), scalar interpolation on the origin and their labels forces all taps on nonzero labels to vanish. If a zero regular is present, its tap vanishes by \(Aw=0\), and the origin tap then vanishes too. Thus the whole row is zero, impossible by the nonzero sixth read at zero.

For \(x\ne0\), at least two nonzero regular labels are needed by testing \(X\) times the squared hull of at most one such label. Normalize clocks and the stage matrix by \(x\), making the receiver clock one.

* **Two regulars.** The rule on \(0,a,b\) is the left Radau rule, \(a+b=6/5,\ ab=3/10\). The next noncore row exists. If regular, the two-primitive Radau veto from the row-seven receiver argument applies, since the only other donor outside the origin and core is the head-zero row at one. Its proof needs no placement of the three silent axes: they are absorbed into the affine terms. If living at \(y\ne0\), test \(Q=X(X-1)(X-\tfrac12)\). Its reads at \(a,b\) are proportional to those of \(w\) by the Radau rule and \(Aw=0\) at one, since \(J_Q(1)=0\). Its reads at zero and one vanish. Thus its advance at \(y\) is zero, impossible since \(J_Q(y)=y^2(y-1)^2/4\) and \(y\ne1\). At a living \(y=0\), interpolation on the four distinct labels \(0,a,b,1\) makes the row zero, again impossible.

* **Three regulars.** Use the normalization of equations (A)–(D) in the fourth-regular proof, making the first regular clock one just for those equations. The three-row identity ensures the regular labels are nonzero. Both \(J_{Q_0},J_{Q_b}\) vanish at the receiver: the first input vanishes on the three regulars and the second agrees with their scaled head reads, killed by \(Aw=0\). Factor (D) therefore forces the receiver to repeat one of the three labels. Its regular occurrence has nonzero head, so the two affine fits \(L_0,L_b\) have a common root. Their coefficient determinant, as in LOCAL-SPILL-TWO-ACTIVE.md, is
\[
             -\frac{r(r+1)(r^2-3r+1)}{20(r-2)(r^2-4r+1)} .
\]
The nonzero guards in (A) give \(r^2-3r+1=0\), with common root at the third regular \(1+r\). Returning to the receiver normalization, the regular clocks are \(a,b,1\) with \(a+b=1,\ ab=1/5,\ w_b/w_a=-b/a\).

The receiver's scalar rule on \(0,a,b,1\) is therefore the Lobatto rule \((1,5,5,1)/12\), exact through degree five. Moreover \(A(C-I)w=0\) there since \((a-1)w_a+(b-1)w_b=0\). Together with \(Aw=0\) and \(AU=0\) at the receiver this kills the whole projected \(F_5\) under advance. Thus every grade-six profile is exact there: an advance of a grade-five profile integrates its scalar model exactly and kills the pure part, and products of lower grades are already exact. This contradicts the nonzero projected \(G\)-read.

Only profile transport and the recorded prefix identities are used. This written result does not cover other rank charts or change the unrestricted stage interval.
