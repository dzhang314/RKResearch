# The aligned ERK12 invariant-third (5,7) chart is impossible

**Result.** No real strictly explicit nineteen-stage tableau of ordinary
order twelve has the genuine flags
\[
 bA=b(I-C),\qquad (f_5,f_6)=(5,7),\qquad
 K=L_3\text{ clock-invariant of rank two}.
\]
The [forward dispatcher](#exhausting-the-forward-heads) uses the affine
and [quadratic](ERK12-QUADRATIC-HEAD-PIVOTS.md) proofs at \(f_4=4\), and the
[one- and four-dirty proof](ERK12-FOUR-DIRTY-TERMINAL.md) at \(f_4=3\).
The actual donor and shifted reads are consequences, not additional
hypotheses. No reflected debut, clock-alias, or ordinary-pool guard is
imposed. The [joint corollary](#the-aligned-third-adjoint-is-noninvariant)
removes the forward-rank restriction for aligned invariant \(L_3\).
The unrestricted real interval remains **19–20**.

Use genuine rooted grade (tree size minus one), numerical \(E_j\),
pure \(F_j\) (rank \(f_j\)), backward \(L_j\), \(Y=I-C\),
polynomials \(P_j\) of degree at most \(j\), and primitive \(J\)
from zero. The proof first obtains the two-clock terminal lift and
then derives the hypotheses of the same scalar/head/passive prefix
veto used at zero debut.

## The actual reverse inlet

The reverse inlet, terminal lift, shifted payments, weighted cubic
silence and prefix ranks do not use the affine head assumption.

The [outgoing gain from invariant adjoints](erk12-nineteen-aligned-minimum-small-labels/README.md#1-two-labels-three-labels-and-the-intervening-invariance-obstructions)
gives \(\dim L_4=4\) by strict growth and the cap
\(\dim\operatorname{Ann}(E_6)=5\); it also makes \(L_4\) noninvariant.
Thus \(W=L_5=\operatorname{Ann}(E_6)\).
The [invariant-intermediate debit](erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
at \(n=6\) and the [rank-four full-spread veto](erk12-nineteen-aligned-five-seven-full-spread-fourth-rank/README.md)
give \(\dim V=6\) for \(V=F_5+CF_5\).
The [genuine-spill suffix theorem](erk12-nineteen-five-pure-localized-spill/README.md#5-a-physical-prefix-sees-every-pure-in-the-aligned-genuine-spill-case)
gives the living unit \(T=e_{19}\in E_6\) with model of exact
degree six, nonzero \(b_{18}Y_{18}\), and restricted ranks
\(2,3,4\) for \(L_3,L_4,L_5\) on the last three, four, five
physical positions, respectively. Since these rows vanish at 19,
\(K\) has its two pivots at 17,18. The same theorem forbids a
proper suffix kernel of \(L_5\) spanned by \(T\) and one
clock-local ordinary-neutral second vector.

Let \(R=(1,\ldots,16,19)\), let \(\pi\) restrict columns to \(R\),
and let \(S_R\) be its inverse on \(K^\perp\). Clock invariance
gives \(CS_R=S_R C_R\), and \(S_Re_{19,R}=T\).
The only reconstructed entries use earlier retained columns of
the same clock, so \(\pi A S_R\) is strict. For a true row \(r\)
the insertion error \(r(S_R\pi-I)\) lies in \(K\);
after an advance its projection lies in \(KAS_R\).
Set \(V_*=L_4S_R,\ H=L_5S_R\), of dimensions two and three.
Noninvariance of \(L_4\) gives \(H=V_*+C_R V_*\) in transposed
notation. Also \(\dim L_6S_R\le5\): \(L_6\) kills \(E_5\) and has
terminal read zero, whereas \(T\notin E_5\). Hence \(L_6\) is in a
rank-seven subspace of the rank-eight \(\operatorname{Ann}(E_5)\);
and projection
loses exactly the two rows of \(K\). The clock and advance of any
\(L_5S_R\) row belong to \(L_6S_R\) by genuine marking plus the
insertion term \(KAS_R\).

### Reverse score comparison

For the scalar comparison put the projected rows in reversed,
transposed order. Scale the reflected diagonal \(X\) and strict
reversed advance \(N\) by the first nonzero clock of
\(\beta=bYS_R\), so that this score has clock 1. There are at least
six distinct nonzero scored labels: otherwise the ordinary
\(Y\)-weighted squared-hull test has zero read and positive
integral at paid degree at most eleven. The clock-local projection
preserves those pooled reads.

Write \(\ell_j=bY^{j-1}A-bY^j/j\). The residuals
\(z_j=X^j\beta-(j+1)N(X^{j-1}\beta)\) satisfy
\(z_1,z_2,z_3\in V_*,z_4\in H\). In particular \(z_1,z_2\)
lie on the same at-most-one-dimensional insertion line:
\(\ell_2,\ell_3\in K\) and the nonzero \(\ell_2\) has
\(\ell_2A\in K\). Their first score reads agree, so \(z_1=z_2\).
Let \(u\) be the second distinct nonzero score clock. Through its
first read all earlier scores are at 1. Then \(N\beta=(X^2-X)\beta\)
there, and \(z_1=X(3-2X)\beta,\ z_3=X(X-2)^2\beta\) span
\(V_*\) by the two score reads (the difference at \(u\) has factor
\(u(u-1)^2\)). Take \(e,f\in V_*\) equal there to the separate
\(\beta\)-blocks at 1 and \(u\), and \(g\in H\) spanning the line zero at
these two scores. In particular \(g\) vanishes through both score
positions, since \(H=V_*+XV_*\) on that prefix. The two reads give
\[
 (X-1)e=s g,\quad (X-u)f=t g,\quad
 Ne=u(u-1)f+kg,\quad Nf=lg,\quad (s,t)\ne(0,0).
\]

Put \(D_j=X^j\beta-e-u^j f\), \(0\le j\le4\). Then
\[
 D_{j+1}-X D_j=(s+u^jt)g,\qquad
 D_j=R_jg+(j+1)N D_{j-1}.
 \tag{1}
\]
The ranges are \(0\le j\le3\) and \(1\le j\le4\), respectively.
For \(j=1,2,3\), \(R_j=(j+1)(k+u^{j-1}l)\), by the two
reads of \(z_j\) and their membership in \(V_*\). Define
\[
 {\cal C}(A)=A_3/4-(1+u)A_2/3+u A_1/2,\quad
 M_j(A)=A_{j+2}-(1+u)A_{j+1}+uA_j,\quad
 L_j(A,x)=(j+2)A_j-(j+1)x A_{j-1}.
\]
Thus \({\cal C}(R)=0\) and
\({\cal C}(L(A,x))={\cal C}(A)+M_1(A)-xM_0(A)\).

Before the first \(g\), all \(D_j\) vanish by (1): where
\(x\ne0\) use \(D_1=xD_0\), and at zero use the two reads
\(D_1=-e-uf,D_2=-e-u^2f\) since \(\beta=0\).
At the first \(g\), of clock \(v\), write the ratios
\((\beta,e,f)/g=(B,E,F)\). With \(R_0\) so defined,
\(R_j=v^jB-E-u^jF\) through \(j=4\), and
\(M_1(R)=vM_0(R)\).

If on predecessors \(D_j=R_jg+A_jd\), write \(h=Ng\),
\(p=(Nd)_i\), \(x=X_i,\ G=g_i\). At the current row (1) gives,
for \(j=1,2,3\),
\[
 (x-v)R_jG=L_j(R,x)h_i+L_j(A,x)p .
 \tag{2}
\]
It also gives \(D_j=R_jG+(j+1)(R_{j-1}h_i+A_{j-1}p)\)
for \(1\le j\le4\). Use (2) with the extra term absent, or
add a second extra term by linearity.

If \(M_0(R)=B(v-1)(v-u)\ne0\), then \(v\ne0\).
Until a new term opens, applying \({\cal C}\) to (2)
forces \(h_i=G=0\) off \(v\). At \(v\) a nonzero \(h_i\)
requires \(R_j=2R_0v^j/(j+2)\) through \(j=3\), \(R_0\ne0\).
Thereafter keep \(D_j=R_jg+v^j d\) with \(d\) supported at
\(v\); (1) gives the form automatically on that clock.
Off \(v\), (2) divided by \(v^{j-1}\) reads
\[
 2 R_0 v(x-v)G/(j+2)
     =2R_0(v-x)h_i+\big((j+2)v-(j+1)x\big)p .
\]
Independence of \(1/(j+2),1,j\) for \(j=1,2,3\) gives
\(G=h_i=p=0\). Hence all scores stay at \(1,u,v\),
a contradiction. The same contradiction holds if the new
term never opens.

Thus \(M_0(R)=0\), so \(R_j=A+u^jB_*\) through \(4\)
(the score at the debut is zero, or its label is 1 or \(u\)).
The pair is nonzero and \({\cal C}(R)=0\) calibrates it.
Rescale \(g\), giving
\[
 (R_0,\ldots,R_4)=
 (u^2-u+1,\ u(u+1),\ 3u^2,\ 2u^2(u+1),\ u^2(2u^2+u+2)).
\]
The two coefficients are \(A=u^2(u-2)/(u-1)\),
\(B_*=(2u-1)/(u-1)\), with no division by their numerators.

### The first repeated score and its independent advance

Until the first nonzero \(h\), (2) gives \(g\) supported at \(v\)
and \(D_j=R_jg\). Such an \(h\) must occur, since
\(M_1(D)=X(X-1)(X-u)\beta\).
The first two components of (2) at the first nonzero \(h\)
give
\[
 D_0^*=u^2-4u+1\ne0,\quad
 \xi=-u(u+1)/D_0^*,\quad
 (\xi-v)G=\lambda_*h_i,\quad
 \lambda_*=(5u^2-14u+5)/D_0^* .
\]
Indeed the proportionality minor is
\(3u^2(D_0^*x+u(u+1))\). Here \(\xi\) is scored and is
outside \(0,1,u\), since \(M_1(D)_i=-uD_0^* h_i\ne0\).
Put
\[
 H_0=(2-\lambda_*)R_0/\xi,\qquad H_j=(j+1)R_{j-1}\ (1\le j\le4).
\]
Until the first nonzero \(k'=Nh\), (2) propagates
\(D_j=R_jg+H_jh\); at each new nonzero \(h\) the same minor
forces its clock \(\xi\) and the same ratio. Here
\({\cal C}(H)=0\) and \(M_1(H)=\xi M_0(H)=-uD_0^*\).
A first \(k'\) is necessary or no fourth score occurs.
Applying \({\cal C}\) to (2) with this extra term forces
its clock also to be \(\xi\). Since \(L_j(R,\xi)=\lambda_*R_j\),
\(L(H,\xi)\) must be proportional to \(R\). Its first minor is
\[
 R_1L_2(H,\xi)-R_2L_1(H,\xi)=-18u^2(u^2-3u+1).
\]
Thus \(u^2-3u+1=0,\ \xi=u+1,\ \lambda_*=-1\), and
\(L(H,\xi)=0\). The corresponding \(g\)-read at the first
nonzero \(h\) is nonzero and \(v\ne\xi\).
At these two retained \(\xi\) reads, \(e,f,h\) are proportional
to \(g\), but \(\beta\) is not: the \(D_1\) equation has the
additional \(2H_0k'\) at the second, and \(H_0\ne0\).

Finally \(Xg\) is independent of \(H\) by the first two score
reads and the distinct \(g\)-clocks \(v,\xi\). If \(h\) were
dependent modulo \(H+ kXg\), the first two scores, first \(g\)
and first \(h\) would give \(h=-(X-v)g\) globally.
Propagate \(D_j=R_jg+H_jh+\xi^j d\), \(d\) on \(\xi\).
At \(\xi\) this follows from (1) using
\(H_{j+1}-\xi H_j=-R_j\). Off \(\xi\), use (2) with
\((x-v)G=-h_i\), and
\((j+1)(j+2)R_{j-1}=6R_0\xi^{j-1}\),
\((j+1)H_{j-1}=6R_0\xi^{j-2}\). Dividing by \(\xi^{j-1}\)
gives
\[
 0=(\xi-x)\left(6R_0 h_i/(j+2)+6R_0 k'_i/\xi+(j+1)p\right)+\xi p .
\]
The same three independent functions force \(h_i,k'_i,p=0\),
giving only scores \(1,u,\xi\) again. Thus \(Xg,h\) are
independent modulo \(H\), and the genuine \(L_6S\) is exactly
\(\langle e,f,g,Xg,h\rangle\) by its dimension cap five.

### The next actual forward ranks

The comparison already yields \(Xg\notin H\): at the first nonzero
\(h\) read, \(g\ne0\) and \(\xi\ne v\), and the two independent
score reads force any representation of \(Xg\) in \(H\) to be
proportional to \(g\). Thus \(r\in W,\ rC\in W\) is equivalent
to \(r\in L_4\), by the two clock relations for \(e,f\).
Since \(E_7\) contains \(E_6+CE_6\) and is killed by \(L_4\),
\[
                     E_7=E_6+CE_6=\operatorname{Ann}(L_4).
\]

If \(r\) kills \(E_8\), it is in \(L_4\) and both \(rC,rA\)
are in \(L_4\), by the two genuine \(E_7\)-marks. Write its
projection as \(\alpha e+\beta f\). The clock test gives
\(\alpha s+\beta t=0\); the advance test gives
\(\alpha k+\beta l=0\), since the insertion term \(KAS_R\)
lies in \(V_*\) and cannot affect the \(g\)-coefficient.
These tests are independent: \(R_1,R_2\) above give
\(k=u^2/2,\ l=u/2\). In a fresh debut the score vanishes
at the first \(g\), and the two coefficients \(A,B_*\) of \(R_j\)
are equal and nonzero at \(u^2-3u+1=0\). Thus
\(s=-A(v-1),\,t=-A(v-u)\), and
\(sl-tk=Au(u-1)(v-u-1)/2\ne0\) by the first-\(h\) read.
At a scored repeat exactly one of \(s,t\) is zero, while
both \(k,l\) are nonzero. Hence \(r\in K\); \(K\) already kills
\(E_8\) by its true grade. This proves \(E_8=K^\perp\).

Finally the nonzero \(z_1=z_2\) belongs to \(KAS_R\), and
\(0\ne\ell_2\in K\) has \(\ell_2A\in K\). Thus
\(k\mapsto kAS_R\) on \(K\) has kernel \(L_2=\mathbb R\ell_2\).
It follows that \(E_8+AE_8=\operatorname{Ann}(L_2)\);
the spread lies in \(E_9\), which \(L_2\) kills, so both agree.
The original product tests at grades \(3+8=11\) and \(2+9=11\)
now give \(BF_3\subset K\) and \(Bd\in L_2\), with
\(Bv=(b_i v_i)_i\) and \(d=Ac-c^2/2\). This pays cubic silence
before the donor and shifted words are constructed.

## Actual positions and the terminal lift

The [suffix no-stall argument](erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#no-backward-rank-stall-on-a-physical-suffix-in-the-aligned-rank-five-chart)
also applies from \(L_5\) to \(L_6\) here. Equality of restricted
successive rooms makes the primal suffix kernel invariant under both
\(A,Y\), since restriction commutes with both genuine next marks.
If its dimension is at least two, intersect with the shortest
terminal subsuffix giving dimension two. Strict nilpotence there
gives \(A^2=0\); alignment and the second primitive show
\(bY^2/2=bYA=bA^2=0\). Localization then kills all nonunit \(b\)
reads there, hence all later primitive defects and advances.
This gives the exact forbidden \(L_5\) suffix kernel, by choosing a
one-clock second direction and subtracting a multiple of \(T\) if
it has unit clock. Thus a stall is allowed only at rank one less
than the suffix size.

Through the first score \(V_*\) has its first nonzero read, and
\(H\) has rank one until the second distinct score. The restricted
ranks of \(L_4,L_5\) on 16–19 and 15–19 put the first two scores
at 16,15. If \(g\) were still zero through 14 (in reverse order)
the rank-four physical \(L_4,L_5\) restrictions there would stall.
If \(h=Ng\) were still zero through 13, the five directions of
\(L_6S_R\) would reduce there to \(H\), because \(Xg=vg\) before
\(h\) opens. The rank-five \(L_5,L_6\) restrictions on 13–19
would stall. Thus \(g,h\) first read at 14,13. These physical
rank comparisons use the same two late pivots: on these suffixes
projected reads are original reads changed by combinations of the
two raw read columns already in the suffix.

If \(k'=Nh\) were still zero through 12, the five projected
\(L_6\) directions there would be spanned by four clock-local
pieces: the two score features and the pieces of \(g\) at \(v,\xi\).
This follows from the ratios above, or from \(Xg=vg-h,\ Xh=\xi h\)
on that restriction. The recurrence \(D_0=\beta-e-f=R_0g+H_0h\)
places all localized nonunit ordinary weighted reads in the same
span, by spectral projection and division by the nonzero reflected
clock. A genuine \(E_5\) column supported on 12–19 must therefore
have zero nonunit weighted pools. For its anchored model \(X_0q\)
with \(X_0\) the primal scalar variable, the paid \((1-X_0)q\)
test gives \(\int_0^1 X_0(1-X_0)q^2=0\), so it is pure.
But the original \(L_6\) restriction would have rank at most six
on these eight rows, and \(L_6\) has codimension one in
\(\operatorname{Ann}(E_5)\). The supported \(E_5\) kernel would be
nonzero and entirely pure. The first eleven physical rows would
determine all degree-five models with pure rank at most four,
contrary to the [dense size-six decoder bound](erk-dense-width/README.md).
So \(k'\) first reads at 12.

The retained 12,13 have the same clock \(a_*\ne1\), corresponding
to reflected \(\xi=u+1\). Their two read profiles on \(L_6S_R\)
are proportional, unlike their \(\beta\)-profile, by the comparison
above. Take their vector annihilating the \(g\)-read but not \(\beta\).
Its lift \(P\) through \(S_R\) has literally single-clock support
at \(a_*\), \(bP\ne0,\ P_{12}\ne0\), and annihilates \(L_6\),
the terminal-zero part of \(\operatorname{Ann}(E_5)\).
By [terminal pairing](../PROOF-CORE.md#a-terminal-pairing-fixes-a-two-clock-lobatto-lift),
\[
 Q=P+\lambda T\in E_5,\qquad
 p(X_0)=\delta\lambda\,\frac{F(X_0)}{X_0-a_*},\quad
 F(X_0)=X_0D_5(X_0),\quad \delta=1-a_*,\quad \lambda\ne0,
\]
with \(D_5=132X_0^5-330X_0^4+300X_0^3-120X_0^2+20X_0-1\).
The origin read \(Q_1=0\) excludes \(a_*=0\), so \(a_*\) is a
proper Lobatto root. The marked identity
\((C-a_*I)Q=\delta\lambda T\) gives \(T\)'s model \(F\).
In particular \(b_{19}=\int_0^1 F=1/42\).
The clock-local lift ensures the entrywise identity
\(B(C-a_*I)P=0\) for \(Bv=(b_i v_i)_i\), even at raw aliases.

Renormalize reflected clocks by \(\delta\), so the retained positions
16,15,14,13,12,19 have \(X=a,b_*,v,1,1,0\), respectively, with
\(a+b_*=1,\ ab_*=1/5,\ v\ne1\). The ratios involving \(e,f,g\)
are unchanged up to the rescaling of constants. For later use the
proper global Lobatto roots are in
\((.08,.09),(.26,.27),\{.50\},(.73,.74),(.91,.92)\), from the
centered quartic \(33u^4-30u^2+5\).
The products of the smaller score in \((.27,.28)\) with these
intervals lie below .08 or in \((.09,.26)\). For the larger score
in \((.72,.73)\) they lie below .08 or in the gaps
\((.09,.26),(.27,.50),(.50,.73)\).
Since \(\delta\) is also a proper reflected Lobatto root by symmetry,
the subinterval score clocks \(c_{15},c_{16}\) are not global
Lobatto roots and both \(F,p\) are nonzero there.

## True shifted payment, cubic silence and the prefix ranks

Write \(G=AP/\delta=AQ/\delta\), \(M=(A/\delta)|_{13:19}\),
and \(\zeta=(c-a_*)/\delta\). In particular \(G\) is zero through 12.
A word of length \(j\le5\) in \(M,\zeta\) on \(G\) starts with the
actual advance of \(Q\). In the scalar integral transpose its operators
to the test polynomials using the upper-end primitive as adjoint of
\(J\). The test on \(Q\) has degree at most \(j+1\) and vanishes at
1 by the last upper-end primitive. This pairing on true grade five
is paid (\(5+j+1\le11\)); only the \(bP\) at \(a_*\) contributes.
Changing variables to \([a_*,1]\) gives exactly \(bP\) times the
shifted word on the constant on \([0,1]\), not a shortened tableau order.

Set \(\bar b=bS_R\). Since \(G\in E_6\subset K^\perp\), its
moments are the \(\bar b\)-moments on \(R\). Moments of degree
zero through four identify its retained weighted clock pools:
the four Lobatto masses at \(0,a,b_*,1\), with a zero mass at any
fresh fifth clock, solve that Vandermonde system. Thus \(G_{13}\ne0\) from the singleton shifted zero on
its support. The reverse scores give \(\bar b_{15},\bar b_{16}\ne0\)
regardless of whether one shares its clock with 14.

The genuine \(D_1=MG-\zeta G\in E_7\) is zero through 13 and
copied by \(S_R\). Its five paid tests \(b\zeta^jD_1=0\) for
\(0\le j\le4\) cost at most \(7+4=11\), and kill every retained
weighted clock pool. Thus \(bY^5D_1=0\), without a pointwise
first-defect assumption.

Any invariant subspace of \(H\) lies in \(\langle e,f\rangle\):
\(Xg\notin H\) by the independent two score reads and the unequal
\(g\)-clocks \(v,1\). The two score relations show that an invariant
line in this span is only the matched one at \(v=a\) or \(v=b_*\).
For a fresh \(v\) both spill constants are nonzero: \(\beta\)
vanishes at that first \(g\)-read and the two displayed coefficients
of \(R_j\) are nonzero at \(u^2-3u+1=0\).
Thus the maximal invariant \(K_{\max}\) of \(W\) is \(K\)
at fresh \(v\) (including zero), and has one extra projected
line at a scored repeat.

The restriction rank of \(W\) on 12–19 is five by the three retained
reads and the two raw pivots. Thus the prefix 1–11 has \(E_6\)
rank eleven and suffix-supported kernel \(\langle P,T,G\rangle\).
The first reads of these three columns (and \(G\) at 13) are
independent. The genuine \(\ell_6=bY^5A-bY^6/6\) annihilates \(E_5\).
Using \(AG=(C-a_*I)G+\delta D_1\), \(bY^5D_1=0\) and the
sixth normalized reflected Lobatto moment \(43/300\) gives
\(\ell_6G=-bP\,\delta^6/1800\ne0\).
It kills \(P,T\), and \(T\)'s model has exact degree six, so the
\(E_5\) prefix kernel is exactly \(\mathbb R Q\); its rank is ten.

## The paid cyclic head and marker

For a genuine one-escape decomposition \(F_5=U+wP_{r-1}(C)\),
\(V=U+wP_r(C)\), write \(Q-p(c)=u_0+L(C)w\) in \(F_5\),
with \(u_0\in U,\ L\in P_{r-1}\).
We have \(BU\subset K_{\max}\), since \(B\) intertwines the clocks and
\(BF_5\subset W\) by paid products. In fact \(Bw\notin K_{\max}\):
otherwise \(BV\subset K_{\max}\) and so is \(B(T-F(c))\), from
\((C-a_*I)(Q-p(c))=\delta\lambda(T-F(c))\).
But at a retained score not supporting the possible extra invariant
line, its projection reads \(-F(c_i)\bar b_i\ne0\).
At the same score \(B(Q-p(c))S_R\) reads \(-p(c_i)\bar b_i\ne0\)
by the single-clock donor and the literal terminal. Thus \(L\ne0\).

### Exhausting the forward heads

The rank-six spread of \(F_5\) gives the [one-escape filtration](erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank)
used above. The \(r\) paid rows \(BC^j w\), \(0\le j<r\), are
independent modulo \(K_{\max}\). A first dependence, together with
\(Bw\notin K_{\max}\), would give a larger invariant subspace of \(W\).
Since \(BU\subseteq K_{\max}\), \(BF_3\subseteq K_{\max}\) gives
\(F_3\subseteq U\). In fact \(f_3\ge2\): at rows 2 and 3, use \(d,Ad\)
if \(A_{32}\ne0\) and \(d,Cd\) otherwise. Here \(c_2\ne0\), and in
the latter case \(c_3\notin\{0,c_2\}\), since equal padded rows
would merge to width eighteen. If \(F_3=F_4\) then it is clock-invariant by
\(CF_3\subseteq F_4\), violating the [invariant-intermediate debit](../PROOF-CORE.md#rank-gain-across-an-invariant-intermediate)
at \(n=4\). Equality \(F_4=F_5\) would likewise make \(F_5\) invariant,
contrary to the rank-six spread. Thus \(f_4=3\) or \(4\).

* If \(f_4=4\), the \(n=5\) debit forbids invariant \(F_4\) because
  \(f_5-f_4=1\). If \(U\not\subseteq F_4\), then \(F_4+U=F_5\) is
  invariant since \(CF_4\subset F_5\), a contradiction. Hence
  \(U\subsetneq F_4\), so \(\dim U=2\) or \(3\). The quadratic and
  affine proofs cover these cases on the same actual normalization,
  including fresh, zero and scored-repeat debuts.
* If \(f_4=3\), then \(f_3=2\). If \(F_4\not\subseteq U\), then
  \(F_4\cap U=F_3\) and \(CF_3\subseteq F_4\cap U=F_3\), prohibited
  by the \(n=4\) debit. Thus \(F_4\subseteq U\); equality would make
  \(F_4\) invariant and violate the same debit. Consequently \(\dim U=4\).
  The localizations of nonzero \(d\) in invariant \(U\) give one to
  four dirty clocks. Exactly two would make \(F_3=dP_1(C)\) invariant;
  exactly three would make \(F_4=dP_2(C)\) invariant (the displayed
  marks are independent by Vandermonde and exhaust the rank). Both
  violate the \(n=4\) debit. The one- and four-dirty cases are precisely
  those closed by the [shared detector and suffix proof](ERK12-FOUR-DIRTY-TERMINAL.md).


## The affine head

The \(n=5\) [invariant-intermediate debit](erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
forbids invariant \(F_4\), hence \(F_5=F_4+CF_4\) and \(U\subset F_4\)
(otherwise \(F_4+U=F_5\) is invariant). For genuine \(w\in F_4\),
\[
 F_4=U+\mathbb Rw,\qquad F_5=U+wP_1(C),\qquad V=U+wP_2(C),
 \qquad Q-p(c)=u_0+L(C)w,\quad L\in P_1.
\]
Since \(F_3\subset F_4\), \(BF_3\subset K_{\max}\) and
\(Bw\notin K_{\max}\), we have \(F_3\subset U\).
With \(Q=0\) on this prefix, \(Q-p(c)=u_0+L(C)w\) eliminates
the highest \(w\)-mark when \(L\) is nonconstant, leaving six
scalar marks and \(w\) besides \(U\); if \(L\) is constant nonzero
all noncore reads reduce to polynomials through degree six.
In either case the other generators number at most seven, so
\(U\) has prefix rank three.

## Three possible detector types and their order

Put \(S=P_6(c)+V\), where \(V=U+wP_2(c)\). Its codimension in
\(E_6\) is at most one, hence its prefix restriction has rank
at least ten, independently of the choice of sixth spill.
For a prefix fibre of clock \(s\), use the flag of local spaces
\[
 U_s\ \subseteq\ U_s+k\mathbf1_s\
       \subseteq\ U_s+k\mathbf1_s+kw_s=S|_s\
       \subseteq\ k^{n_s}.
\]
There is at most one extra direction in the second step at each
clock. There is at most one extra direction in the third step
**over all clocks**: on the prefix \(Q=0\), so \(L(s)w_s\)
lies in \(U_s+k\mathbf1_s\), and only the possible root \(\gamma\)
of \(L\) can contribute. There is at most one extra direction in
the last step over all clocks, because
\(\sum_s\dim(S|_s)\ge \operatorname{rank}(S|_{1:11})\ge10\).

Dualize the flag. A passive row kills \(S|_s\) and hence the true
\(E_5\) on its support. A head row kills \(U_s,\mathbf1_s\) and
reads \(w_s\) nonzero. A scalar row kills \(U_s\) and reads
\(\mathbf1_s\) as one. On each fibre choose these annihilator
rows starting with the passive, then the head, then the scalar,
omitting missing types. Subtract already chosen rows to give
distinct last nonzero physical indices: clear the earlier chosen
pivots in decreasing index order, preserving the row type by
the dual flag. This gives a basis of the annihilator of \(U_s\).
Deleting the pivots leaves independent free \(U\)-coordinates,
by triangular solution of these row equations.

There are eight pivots in all, because \(U\) has prefix rank
three and is invariant. At most one is passive and at most one
head; at least six are scalar, including the literal origin.
The remaining three physical indices \(I\) are onto under \(U\).
Rows 2,3 lie in \(I\). Their \(F_3\) reads are independent:
use \(d,Ad\) if \(A_{32}\ne0\), or \(d,Cd\) otherwise (duplicate
rows would violate full prefix rank). Since \(F_3\subset U\), the
\(n=4\) debit forbids \(f_3=3\), so \(f_3=2\). The only detector
through those two rows is the earlier origin. For corrected scalar inputs,
passive and head detectors read zero automatically; scalar
detectors evaluate the polynomial. The same two \(E_3\) inputs
\(X(X-x),X^2(X-x)\) at the first two nonzero scalar reads \(x,y\)
force the third index of \(I\) before \(y\): otherwise correction
by \(F_3\) at 2,3 clears both strict prefixes and the two primitives
on \(x,y\) would be in the single line \(w\), contrary to their
minor \(-x^3 y^2(x-y)^2/24\ne0\).
Thus there are no further \(I\)-indices after \(y\).

A head detector cannot occur before the third nonzero scalar
read \(z\). If it did, correct \(H_3=X(X-x)(X-y)\) and \(XH_3\)
by \(U\) to zero before the later of \(y\) and the head pivot.
No preceding scalar labels other than \(0,x,y\) need clearing,
and all nonscalar input reads are zero. Both genuine advances then
read zero at \(x,y\) and the head. At the head their scalar models
read zero, so their affine fifth trace multipliers both vanish at
\(\gamma\), where the head has nonzero \(w\)-read. This forces
their \(x,y\) traces to have rank at most one, contrary to the
primitive minor \(x^3y^3(x-y)^3/120\ne0\).

## The next nonpassive pivot after the third scalar read

Use the [true three-read bridge](RK-FOUR-CLEAN-READS.md#the-three-read-bridge)
on \(x,y,z\). There is no earlier head; all three \(U\)-coordinates
are clearable and a passive detector kills each genuine \(E_4\)
input, giving the actual strict-prefix zeros required there.
The [cubic fitting calculation](RK-FOUR-CLEAN-READS.md#the-fourth-read)
uses only the three-read strict-prefix guards and codimension one at
this point, before a fourth scalar read is known. On the same \(I\) gives corrected
\(Z_3\in E_3\) of model \(H_3\), and the bridge gives corrected
\(Z_4\in E_4\) of model \(f\) with
\[
  Jf=X^2(X-x)(X-y)(X-z),\qquad
  x^2 w_y(x-z)+y^2 w_x(y-z)=0,\qquad
  z=-xy(x+y)/(x^2-4xy+y^2).
\]
Both inputs are physically zero before \(j_z\); the affine fifth
trace of the defect of \(Z_4\) is zero (it vanishes at \(x,y\)).
The fourth trace of \(AZ_3-JH_3(c)\) is \(-\kappa w\), with
\(JH_3(s)=\kappa w_s\) at \(x,y,z\) and \(\kappa\ne0\) by the
same primitive minor. In particular \((Z_3)_{j_z}\ne0\).

Let \(r\) be the next nonpassive pivot after \(j_z\); it exists since
there are at least six distinct scalar clocks including zero.
There can be only one intervening physical row, the passive
pivot. By the [passive-pivot calculation](RK-FOUR-CLEAN-READS.md#a-single-passive-intervening-pivot),
in either case the two reads \(\ell_r(AZ_i)\) share the same
source factor multiplying \((Z_i)_{j_z}\), and \(A^2Z_3\)
vanishes through \(j_r\). The \(U\)-corrected scalar input
\(H_3(X-z)\) is zero before \(j_r\), since all preceding scalar
pivots are at \(0,x,y,z\), and any passive input read is zero.
Adding the two true fifth-defect traces shows that
\((X-z)JH_3\) has multiplier \(\kappa(X-z)\) through \(r\),
determined at \(x,y\).

If \(r\) is scalar, it is the fourth distinct nonzero scalar
clock \(q\): \(\ell_q(AZ_3)=0\) and
\(\ell_q(AZ_4)=Jf(q)\ne0\), contradicting their common source.
If \(r\) is head at \(\gamma\ne z\), the scalar read of
\((X-z)JH_3\) there is zero, while its trace multiplier gives
\(\kappa(\gamma-z)\ell_r w\ne0\), also impossible.
Thus only a head at \(\gamma=z\) could remain.

## The coincident scalar and head clocks

In this last case \(\ell_r(AZ_3)=-\kappa\ell_r w\ne0\) and
\(\ell_r(AZ_4)=0\). The common nonzero source factor therefore
gives \((Z_4)_{j_z}=0\); its earlier physical entries vanish too,
so its scalar read at \(z\) is zero. Write
\(\Phi=JH_3\). With \(h\) the head coefficient of \(Z_4\), the
two relations \(f(z)+h w_z=0,\ f(x)+h w_x=0\) and
\(\Phi(x)=\kappa w_x,\ \Phi(z)=\kappa w_z\) give
\(\Phi(x)f(z)-f(x)\Phi(z)=0\). Neither \(\Phi(x)\) nor
\(\Phi(y)\) is zero, so \(x-2y\) and \(2x-y\) are nonzero.
Write \(D_0=x^2-4xy+y^2\). Substituting
\(z=-xy(x+y)/D_0\) in the last equality factors its left hand side as
\[
 \frac{x^2z^2(z-x)}{12}\,
 \frac{6xy(x-2y)(x-y)(2x-y)(x^2-3xy+y^2)}{D_0^2}.
\]
All but the last factor are nonzero. Hence \(z=x+y\) and
\(xy=z^2/5\). The bridge's first equation now gives
\(xw_y+yw_x=0\).

Here \(L\) is a nonzero multiple of \(X-z\), and \(p(z)=0\)
because the scalar detector at \(z\) reads the actual marker
relation and kills \(U\). The terminal pairing gives
\(p(X)\) proportional to \(X D_5(X)/(X-a_*)\). Both \(a_*,z\)
are distinct proper roots of \(D_5\). Let \(\Pi_3\) be the
monic complementary cubic of the other three roots.
Evaluating the marker at \(x,y\ne z\) yields
\(w_s\) proportional to \(s\Pi_3(s)\), with the same nonzero
factor at both. Therefore \(\Pi_3(x)+\Pi_3(y)=0\).

### The shared complementary-cubic gate

For distinct proper roots \(a,z\) of \(D_5\), the relations
\(x+y=z,\ xy=z^2/5,\ \Pi_3(x)+\Pi_3(y)=0\) are incompatible,
where \(\Pi_3\) is the monic cubic of the other three roots.
For the monic \(D_5/132\), its first three
elementary coefficients are \(e_1=5/2,e_2=25/11,e_3=10/11\).
If \(S_i\) are the three for \(\Pi_3\), use
\[
 S_1=e_1-a-z,\quad S_2=e_2-(a+z)S_1-az,\quad
 S_3=e_3-(a+z)S_2-azS_1 .
\]
The impossible gate is
\[
 K(a,z)=(2z^3-3S_1z^2)/5+S_2z-2S_3=0 .
\]
Indeed, for \(P=D_5/132\) the two monic equations
\(P(z)=0,\ (P(a)-P(z))/(a-z)=0\) give a free rank-20 algebra
over \(\mathbb Z_{(43)}\). The second equation uses
polynomial divided difference, not division at a specialized
pair. Modulo 43 the roots of \(P\) are \(2,9,22,35,42\).
On the 20 ordered distinct pairs, \(K\) has the following
residues (rows \(z\) in that order, \(a\) increasing except \(z\)):
\[
\begin{pmatrix}
14&40&42&6\\
23&11&18&4\\
41&20&23&29\\
8&1&19&42\\
39&25&29&20
\end{pmatrix}.
\]
The [shared exact check](erk12-fixed-suffix-clock-pool/quartic_rank_three.py)
gives product 36 modulo 43, so the multiplication determinant
on the monic algebra is nonzero in characteristic zero. Hence
\(K\) cannot vanish on the actual pair. This exhausts all passive,
scalar and head pivot orders for the stated affine invariant-third
chart, at every debut and without an extra omitted-clock guard.
It is a written proof, not a Lean certificate.

## The four-dirty pooled-zero branch

Keep the actual aligned invariant-third inlet above, but take
\(f_4=3,\ \dim U=4\), exactly four physical dirty clocks
(\(d_i\ne0\) on at least one stage of each), and zero clock pools
of \(Bw\) for the genuine marker \(w=Q-p(c)\). This branch is
impossible, including scored-repeat debuts and omitted-clock aliases.
This section does not require a nonzero debut.

### Shared four-dirty forward inlet

The following forward preparation uses no pool assumption.
Strict growth and four dirty clocks give \(F_3=dP_1(C)\) and
\(F_4=dP_2(C)\). Since \(F_5/U\) has rank one and \(F_5+CF_5\)
has rank six, \(CF_4\subset F_5\) forces \(F_4\subset U\).
Consequently \(U=dP_3(C)\). The true square \(d^2\in F_4\)
gives \(d_i=D(c_i)\) on dirty rows for a polynomial \(D\) of
degree at most two. Thus \(U\) is spanned by the four disjoint
literal dirty-part indicators. Also \(BU\subset K\), since
\(Bd\in L_2\subset K\) and \(K\) is invariant.

The [first-seven transfer](erk12-fixed-suffix-clock-pool/README.md#two-small-scalar-eliminations)
through physical row 7 needs only these genuine forward rooms,
four dirty labels and \(D(0)\ne0\), not its fixed suffix.
For the intercept guard, if \(D(0)=0\), the clean-supported
\(D(c)-d\) and its clock mark vanish strictly before the first
nonzero clean clock \(\sigma\). Their primitive discrepancies
are in \(F_3,F_4\), supported on dirt, so
\(JD(\sigma)=J(XD)(\sigma)=0\); for \(D=X(r+sX)\) these two
equations force \(D=0\). The transfer therefore gives distinct
nonzero earlier clean clocks \(x=c_5,y=c_7\) with
\[
 p(x)\ne0,\qquad x^5p(y)-y^3(6y^2-15xy+10x^2)p(x)=0.       \tag{3}
\]

### The zero-pool cutoff

Since \(w=Q-p(c)\), zero \(Bw\)-pools restrict every nonzero
ordinary pool to the seven global Lobatto nodes. Each pool
there is nonzero: the paid test \(X(1-X)\) times the squared
hull of the other four proper nodes isolates any proper node;
\((1-X)D_5^2\) and \(XD_5^2\) isolate the endpoints.
All these integrals are positive.

Let \(\chi=1-\sum_\ell\chi_\ell\) denote the clean indicator,
where \(\chi_\ell\) are the four dirty indicators. Its localizations
are copied by \(S_R\), since they are in \(K^\perp\). The ordinary
pool at a clock is the sum of \(\bar b_i\) over its retained clean
coordinates: the dirty-phase weights project to zero by \(B\chi_\ell
\in K\). A clean omitted row must have a clean retained peer on
the same clock by copying the local \(\chi\). The five global nodes
other than \(a_*,1\) therefore require clean peers through row 11:
12,13 have clock \(a_*\), 19 has clock 1, 15,16 are not global
nodes, and 14 either has zero projected weight at a fresh nonzero
debut, or adds only the unit or one of the two score clocks.

Each score clock also needs an early clean peer, since its ordinary
pool is zero. If it has one late retained coordinate and that
coordinate is clean, its nonzero \(\bar b_i\) forces an earlier
clean peer. If it is dirty, its projected weight can only come
from a clean omitted row, because the dirty weights project to
zero. Copying \(\chi\) then forces the clean retained peer,
necessarily earlier. At a scored repeat, the matched projected
eigenrow \(\rho=e\) or \(f\) is localized there, with
\(\rho_i=\beta_i\) at its first score and
\(\rho_{14}=\beta_{14}-A_0g_{14}\), \(A_0\ne0\), by the
first-\(g\) comparison. It kills \(\chi_R\), being projected from \(W\).
If there is no earlier clean peer and both late positions are
clean, the ordinary pool gives \(\beta_i+\beta_{14}=0\) while
\(\rho_i+\rho_{14}=0\), impossible. If only \(i\) is clean,
its ordinary weight contradicts the zero pool; if only 14 is
clean, \(\beta_{14}=0\) but \(\rho_{14}\ne0\). If neither
is clean there can be no clean omitted peer, and the dirty-phase
projections would make \(\bar b_i=0\).

The prefix rank-ten marker representation forces all four
\(U\)-blocks to be present on 1–11. Thus at most seven clean
positions remain there, all accounted for by the five global and
two score clocks. In (3) neither \(p(x)\) nor \(p(y)\) is zero
(the quadratic factor in \(y/x\) has negative discriminant),
so \(x,y\) must be the two score clocks.

For the final gate put \(a=a_*\) and \(u^2-u+1/5=0\) in this
paragraph, so \(x=a+(1-a)u,\ y=a+(1-a)(1-u)\).
Use \(p/\lambda=(1-a)X[D_5(X)-D_5(a)]/(X-a)\) as a polynomial
divided difference in (3). Its numerator operates on the free
rank-ten algebra over \(\mathbb Z_{(43)}\) with monic equations
\(D_5(a)/132=0,\ u^2-u+1/5=0\). At the same ordered five
\(a\)-roots \(2,9,22,35,42\) as in the shared gate above, the
residues in basis \(1,u\) are
\(33+30u,\ 12u,\ 26+6u,\ 16,\ 42+23u\).
Their products with the \(u\mapsto1-u\) conjugates are
\(23,3,5,41,15\), with product 13 modulo 43. The numerator
is therefore a unit in characteristic zero, excluding both
actual orientations. No extra replay is needed.

The clean-peer argument also works with four literal core
indicators in the single-dirty branch if they and the genuine
early relation (3) are earned there; this section does not
supply those separate steps.

## The aligned third adjoint is noninvariant

In every real strictly explicit width-nineteen tableau of ordinary
order twelve with \(bA=b(I-C)\), the true \(L_3\) is not clock-invariant.

Indeed, alignment gives \(L_1=0\). The [strict growth and degree caps](erk12-nineteen-high-pure-rank/README.md#1-adjoints-and-exact-degree-caps)
give \(\dim L_3\ge2\), and the [outgoing two-detector gain](erk12-nineteen-aligned-minimum-small-labels/README.md#1-two-labels-three-labels-and-the-intervening-invariance-obstructions)
for invariant \(L_3\) would give
\[
       \dim L_5\ge \dim L_4+1\ge \dim L_3+3\ge 5.
\]
The [width-nineteen rank ledger](erk12-nineteen-high-pure-rank/README.md)
leaves \((f_5,f_6)=(5,6),(5,7),(6,7),(5,8)\). The cap
\(\dim L_5\le12-f_6\) excludes \((5,8)\) here, and the
[complete six-quintic-pure join](erk12-nineteen-six-pure-aligned-mixed/README.md)
excludes \((6,7)\).

For \((5,7)\) the same cap gives \(\dim L_5\le5\). For \((5,6)\),
the living terminal is at clock one, and the
[literal unit obstruction](erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#1-broad-ingress-noninvariance-and-the-true-forward-marker)
gives \(e_{19}\notin E_6\); the terminal-zero \(L_5\) lies in a
rank-five hyperplane of the rank-six \(\operatorname{Ann}(E_6)\).
Thus both remaining pairs would have invariant \(L_3\) of rank two,
excluded [above for \((5,7)\)](#exhausting-the-forward-heads) and by the
[separate \((5,6)\) reverse comparison](erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#aligned-invariant-third-adjoint-no-tableau).
No conclusion about nonaligned tableaux or a new stage floor is implied.
