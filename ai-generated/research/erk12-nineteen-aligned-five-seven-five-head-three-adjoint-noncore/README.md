# The noncore quadratic is excluded at five forward and three adjoint head lengths

**Result.** No real strict nineteen-stage ordinary rooted
order-twelve ERK tableau satisfies
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad
 (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\quad
 (\dim L_4,\dim L_5)=(4,5),\quad (r,q)=(5,3),
 \qquad d\notin U .
\]
Here \(c=A\mathbf1,\ C=\operatorname{diag}(c),\ Y=I-C,\
B=\operatorname{diag}(b)\), \(d=Ac-c^2/2\), and the actual
invariant primal and dual cores \(U,K\) in \(F_6,W\) have
codimensions \(r,q\), with \(W=\operatorname{Ann}(E_6)\).
The argument also applies to \(q=2\) whenever there are
at least six distinct dirty labels off the two \(U\)
clocks, as defined below. No restriction on actual \(E_8\)
rank, weight signs, or repeated physical clocks is made.
The solitary quadratic \(d\in U\), other genuine adjoint
ranks, and the remaining width-nineteen cases are separate.

Use rooted grade equal to size minus one, \(P_j=\mathbb R[X]_{\le j}\)
and \(J\) for integration from numerical zero. A row is *dirty*
when \(d_i\ne0\) and *honest* when all true \(F_6\) values
are zero there. These descriptions use neither ordinary
weight signs nor a distinct-clock reindexing.

## 1. Exact low flags and neutral fixed scores

Use the
[actual forward and terminal ranks](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
and
[actual dual clock ledger](../erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank).
Thus \(W=L_5=K+sP_{q-1}(C)\), \(W+WC=K+sP_q(C)\),
and there are at least \(q+2\) effective numerical labels
for \(s\) modulo \(K\). The only part of the
[noncore four-adjoint proof](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-noncore/README.md#1-the-original-boundary-rooms-and-the-noncore-geometry)
used for the forward flags is independent of \(q\):
\(d\notin U\) has constant nonzero head multiplier modulo
\(U\) because its four actual extra clock marks are in \(F_6\).
At least seven effective labels modulo \(U\) rule out the
first degree-five overflow. Use \(d\) itself as head. Then
\[
 \begin{gathered}
 F_6=U+dP_4(C),\qquad
 F_7=U+dP_5(C)+\mathbb R(JF)(c),\\
 F(c)=e_{19}+U_0+dQ(c),\qquad U_0\in U,\quad Q\in P_4,\\
 F=XD,\qquad D=132X^5-330X^4+300X^3-120X^2+20X-1.
 \end{gathered}                                                     \tag{1}
\]
Here \(c_{19}=1,\ b_{19}=JF(1)=1/42,\ e_{19}\in E_6\).
The exact \(F_4=dP_2(C)\) and \(F_3=dP_1(C)\)
follow from the paid marks and the capacities of these low
rooms. In particular
\[
                 d^2=dP(c),\qquad 0\ne P\in P_2 .               \tag{2}
\]
The true \(F_5\subset U+dP_3(C)\) has rank five and
contains \(dP_3(C)\) of rank four. Consequently
\[
 F_5=dP_3(C)+\mathbb R u_*,
 \qquad U=\langle u_*,Cu_*\rangle,\qquad
 u_*=u_\lambda+u_\mu,\quad \lambda\ne\mu .                       \tag{3}
\]
The equality of the invariant room here uses the actual
full spread at grade six. The two nonzero components
\(u_a\) are supported on their respective numerical
clock fibres, not necessarily on individual coordinates.

The actual \(BF_5\subset W\) is paid by grade \(5+6=11\).
Thus \(BF_6\subset W+WC\). Localizing by clock gives
\(BU\subset K\): the invariant part of the latter spread
is \(K\), because a single-clock nonzero head multiplier
there would vanish on at least \(q+1\) other effective
sites in degree at most \(q\). Likewise \(Bd\in K\):
its first three genuine clock marks, as well as itself,
lie in \(W\) by \(dP_3(C)\subset F_5\). A nonzero head
polynomial in \(P_{q-1}\) has an overflow to degree \(q\)
within these three marks when \(q=2,3\), impossible on
its at least \(q+2\) effective labels. It follows that
\[
                             BF_6\subset K .                    \tag{4}
\]
Every localized row of \(K\) kills \(E_6\), in particular
the constant. Applying (4) to the marker in (1) gives the
ordinary pooled relation \(F(a)\sum_{c_i=a}b_i=b_{19}\delta_{a,1}\).
Thus the original ordinary pools are exactly the fixed
positive Lobatto weights \(\omega\) on
\(\mathcal N=\{0,1\}\cup\Xi,\ \Xi=Z(D)\subset(0,1)\),
by the
[fixed cardinal rule](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md#3-original-honest-scalar-axes-and-the-three-linear-residuals).
Every nonterminal honest clock is in \(Z(F)\) by (1).
In particular at any fixed positive interior \(a\notin
\{\lambda,\mu\}\) with \(P(a)\ne0\), there is an actual
scored honest coordinate: dirty rows there have value
\(P(a)\) by (2), their ordinary pool is zero by localized
\(Bd\in K\), and all remaining coordinates are honest
because \(U\) vanishes. There is at least one such
interior, since the two core labels and at most two
roots of \(P\) cannot exhaust the five interior clocks.

## 2. A genuine mixed product recovers the missing core roots

For each actual clock \(a\) set \(M_a=\sum_{c_i=a}s_i d_i\)
and \(S_a=\sum_{c_i=a}s_i\). The equations from \(sP_{q-1}\)
against \(dP_4\) and \(P_6\) give zero moments through
\(q+3\) and \(q+5\), respectively. The row \(M\) is nonzero.
Otherwise the localized marker in (1) gives \(F(a)S_a=0\)
for every \(a\): the \(U_0\) component on its fibre
lies in \(U\subset E_6\), and \(s_{19}=0\).
Vanishing of the scalar moments on the six possible
sites of \(S\) then gives \(S=0\). Each clock restriction
of \(s\) now kills \(1,d,U\) and hence the actual
\(E_6=P_6(c)+F_6\); each must lie in \(K\), contradicting
the choice of \(s\). Thus at least \(q+5\) distinct labels
have \(M_a\ne0\) by Vandermonde. For \(q=3\), after removing
the two \(U\) clocks this leaves six distinct dirty
labels off the core. For \(q=2\), these six are the
extra physical premise of the result.

The true product \(d\odot u_*\in F_7\) has grade at
most \(2+5=7\). It is terminal-zero, so the independent
\(JF\) term in (1) is absent. Its head polynomial in
\(dP_5\) vanishes on the six earned off-core dirty labels:
there \(u_*=0,\ U=0,\ d_i\ne0\) at a dirty peer.
Hence \(d\odot u_*\in U\). Since the two components of (3)
have different clocks, for each \(a=\lambda,\mu\),
\(d\odot u_a\in\mathbb R u_a\). At a given clock
the only possible physical \(d\)-reads are \(0,P(a)\).
In particular if \(u_a\) is nonzero on any dirty peer it
is zero on every clean peer there.

Put \(G=F-PQ\), with degree at most six. At each dirty
label off the core, \(G(a)=0\) from (1)–(2) and the actual
terminal is not dirty. Even at a core clock, if \(G(a)\ne0\)
then (1) makes \(U_0^a\) equal to the same nonzero \(G(a)\)
on **every dirty coordinate** on that fibre. The preceding
product shows that \(u_a\), and therefore \(U_0^a\), is
zero on its clean coordinates. Thus \(d^a=P(a)U_0^a/G(a)\)
is a member of \(U\), so \(M_a=sd^a=0\). This also covers
a core clock of value one, since physical19 is never a
dirty coordinate and \(U\) vanishes there. We have proved
that every nonzero \(M_a\) gives an actual root of \(G\).
There are at least seven such labels. It follows that
\[
                                  F=PQ .                         \tag{5}
\]
In particular \(P,Q\) are the complementary simple fixed
quadratic and quartic up to nonzero scales. This identity
was not inferred from only six scalar values.

## 3. Actual firstness excludes every real two-core arrangement after the fit

The following argument uses (1)–(5), not the eighth rank
or any exact dimension of a localized dual room. Let \(x\)
be the earliest physical positive honest clock with
\(P(x)\ne0\); existence before physical19 was proved in §1.
A bad clock is one with an actual clean but nonhonest
read and \(P(a)\ne0\). It must be a \(U\) clock, by (1).
Before \(x\), the actual input
\(C(P(c)-d)\) can be nonzero only at nonzero bad clocks:
dirty reads fit (2), an earlier honest nonzero read has
\(P=0\), and clock zero is cleared. In particular one can
apply the following primitive tests even if a bad clock
also has actual honest or dirty peers.

If no nonzero bad clock precedes \(x\), the actual
grade-three input \(C(P(c)-d)\) has zero strict advance
there. True grade-four honesty forces \(J[XP](x)=0\).
This is impossible for the fixed quadratic \(P\) at
\(x\in\Xi\) with \(P(x)\ne0\), by
[fixed-factor test 2](../erk12-nineteen-aligned-five-seven-maximal-double-head/README.md#2-the-actual-quadratic-its-square-and-its-missed-raw-clocks).
If only one distinct nonzero bad clock \(a\) precedes
\(x\), the first such physical peer gives \(J[XP](a)=0\)
by the same actual grade-four advance: \(F_4=dP_2(C)\)
is zero at that clean peer. At \(x\) the grade-four and
grade-five inputs \(C^j(C-aI)(P(c)-d)\), \(j=1,2\), clear
its whole predecessor prefix, and give zero genuine
grade-five and grade-six primitive reads. The exact
[positive three-moment determinant](../erk12-nineteen-aligned-five-seven-maximal-primal-bad-clock-timing/README.md#2-exactly-one-bad-nonzero-predecessor-is-impossible-over-the-reals)
applies to these three moments; it requires only \(a/x\ne0\)
and not a sign or ordering of the two numerical values.

Thus the two distinct nonzero \(U\) clocks are both bad
before \(x\). Denote their physical firstness order by
\(z,a\). At the first bad peer \(J[XP](z)=0\), so
\(z\notin Z(F)\cup\{1\}\) by the same fixed-factor test.
If \(a\in Z(F)\), then \(a\in\Xi,\ P(a)\ne0\). The genuine
grade-five input \(C(C-aI)(C-zI)(P(c)-d)\) clears all
strict predecessors of \(x\). The true primitive gives
\(M_1=zM_0\) where \(M_j=J[X^{j+1}(X-a)P](x)\).
Together with \(J[XP](z)=0,\ z\ne0\) this is the
[division-free 480-case scalar gate](../erk12-nineteen-aligned-five-seven-six-head-coupled-quadratic/README.md#4-a-division-free-finite-scalar-contradiction).
Both moments may initially vanish, and \(a=x\) is allowed
by that gate if distinct actual peers occur.

Finally suppose \(a,z\notin Z(F)\), allowing \(a=1\).
On both core fibres \(Q\ne0\) by (5). For each nonterminal
physical coordinate on either fibre the marker reads
\[
                     P(c_i)-d_i=U_{0,i}/Q(c_i).
\]
Write \(U_0^z/Q(z)=\gamma_z u_z\) and
\(U_0^a/Q(a)=\gamma_a u_a\).
For \(f\in XP_2\) satisfying the single homogeneous relation
\(\gamma_z f(z)=\gamma_a f(a)=:\alpha\), use the genuine
grade-five input
\[
                V_f=(P(c)-d) f(c)-\alpha u_* .
\]
It is zero at all actual nonhonest rows: this was just
proved on the core, and off the core every nonhonest
row is dirty, hence already fit. The literal terminal
is honest even if \(a=1\); no correction at it is made.
At honest rows \(V_f\) reads \(P(c)f(c)\), with actual
scalar model \(Pf\). Its origin read is zero. At least
three positive fixed interiors outside \(P\) are honest
at actual scored rows, since neither core clock is an
interior root. Choose the first two distinct such
honest clocks \(x,y\) in physical firstness order, including
any unweighted honest peer in the choice. Strictness
and genuine through-six honesty give, on the allowed
space of \(f\)'s of dimension at least two,
\[
 J[Pf](x)=0,\qquad
 J[Pf](y)=A_{yx}^{\rm pool}P(x)f(x).
\]
The coefficient is the sum of actual taps to the earlier
honest peers at clock \(x\). The two constraints on \(f\)
are independent by the
[120 exact anchored quadratic room tests](../erk12-nineteen-aligned-five-seven-five-head-solitary-paired-raw-close/README.md#5-exact-finite-gate),
which give independence of both primitives and evaluation
at \(x\) on \(XP_2\). This is impossible on a space of
dimension at least two.

The four original arithmetic replays are in the cited
packets. Their scopes now apply with the actual grades
and signed weights above, without constructing a
shorter tableau. No new native theorem or unconditional
stage bound is claimed. The real interval remains **19–21**.
