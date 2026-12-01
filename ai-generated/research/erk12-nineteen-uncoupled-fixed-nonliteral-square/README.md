# Fixed nonliteral adjoint support forces an exact quartic and a strict tail

**Result.** In the real protected aligned full-spread
\((f_5,f_6;r,q)=(5,7;5,4)\) chart with \(d\in U,\ Bw\in K,\ h\in K\),
\(\dim E_8=17\), fixed \(\kappa=c_{18}\in Z(F)\), and nonliteral
\(h\) (not a row multiple of a two-coordinate contrast), a genuine
strict rooted normalization gives seven actual positive honest scores,
twelve raw rows, exactly nine nonzero head pools, and
\[
                           FR^2=QS .
\]
Only a fixed quartic without the origin survives. If \(\kappa\ne p\),
it is the affine missed-root case with the actual missed root \(\kappa\).
If \(\kappa=p\), it is the regular affine degree-four case with the
same fixed first-four root formula as in the coupled chart, but no
ordinary coupling is assumed. Compensated old positions 16 and 17 are
the last two nonunit scores at different clocks. This is a necessary
reduction; the remaining quartics, fixed literal \(h\), other width
nineteen charts, and the overall stage bound are not resolved here.

Use grades rooted size minus one, \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), and \(J=\int_0^X\).
Use the original
[solitary first-five inlet](../erk12-nineteen-aligned-five-seven-five-head-solitary-repeat/README.md),
[alias ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md)
and [uncoupled ingress, §1](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-uncoupled-rank-sixteen/README.md#1-original-grades-and-enough-signed-head-labels)
whose §1 does not use eighth rank. Here
\[
 \begin{gathered}
 F=XD,\quad D=132X^5-330X^4+300X^3-120X^2+20X-1,\quad
 \Xi=Z(D),\quad\mathcal N=\{0,1\}\cup\Xi,\\
 U=\mathbb R d+\mathbb R u,\quad Cd=\lambda d,\quad Cu=p u,\qquad
 p=c_4=c_5=2t,\ t=c_3\ne0,\ \lambda=c_2\ne0,\\
 F_6=U+wP_4(C),\quad F_7=U+wP_5(C)+\mathbb R(JF)(c),\qquad
 W=K+sP_3(C),\ K=\mathbb Rh,\\
 F(c)=e_{19}+U_0+wQ(c),\quad Q\in P_4,\ U_0\in U,\quad
 v=Ad=a u+wR(c),\quad m=A(Cv)=a' u+wM(c),\\
 v^2=\alpha u+wS(c),\quad R\in P_1\setminus0,\ M\in P_3,\
 \gcd(R,M)=1,\ S\in P_4 .
 \end{gathered}
\]
Here \(P_j\) denotes scalar degree at most \(j\). Honesty means that
all actual \(F_6\) reads vanish. The true \((v,m)\) reads on physical
4 and 5 are independent, \(d_4=d_5=0\), \(v_4=-4v_3\ne0\).
Their local \((u,w)\) feature matrix is also nonsingular.
On original \(d\)-support the amplitude is the constant nonzero
\(d_2\), and \(u,w,v,m\) all vanish. The uncoupled condition gives
\(BF_6\subset K\). The ordinary pools are the positive fixed Lobatto
weights \(\omega\) on \(\mathcal N\). At every fixed clock away from
\(\kappa\) there is exactly one actual honest coordinate, with
weight \(\omega_a\). The unit is physical 19, \(b_{19}=1/42\).
At physical18, \(h_{18}=-b_{18}(1-\kappa)^2\ne0\).

## 1. The three true peers and a rooted normalization

The actual products \(h\odot d,h\odot v\) are one-clock \(W\) rows
by the original costs \(2+2+6\le11,\ 2+3+6=11\), so both lie in \(K\).
Thus \(d,v\) are constant on the actual support \(I\) of \(h\).
If \(BF_6\ne0\), some pure \(B\)-image is a nonzero multiple
of \(h\); then each \(i\in I\) has \(b_i\ne0\), and every \(F_6\)
read there is a scalar multiple of the same actual \(h_i/b_i\).
A nonzero constant \(d\) or \(v\) would make \(h_i/b_i\) constant,
giving identical \(E_6\) reads on all of \(I\). In that case
there can be only two such peers, since their literal localized
contrasts are in the one-dimensional \(K\). If \(BF_6=0\),
physical18 is honest, so both constants are already zero.
Consequently in the nonliteral case \(d=v=0\) throughout \(I\).

At \(\kappa\ne p\) this means \(u=0\) on \(I\), so
\(R(\kappa)=0\) is necessary for any nonhonest peer; otherwise
all peers would be honest and force a literal contrast.
At \(\kappa=p\) the local \((u,w)\) reads lie in
the one-dimensional kernel of \((a,R(p))\), nonzero
as a functional because \(v_4\ne0\).
On either fibre the local \(E_6\) reads on \(I\) are
spanned by \(1,m\): when \(\kappa\ne p\) use \(M(\kappa)\ne0\)
by coprimality, and when \(\kappa=p\) use the actual
nonsingular coefficient matrix with rows \((a,R(p))\),
\((a',M(p))\). Therefore \(I\) consists of exactly three
physical peers, including 18, with distinct \(m\)-amplitudes.
Indeed four peers would have two independent localized
annihilators, and any repeated amplitude would supply a
literal contrast in \(K\).

If \(BF_6\ne0\), all three amplitudes are nonzero and
there is no honest \(\kappa\)-peer: adding one such peer
would keep the rank-two local features and supply a
second annihilator. Hence all the \(\kappa\) ordinary
weight is on \(I\), and the true \(m,m^2\) moments
(grades five and ten) are zero there; other scored
coordinates are honest and contribute zero. With mass
\(\omega_\kappa>0\), the actual \(b\)-row on \(I\)
is precisely \(\omega_\kappa\) times the quadratic
Lagrange weights for evaluating at amplitude zero.

Replace the row 18 of the identity matrix by these
three Lagrange coefficients, without the factor
\(\omega_\kappa\), and call the result \(S_0\).
It is an invertible lower triangular matrix: both earlier
amplitudes are nonzero, so the coefficient of its own
row is nonzero. It commutes with \(C\) and preserves \(1\).
Set \(A'=S_0AS_0^{-1}, b'=bS_0^{-1}\).
This is strict and preserves the clocks.
On \(I\) every original profile through grade four is
constant since \(d=v=0\) there. Every one through grade
nine is affine in the true \(m\)-reads since the actual
\(h\) kills \(E_9\) and \((1,m)\) spans its two-dimensional
kernel on the triple. In a rooted product through grade
eleven, either a factor has grade at most four and is
constant there, or both factors have grades five or six,
so their product is the product of two affine functions.
Quadratic evaluation at zero commutes with both kinds
of product. Unary extension transports by conjugacy.
The resulting induction verifies that *all* rooted
weight vectors through grade eleven transform by \(S_0\).
Thus ordinary order is preserved and true \(E_g,F_g\)
and the exact genuine backward seeds and their right
\(A,Y\) marks transport; the latter use \(S_0 C=CS_0\).
Alignment transports, and protection holds because
\(b'_{18}=\omega_\kappa\ne0\) and \(\kappa\ne1\).
The new pure amplitudes at physical18 are zero, while
the earlier two remain distinct and nonzero.
The new \(h=hS_0^{-1}\) still kills \(1,m\), has
\(h_{18}=-\omega_\kappa(1-\kappa)^2\ne0\), and
is supported on all three distinct amplitudes.
All other literal rows retain the same true profile
reads through grade eleven. No stage has been removed.

If \(BF_6=0\) initially, no change is needed: physical18
is already honest, and a second honest peer at
\(\kappa\) would give a literal contrast, unavailable.
In either case we can use the resulting actual
tableau with \(BF_6=0\) and \(I=\{i,j,18\}\), \(i<j<18\).
There are exactly seven honest rows, with positive
weights \(\omega_a\), and all other weights are zero.
There is no additional honest raw, since any second
honest peer would give a literal contrast at its fixed
clock. In particular \(\kappa\ne0\): origin is genuine
honest physical1, so that would supply a second honest
peer at \(\kappa\). Thus \(\kappa\in\Xi\).
All \(d\)-support also consists only of physical2:
a second \(d\)-peer would give a literal contrast.
In particular \(w_2=s_2=0\), using \(sd=0\).

## 2. Exact head census and exclusion of any square spill

The pooled row \(M_z^{\rm head}=\sum_{c_i=z}s_iw_i\)
has at least nine nonzero labels by the actual
uncoupled ingress (eight Vandermonde moments and the
exact primitive marker).
There are twelve raw coordinates, and all \(w\)-read
contributors are raw. Remove headless physical2.
If \(\kappa\ne p\), the two early \(p\)-raws and the two
nonscored members of \(I\) consume one potential label
each by their repeats, leaving at most nine labels.
If \(\kappa=p\), physical4 has \(v_4\ne0\), so
is separate from the two raw \(I\) members. Those
three rows at one clock already consume two repeated
slots. Physical5 must be a member of \(I\), for
otherwise a fourth candidate at \(p\) would force fewer
than nine labels. Thus \(i=5\), and \(v_5=0\).
In both cases the count is exact. Every other raw
besides physical2 and these specified repeats has its
own distinct head label; in particular it is not
an additional peer of either repeated head label.
This is a capacity count on distinct numerical labels,
not an identification of their physical reads.

Let \(B_9\) be the monic hull of these nine labels and
write \(\mathcal M,\Sigma\) for the pooled Cauchy rows of
\(s\odot w,s\), respectively. The true marker and moments
give
\[
 \mathcal M=\nu/B_9,\quad F\Sigma=Q\mathcal M,\qquad
 FR^2-QS=\delta B_9/(X-p),\qquad \nu\ne0.
\]
Precisely, the first identity uses the eight true
moments; the second follows by matching residues at
every original clock and decay using the true
terminal marker (localized \(U\) and \(e_{19}\)
are killed). The third follows on the eight
head labels off \(p\) from the simultaneous actual
square and marker at a nonzero \(w\)-read, in degree
at most eight. Both \(p,\kappa\) are head labels by
the saturated physical census. At any head label
\(z\in Z(F)\), simple-pole regularity of \(F\Sigma\)
forces \(Q(z)=0\). Thus \(p\in Z(F)\) immediately
forces \(\delta=0\), in particular when \(p=\kappa\).

If \(\kappa\ne p\), the earlier two \(I\)-members
have nonzero \(w\), \(R(\kappa)=0\), and \(u=d=v=0\),
so their actual square forces \(S(\kappa)=0\).
Suppose \(\delta\ne0\), hence \(p\notin Z(F)\).
At every fixed nonunit zero of \(S\), the residue
identity forces a head label, and the actual off-\(p\)
square at that label forces \(R=0\). Thus the
only such zero is \(\kappa\).
Use the genuine grade-five honestly supported input
\[
 V=(C-pI)(S(c)-R(C)v-S(\lambda)d/d_2).
\]
The real off-\(p\) square clears every nonhonest
\(w\)-read; the \(d\)-read and the \(p\)-fibre are
also cleared. Its actual scalar model is
\((X-p)S\). The five true \(s\odot V\) moments use
\(sP_3\) and the additional \(CV\in E_6\).
Unit is silent because \(s_{19}=0\); \(\kappa\) is silent
because \(S(\kappa)=0\). There are only the other
five honest nonunit sites, so each pooled \(sV\) read
is zero. Their models are nonzero, hence each is
an individual quiet honest axis in \(E_6\) because
\(h\) is supported at \(\kappa\).
Choose a quadratic fixed divisor of \(F\) containing
\(\kappa\), and mark the original row
\(bY\) by it. All its remaining scores have
those actual individual \(E_6\) axes. At least
one positive honest interior remains, and the
latest physical one contradicts the
[true reflected \(5+6=11\) fixed gate](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-cubic/README.md#5-exact-scalar-replay-and-scope).
This concludes \(\delta=0\) also off \(p\).

## 3. Exact residual quartics and a literal p-fibre tap

Here are the pointwise cases in the identity \(FR^2=QS\).
When \(\kappa\ne p\), the affine \(R\) has its sole
root at \(\kappa\), and \(F\) is simple there;
\(Q(\kappa)=S(\kappa)=0\).
The multiplicities of \(Q,S\) at this root sum to three.
If the square has multiplicity two, \(H=S/R\in P_3\)
gives the true fit \(v_i=H(c_i)\) on every actual
\(w\)-read off \(p\), even at \(\kappa\) since
both values there are zero. If the square has
multiplicity one, \(H=S/R\) is a fixed cubic divisor
of \(F\) up to scale, and the true raw \(\kappa\)
reads miss its nonzero value. Then \(G=(X-\kappa)H\)
is the fixed quartic.

When \(\kappa=p\) and \(R(p)=0\), the nonzero
\(v\) functional becomes \(v=a u\); on the
two raw \(I\)-peers this forces \(u=0,w\ne0\),
so \(S(p)=0\). Again \(H=S/R\in P_3\) is a
genuine fit on *all* \(w\)-reads off \(p\).
When \(R(p)\ne0\), \(Q(p)=0\) and the common
square identity force \(S(p)\ne0\) since
\(F\) has a simple root at \(p\).
The same scalar alternatives as in the
[nine-site exact square, §3](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-uncoupled-nonfixed-rank-seventeen/README.md#3-exact-square-residue-if-zero-only-a-high-quartic-survives)
apply. A constant \(R\) allows a genuine cubic
fit \(H=S/R\) unless \(S\) has degree four.
An affine \(R\) has \(\deg S=4\); if it divides
\(S\), \(H=S/R\) fits away from its root, and at
its actual off-\(p\) root too when \(H\) vanishes
there. The only miss is an actual off-\(p\) active
\(R\)-root \(\theta\) with \(H(\theta)\ne0\).
The true marker then gives \(F(\theta)=0\), and
\(G=(X-\theta)H\) is a fixed quartic.
If \(R,S\) are coprime, \(G=S\) is fixed quartic.
For constant \(R\) in degree four take
\(G=S/R^2\). In all these higher forms \(p\)
is not a root of \(G\).

For every lower fit just listed the true grade-four
input \((C-pI)(H(c)-v)-\tau_0d\), with \(\tau_0\)
chosen from the actual \(d_2\), is honestly supported
and has model \(G_4=(X-p)H\) vanishing at \(\kappa\).
Its six paid \(s\odot V\) moments (four \(s\)-marks
and two genuine clock marks of \(V\)) separate the
six nonunit honest axes. If \(G_4\) has at most
three fixed nonunit zeros, mask all of them,
including \(\kappa\), by a quadratic or cubic fixed
divisor and apply the same latest actual reflected
test as in §2. If there are four fixed zeros,
\(G_4\) is a fixed quartic. At the first real positive
honest nonzero read, use that input if \(G_4(0)=0\),
or its true grade-five \(C\)-mark to kill the
origin otherwise. Earlier actual reads are zero
and the honest primitive is exact at grade at most
six, contradicting the
[fixed divisor primitive gate](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md#2-strict-first-honest-primitives-and-the-exhausted-degrees).

For the remaining quartics use the actual grade-four
lift \(V_0=G(c)-L_V(C)v-\tau d\) from the
[rank-free quartic packet, §§2–3](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-quartic-reduction/README.md#2-the-remaining-fixed-quartic-and-a-grade-four-lifted-input).
Its off-\(p\) equalities and its \(p\)-fibre
dichotomy use only the true square and marker:
either \(p\) is a complementary fixed root or
the nonhonest discrepancy is a multiple of \(u\).
The \(G(0)=0\) exits there use an actual
\((C-pI)V_0\) first honest primitive in the
complementary case, or the true \(Au\in F_7\)
honest \(JF\)-trace and a two-receiver determinant
otherwise. Both apply: every fixed positive
interior here has its own actual honest row.
Thus \(G(0)\ne0\). If \(\kappa\ne p\) and \(p\)
is not the omitted fixed root \(x\), the same
[nine-site actual contact, §4](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-uncoupled-nonfixed-rank-seventeen/README.md#4-the-high-quartic-has-an-actual-first-honest-contact-regular-p)
forces \(x\) to be first positive honest, with
the four later genuine nonzero taps from it.
It uses only the genuine grade-five \(CV_0\),
the actual \(Au\) trace, and those honest receivers.

Finally suppose \(\kappa=p\). Then \(p\) is the
omitted positive root of \(G\).
At \(p\), on the \(v=0\) nonzero raw \(I\)-reads
the two linear forms for \(v\) and \(v^2\) in
\((u,w)\) have the same kernel. Since \(R(p)\ne0\),
the latter is \(H_p\) times the former with
\(H_p=S(p)/R(p)\ne0\). Thus \(v_4=H_p\).
At original \(t=p/2\) the \(u,d\) reads are zero
and \(v_3\ne0\); hence \(G(t)=L_V(t)v_3\).
As \(G(p)=L_V(p)v_4\) and \(v_4=-4v_3\), the
[fixed first-four gate, §3](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-fixed-core-triple/README.md#3-the-exact-fixed-first-four-gate)
applies without any \(Bv\) identity. It excludes
constant \(L_V\) and the affine missed-root form,
whose root would be fixed. Only the affine regular
degree-four form remains, with
\[
 \operatorname{root}(R)=
 \frac{(p/2)G(p)+4pG(p/2)}{G(p)+4G(p/2)}
\]
at none of the seven fixed sites or \(p/2\), as in
the previously checked split-prime receipt.

The actual phased census gives \(I=\{5,j,18\}\).
The lift \(V_0\) vanishes at physical4 (its \(v=H_p\)),
at actual \(d\)-support, and on all remaining nonhonest
off-\(p\) stages. Thus with \(T=e_5+e_j+e_{18}\),
\[
              CV_0=pG(p)T+G(1)e_{19}.
\]
In particular \(T\in E_6\), without declaring it a
grade-five input. Its actual honest physical18 primitive
satisfies
\[
 A_{18,5}+A_{18,j}=\frac{J[XG](p)}{pG(p)}\ne0
\]
by the fixed primitive gate and \(Ae_{19}=0\).
Since \(hAT=0\) on the genuine \(E_6\),
\(h_j A_{j5}=-h_{18}(A_{18,5}+A_{18,j})\ne0\).
This does not assert either separate physical18 tap
is zero.

## 4. Original corrected late band

Write \(\eta=1-\kappa\), \(g=hA\),
\(\widehat b=b+h/\eta^2\).
The [original rank-three calculation, (1)–(2)](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-rank-seventeen-tail/README.md#1-exact-original-rank-three-backward-equations)
uses \(E_8\) rank seventeen and actual \(h\in K\)
but not the subsequent coupling identity. It gives
\[
 (\widehat bY)A=\widehat bY^2/2+g/\eta,\qquad
 q_*A=\widehat b(Y^3/3-\gamma Y^2/2),\quad
 q_*=\widehat bY(Y-\gamma I).
\]
The corrected scores are the six unchanged honest
fixed sites off \(\kappa\), and the two raw \(I\)
peers with nonzero weights \(h_i/\eta^2,h_j/\eta^2\)
summing to \(\omega_\kappa\). Physical18 is cleared.
The last nonunit corrected index \(k_1\) fixes
\(\gamma=2(1-c_{k_1})/3\) by strictness, so
\((q_*)_{k_1}\ne0\).
If an actual raw outside \(I\) is after the penultimate
nonunit corrected index \(k_2\), take the latest such
raw \(l\). The \(q_*\) and first displayed identities
give \(A_{k_1l}=0\) and \(g_l=0\).
In \(g_l=(hA)_l\) any earlier \(I\)-peer is strictly
before \(l\), unless it is \(k_1\), whose tap just
vanished. Hence \(A_{18,l}=0\).
Every possible original scored successor other than
terminal is now killed, and \(bA=bY\) gives \(A_{19,l}=0\).
All remaining successors would be raw outside \(I\),
none possible by selection, or an \(I\)-raw with
zero tap as above. Thus the entire raw column
is inert, and its literal deletion would preserve the
original order, contradicting the real width-eighteen
floor. Consequently \(k_2=16,k_1=17\).

In the off-\(p\) affine missed case the exact Cauchy
identity is \(\Sigma=\nu R/(H B_9)\), with \(H(\kappa)\ne0\).
It has no pole at \(\kappa\); all \(\kappa\) entries
are the three peers except possibly headless physical2
with \(s_2=0\), by the actual census.
Thus \(T=\sum_{i\in I}e_i\) is in \(E_6\): the \(s\)-pool
is zero on this single clock, and \(hT=0\).
In the \(p=\kappa\) case the same true \(T\in E_6\)
was just shown. If both 16 and 17 were the corrected
\(\kappa\) raws, \(q_*\) at column 16 would force
\(A_{17,16}=0\), since their clocks agree.
The first reverse identity would then give
\(g_{16}+g_{17}=-\eta^3\omega_\kappa/2\ne0\), whereas
\(gT=0\) and \(g_{18}=0\). So their clocks differ,
and at least one is a true honest interior off \(\kappa\).

All finite arithmetic used here is already in the
cited exact replays and portable modules. This packet
adds only original-tableau written reductions; no
new scalar or native lower-bound claim is made.
