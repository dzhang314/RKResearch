# The four-length live adjoint closes the uncoupled five-head solitary quadratic

**Result.** In an original strict real nineteen-stage ordinary
rooted order-twelve tableau satisfying
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad
 (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\quad
 (\dim L_4,\dim L_5)=(4,5),\quad (r,q)=(5,4),
\]
the conditions \(d=Ac-c^2/2\in U,\ Bw\in K,\ h\notin K\)
are incompatible. Here \(C=\operatorname{diag}(c)\),
\(Y=I-C,\ B=\operatorname{diag}(b),\ h=2bYA-bY^2\),
and \(U,K\) are the actual maximal clock-invariant
subspaces of \(F_6,W=\operatorname{Ann}(E_6)\).
Together with the separate
[coupled proof](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-cubic/README.md),
this excludes both ordinary-image cases at \(h\notin K\),
with no assumption on the actual \(E_8\) rank.
The genuine \(h\in K\) chart and other ranks remain open.

A grade is rooted size minus one. The proof uses the
original [solitary first-five ingress](../erk12-nineteen-aligned-five-seven-five-head-solitary-repeat/README.md),
[dual clock ledger](../erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank)
and
[terminal marker](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four).
An honest coordinate is zero on all actual \(F_6\);
a raw coordinate has actual \(b_i=0\). No chronology
is changed, and repeated numerical clocks are allowed.

## 1. The exact fit from actual signed pools

Retain all primal objects of the solitary ingress, including
\[
 \begin{gathered}
 U=\mathbb R d+\mathbb R u,\quad Cd=\lambda d,\quad Cu=p u,
 \quad p=c_4=c_5=2c_3\ne0,\quad \lambda=c_2\ne0,\\
 v=Ad=a u+wR(c),\qquad 0\ne R\in P_1,\qquad
 F_6=U+wP_4(C),\\
 F(c)=e_{19}+U_0+wQ(c),\qquad U_0\in U,\quad Q\in P_4,\\
 F=XD,\qquad D=132X^5-330X^4+300X^3-120X^2+20X-1 .
 \end{gathered}
\]
Here \(P_j\) means scalar degree at most \(j\), \(J\) is
primitive from zero, and the genuine \(v^2=\rho u+wS(c)\)
has \(S\in P_4\) by physical row 2, where \(v,u,w\) vanish
and \(d_2\ne0\). All nonzero \(d\)-reads equal \(d_2\),
and are disjoint from both \(u,w\), even if \(\lambda=p\).
Both original endpoints are honest, \(c_{19}=1,\ b_{19}=1/42\),
and the nonterminal honest clocks are in \(Z(F)\).
Write \(\Xi=Z(D)\subset(0,1)\) and
\(\mathcal N=\{0,1\}\cup\Xi\), with exact positive ordinary
Lobatto weights \(\omega\) through degree eleven.

The exact dual flag has \(K\) of rank one at a numerical
clock \(\kappa\), \(W=K+sP_3(C),\ L_4=K+sP_2(C)\), and
\(W+WC=K+sP_4(C)\), with at least six effective \(s\)-labels
modulo \(K\). A localized row in this spread lies in \(K\).
Since \(BF_5\subset W\) by true grades and the sixth spread
is exact, \(BF_6\subset W+WC\), and in particular \(BU\subset K\)
by spectral localization. Our \(Bw\in K\) implies
\(BF_6\subset K\). By the three genuine clock marks of \(h\)
in \(W\) and nonzero class modulo \(K\), take \(s=h\).
The true mixed product \(s\odot v\in W\) is paid by
\(2+3+6=11\); write
\[
                          s\odot v=sH(c)+k,\qquad H\in P_3,\quad k\in K.       \tag{1}
\]
Thus \(v_i=H(c_i)\) wherever \(s_i\ne0\) off \(\kappa\).

At each actual numerical clock \(a_0\) put
\(N_{a_0}=\sum_{c_i=a_0}s_i\) and
\(M_{a_0}=\sum_{c_i=a_0}s_iw_i\).
The former has moments through nine, the latter through
seven. The row \(M\) is nonzero: otherwise pooling the
actual marker gives \(F(a_0)N_{a_0}=0\) because \(s\)
annihilates the localized \(U\) pieces and \(e_{19}\).
The at-most-six remaining \(N\)-sites vanish by the true
moments. Each separate localized piece of \(s\) would
then annihilate \(1,d,u,w\) and hence all of \(E_6\), so
belong to \(K\), contradicting the choice of \(s\).

Pooling the same marker and (1) gives, at **every**
clock including \(\kappa\),
\[
       F(a_0)N_{a_0}=Q(a_0)M_{a_0},\qquad
       H(a_0)N_{a_0}=R(a_0)M_{a_0}.
\]
The latter uses that \(k\) kills the constant and \(s\)
kills the localized \(u\). Multiply (1) by the *same*
actual \(v\) on that fibre and sum. The \(k\)-term is
zero because the localized \(k\) kills \(v\in E_6\);
the square model similarly kills its localized \(u\).
So \(H(a_0)^2N_{a_0}=S(a_0)M_{a_0}\).
At least nine distinct true \(M\)-sites have nonzero
coefficient. Combining the equalities on those sites
gives \(S=RH,\ FR=QH\) identically, of degrees at most
four and seven. This ingress does not require \(Bw\in K\),
any honest-head separation, or a pointwise equation at
\(\kappa\). It uses no division by a weight or a signed pool
until a nonzero \(M_{a_0}\) is specified.

As in the coupled proof, choose a fixed divisor \(Z\)
of \(F\), of degree two or three. If \(R\) is constant
or coprime to \(H\), take \(Z=H\) (up to scale).
Otherwise write \(H=RG,\ F=QG\), with \(G\) quadratic
and \(\theta\) the root of the nonconstant \(R\).
If \(Q(\theta)\ne0\) take \(Z=G\); if \(Q(\theta)=0\)
keep \(Z=H\), now a fixed simple cubic since
\(\theta\) is a complementary fixed root.
The following consequence needs only the scalar identity:
\[
       a_0\in Z(F),\quad Z(a_0)\ne0\quad\Longrightarrow\quad H(a_0)\ne0.    \tag{2}
\]
In the reduced case a fixed root of \(R\) outside \(G\)
would be a root of \(Q\), contrary to that choice.
No claim about \(H(1)\) is needed when \(Z\ne H\).

## 2. Exact ordinary fixed masses and quiet original coordinates

Pool the actual marker on each fibre against \(b\).
The pure terms have zero separate pooled values since
\(BF_6\subset K\) and \(K\) kills the constant. Thus
\(F(a_0)b_{a_0}=b_{19}\delta_{a_0,1}\).
The actual ordinary moments and Vandermonde give
the exact fixed pools \(\omega\) on \(\mathcal N\).
Every scored row off \(\kappa\) is honest since
\(BF_6\subset K\). Hence at every fixed site off
\(\kappa\) there is an actual honest score.
There cannot be a second honest row off \(\kappa\)
at its clock: their actual \(E_6=P_6(c)+F_6\)
contrast would be a localized row in \(K\).
In particular all fixed interiors other than
\(\kappa\) have honest representatives.
At such an honest nonunit fixed site outside \(Z\),
the actual \(s_i=0\) by (1), (2) and \(v_i=0\).
Its individual axis is in \(E_6=W^\perp\).
At least one positive off-\(\kappa\) interior
outside \(Z\) exists.

We use the original reflected test of the
[coupled packet §3](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-cubic/README.md#3-the-original-reflected-test-and-its-localized-chronological-form):
for a fixed divisor \(Z_0\) of degree two or three
and \(l\in L_4\), let \(q_0=bY Z_0(C)-l\).
If its latest physical support is \(i\) and it admits
an actual \(z\in E_6\) supported at indices \(\ge i\)
on a clock \(a_0\in Z(F)\setminus Z(Z_0)\), \(bz\ne0\),
strictness and genuine reflected Fubini give the forbidden
\(J[X Z_0(1-X)](1-a_0)=0\).
The full grade cap is \(6+5=11\).
The reused exact 120 orientation receipt is that
packet's [scalar gate](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-coupled-cubic/README.md#5-exact-scalar-replay-and-scope);
it includes \(a_0=0\).
There is no new scalar computation in this proof.

## 3. All original exceptional fibres

Start with \(bY Z(C)\). Its nonzero off-\(\kappa\)
reads are exactly the quiet eligible scores just earned.
If \(Y_\kappa Z(\kappa)=0\) no exceptional correction
is needed. If \(\kappa\notin\mathcal N\), the localized
ordinary row \(b^\kappa\) already lies in \(K\): its
constant pool is zero, and it kills \(d,u,w\) because
their \(B\)-images lie in \(K\) and \(K\) kills the
constant. That is precisely the local description of
annihilation of \(E_6\). Subtract the entire exceptional
part as \(l\in K\). The reflected test applies in both
situations. For the rest \(\kappa\in Z(F)\), \(Z(\kappa)\ne0\),
so \(H(\kappa)\ne0\) by (2).

**If \(\kappa=p\).** When \(Z\) is quadratic use the
fixed cubic \(Z_0=(X-p)Z\), masking all of \(\kappa\);
a positive quiet off-\(\kappa\) interior survives.
If \(Z=H\) is cubic, use the original grade-four vector
\[
                    V=(C-pI)\bigl(H(c)-v\bigr)-\tau d
\]
of model \(G=(X-p)H\). Off \(p\) any raw \(s\)-active
coordinate fits \(v=H\) by (1); each raw \(s\)-silent
coordinate is an axis of \(E_6\). Such an axis cannot
be the honest origin: its six exact ordinary moments
and terminal-zero model decode its weight as the
positive \(\omega_0\), by fixed scalar Vandermonde.
Any other raw axis in \(E_6\), with true anchored model
\(XP_0\), is pure since its \(P_0\) moment gives
\(\int_0^1 XP_0^2=0\), and hence belongs to \(U\) by
locality. Outside \(p\) that axis lies in the literal
\(d\)-support if it exists, and a single \(\tau d\)
clears it, using \(d_i=d_2\), \(v_i=0\).
Use \(\tau=0\) if \(\lambda=p\), since then \(d\)
itself is already within the masked fibre.
Every scored coordinate outside \(p\) is honest;
every nonhonest coordinate of \(p\) is masked.
Thus at the first positive honest nonzero read
of the fixed quartic model \(G\), strictness kills
the advance of \(V\) if \(G(0)=0\), or of \(CV\)
otherwise. The advance is genuine through grade
six, so this contradicts \(JG\ne0\) or \(J[XG]\ne0\)
at the receiver by the
[fixed divisor gate](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md#2-strict-first-honest-primitives-and-the-exhausted-degrees)
at \(m=0\). There is at least one such positive interior
outside \((X-p)H\). The physical unit follows all these
receivers and is not used as an earlier donor.

**If \(\kappa\ne p\) and \(R(\kappa)=0\).** The whole
\(v\)-fibre vanishes; (1) gives \(s^\kappa\in K\)
since \(H(\kappa)\ne0\). Thus the actual \(W\) restriction
on this fibre is exactly \(K\), while
\(g=Y_\kappa Z(\kappa)b^\kappa\notin K\) by its
nonzero fixed pool. The genuine earliest-support
representative of \(g\) modulo \(K\) has a dual
localized actual \(E_6\) column supported from that
physical index, with nonzero \(b\)-read, by the
support fact in cited §3. If this index is last
overall after the \(K\) correction, use that
column in the reflected test; if an off-\(\kappa\)
quiet score is last, use its individual axis.
There is no requirement of a physical honest
peer on this exceptional fibre.

**If \(\kappa\ne p\) and \(R(\kappa)\ne0\).** Since
\(u=0\) there, the true square \(S=RH\) gives
\(w_i=H(\kappa)/R(\kappa)\) at every \(w\)-active peer.
The disjoint classes are then nonzero \(d\) with
constant \(d_2\), nonzero \(w\) with this nonzero
common amplitude, and honest. The localized ordinary
weights on each nonhonest class sum to zero because
\(Bd,Bw\in K\). Hence their combined ordinary row
kills \(1,d,u,w\) and is in \(K\), so it can be
subtracted from the exceptional input after multiplying
by \(Y_\kappa Z(\kappa)\). The surviving honest
ordinary pool there is exactly \(\omega_\kappa>0\).

Furthermore \(K\) itself kills each class indicator
by the same \(1,d,w\) separation. If it touches an
honest entry, it touches at least two. Their literal
contrast lies in \(K\) and spans it; there can be
no third honest peer. The \(s\)-entries on the honest
group are proportional to that same contrast by (1),
because \(H(\kappa)\ne0\). Therefore for the two
actual indices \(i<j\) their sum \(e_i+e_j\) is in
\(E_6\), has nonzero ordinary read, and is supported
from \(i\). One \(K\) correction collects the
remaining coefficient on the earlier \(i\).
If \(K\) does not touch honest, (1) instead gives
\(s_i=0\) individually on all honest peers, and
their individual axes are in \(E_6\).
In either case the latest corrected support now
gives the actual reflected test, allowing every
interleaving of the two peers with other clocks.

These cases cover all exceptional fibres and both
relative positions of the two primal core clocks.
The reductions, order deductions and exclusion here
are written. The referenced exact arithmetic
was verified in pure Python and the stock Init
module on Lean 4.34.1, 4.35.0, 4.36.0 and
4.37.0-rc1. This is not a complete native
protected-chart proof or an increase to the
global real **19–21** interval.
