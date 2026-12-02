# Every compensated terminal-only scored pair can be shortened in the noninvariant eighth chart

**Result.** Keep the original real strict width-nineteen
ordinary rooted ERK12 protected full-spread solitary flags
\((f_5,f_6;r,q)=(5,7;5,3)\), \(d\in U\), \(bA=bY\),
\((bA)_{18}\ne0\), \(\dim L_4=4,\dim L_5=5\), and
\(\dim E_8=17\) with \(E_8\ne\mathcal H=K^\perp\).
Let \(j<18\) be the other physical local redundancy.
If \(b_j\ne0\), \(c_j\ne1\), \(\widehat b_j=0\) for
\(\widehat b=b+h/(1-c_{18})^2\), and \(A e_j\) is
supported only at terminal 19, then the tableau is
impossible. The conclusion includes every fixed clock,
all literal or nonliteral same-clock comparisons, and
both total-pair score signs. In particular it closes
**all** \(g_{15}=0,\ \widehat b_{15}(1-c_{15})=0\)
states of the [early row-15 chart](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-row-fifteen/README.md).
It does not cover an arbitrary marked live shadow or
assert a new unrestricted real stage bound.

Use true rooted grades (size minus one), \(Y=I-C\),
\(B=\operatorname{diag}(b)\), \(h=2bYA-bY^2\), \(g=hA\),
\(d=Ac-c^2/2\), \(v=Ad\), and \(m=A(Cv)\).
The [actual noninvariant flags](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-late-raw-unit/README.md)
give \(h\) supported at the single clock \(\kappa=c_{18}\),
\(h_{18}=-b_{18}\eta^2\ne0\) for \(\eta=1-\kappa\),
\(E_9=\ker h\), and true \(Bd,Bv\in\mathbb Rh\).
Hence \(\widehat b_j=0\) and \(b_j\ne0\) imply
\[
 c_j=\kappa,\qquad h_j/b_j=h_{18}/b_{18}=-\eta^2,
                    \qquad d_j=d_{18},\quad v_j=v_{18}.          \tag{1}
\]
The last two equalities are the entries of the actual
paid \(Bd,Bv\) lines, not assumptions about stage order.
Both outgoing columns \(Ae_j,Ae_{18}\) are terminal-only,
one by hypothesis and the other by actual strictness.

## 1. What suffices to set the physical score to zero

In the rest of the proof replace only the row at 18 of
the identity by a real row \(S_{18}\) supported on earlier
same-clock peers and 18. Require it to fix the constant
and have nonzero diagonal coefficient \(\beta\). This
makes \(S\) invertible lower triangular, commuting with
\(C\). The actual new coefficients
\(A'=SAS^{-1},\ b'=bS^{-1}\) are strict and aligned and
have the same clocks. If \((S_{18})_j=\beta b_j/b_{18}\),
then \(b'_j=0\) by comparing the \(j,18\) columns in
\(b'S=b\). The plane on \(e_j,e_{18}\) is invariant under
\(S,S^{-1}\); since its old advances are terminal-only,
its new advances are too (the terminal axis is unchanged).
Thus actual alignment and \(b'_j=0\) force \(A'e_j=0\).
It is then enough to show every true rooted vector through
grade eleven transports exactly by \(S\). Extensions commute
by conjugacy, so checking the one altered row on each
possible rooted product suffices. A zero-score inert stage
may be deleted, contradicting the
[real width-eighteen exclusion](../erk12-eighteen-real-coverage-join/PROOF.md).

### Equal genuine profiles through six

When \(j,18\) already agree on \(E_6\), if \(b_j+b_{18}\ne0\)
use their ordinary affine pooling row with diagonal
\(\beta=b_{18}/(b_j+b_{18})\). Both coefficients sum to one
and have the required ratio. On a product of total grade
at most eleven, some factor has grade at most five and
matches at the two peers, so every product transports.

If \(b_j+b_{18}=0\), their literal contrast
\(e_{18}^{\mathsf T}-e_j^{\mathsf T}\) belongs to \(K\):
the numerical clocks coincide and their true \(E_6\) reads
agree, so it kills the entire localized carrier.
Let \(r_j\in K\) be the actual earlier same-clock proxy
normalized at physical \(j\). On the two-dimensional
\(K\) the coefficients at \(j,18\) determine a row, hence
\[
 h=h_{18}(e_{18}^{\mathsf T}-e_j^{\mathsf T})
                            +(h_j+h_{18})r_j
   =h_{18}(e_{18}^{\mathsf T}-e_j^{\mathsf T})
\]
by (1). Thus the two peers agree even through true \(E_9\).
There is an actual earlier same-clock row \(i<j\) because
\(r_j\) is a predecessor proxy killing the constant.
Use \(S_{18}=e_i^{\mathsf T}+\beta(e_{18}-e_j)^{\mathsf T}\)
with \(\beta\ne0\). On two factors of grade at most nine,
the peer differences vanish, and the row reads exactly
the product at its anchor. A factor of grade ten or more
can meet only one of grade at most one through total
grade eleven; such a low factor agrees at all three rows
because the clocks coincide. This proves exact product
transport without assuming any quadratic or higher
agreement of the earlier anchor. The required score
ratio is \(-1\), as supplied by the row.

### Two distinct-amplitude earlier anchors in the same low class

Suppose there are two actual rows \(i_1,i_2<18\), both
different from \(j\), which share the clock and the
true \(E_4\) features of \(j,18\). Suppose all four rows
have actual through-six profiles affine in \(m\), with
common coefficients, and \(m_{i_1}\ne m_{i_2}\).
Write \(Q(X)=(X-m_{i_1})(X-m_{i_2})\), \(\lambda=b_j/b_{18}\).
Take the row coefficients at \(18,j\) to be \(\beta,\beta\lambda\).
If \(Q(m_{18})+\lambda Q(m_j)\ne0\), choose any real \(M\)
with \(Q(M)\ne0\), and set
\[
                  \beta=Q(M)/(Q(m_{18})+\lambda Q(m_j)).
\]
If that denominator vanishes, choose \(M=m_{i_1}\) and
any \(\beta\ne0\). The two coefficients at \(i_1,i_2\)
are then uniquely fixed by mapping \(\mathbf1,m\) to
\(1,M\). They map \(m^2\) to \(M^2\) as well by the
chosen \(Q\)-identity. At any product with a factor through
four, that factor is common on all four rows. Otherwise
the only possible grade splits through eleven are
\((5,5),(5,6),(6,5)\). For these, exact transport is the
quadratic amplitude test just paid. This proves deletion
in the two-anchor case, regardless of any order of the
four real amplitudes or vanishing \(Q\) denominator.

## 2. Actual local comparison or actual two anchors at every clock except one case

The [true first-five inlet](../erk12-nineteen-aligned-five-seven-five-head-solitary-repeat/README.md)
gives \(F_3=\langle d,v\rangle, F_4=\mathbb Rd+vP_1(C)\),
\(F_5=\mathbb Rd+vP_2(C)+\mathbb Rm\), and the localized
sixth pure feature room \(\langle d,v,m\rangle\) at \(p\)
(with the \(d\)-axis included only on its own clock).
The latter follows from the actual independent pair at
physical4,5 and the fixed original expressions of \(v,m\)
in \(u_{\rm core},w\) there. Off \(p\) and the \(d\) support,
\(v=R(c)w,m=M(c)w\) with coprime original \(R,M\).
All of these are true reads and grant exactly the low
profiles used in §1. The local carrier facts are those
of the [neutral census](../erk12-nineteen-full-spread-neutral-head-census/README.md).

If the common \(d\)-read in (1) is nonzero, all other
local pure features vanish by the true separation of
\(d\) from \(u_{\rm core},w,v,m\), so there is literal
through-six equality. Otherwise both are outside the
\(d\) class. Off \(p\), a nonzero \(R(\kappa)\) makes equal
\(v\) imply equal \(w,m\), hence equality through six.
Even if \(R(\kappa)=0\), when the marker \(F(\kappa)\ne0\)
it forces uniform \(w\) on the nondirty-core class, again
with equality through six. The marker equation is
\(F(c)=e_{19}+U_0+wQ_0(c)\), and no term of \(U_0\)
can read on that off-\(p\) class. At a fixed root off \(p\)
with \(R(\kappa)=0\), the class has \(v=0\) and its full
local features are exactly \(1,m\), independently of
any other \(d\)-class there. All low through-four profiles
are common and through-six profiles are affine in \(m\).
If the two amplitudes differ, there must be two distinct
earlier amplitudes before 18 excluding \(j\). Otherwise
redundancy at \(j\) would force its read to agree with
the only earlier amplitude in this class, and 18 with
a different amplitude would be a new feature rather
than a redundancy. Any separate \(d\)-class cannot
supply the missing second \((1,m)\) read. The two-anchor
construction now applies, including the fixed zero clock.

At \(p\) with \(F(p)\ne0\), the actual marker gives the
nondirty-core nonterminal indicator in the pure two-plane,
and the true square \(v^2\) gives the two \(v\)-classes
with amplitudes \(v_4,v_5\) as in the
[row-15 interlock](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-row-fifteen/README.md).
Equal \(v\)-reads imply equal true \(E_6\) profiles.
At fixed \(p\), write \(v^2=\alpha v+\beta_0 m\) on
that plane. If \(v_5\ne0\), then \(\beta_0\ne0\) by its
two nonzero distinct original amplitudes at 4,5. Thus
equal \(v\)-reads still give equal \(m\) and equality through
six. If \(v_5=0\), the actual \(m_5\ne0\) from the true
first-five computation, giving \(\beta_0=0\), and all
nondirty-core \(v\)-values are in \(\{0,v_4\}\).
The remaining case is thus fixed \(p\) with \(v_5=0\),
equal \(v\) but distinct \(m\) at \(j,18\), and no two
earlier same-class distinct amplitudes. We treat it without
assuming that the two occupied classes can be separated by
any unpaid higher rooted product.

## 3. Exact fixed-\(p\) exception: a pure second-adjoint square refund

Call the class containing \(j,18\) in the last case \(G\),
and the other \(v\)-class \(O\). The complete nondirty-core
feature rank at fixed \(p\) is exactly three (\(1,v,m\)),
from the independent original two-plane and the nonzero
fixed scalar pool. Since both original redundancies are
at this clock, \(\dim K^p=2\). A \(d\)-indicator class on
this clock, if present, contains at most one row: any
two such actual peers agree on the local carrier and
would give another redundancy, and neither \(j\) nor
18 is on this class. Consequently there are exactly five
nondirty-core physical rows on the clock.
The physical \(G\) contains either original 4 or original
5 independently of the late pair. If it contained two
earlier rows other than \(j\), their \(m\)-amplitudes
would have to differ, since otherwise the later of those
would itself be another original physical redundancy.
Hence in the unclosed case \(G\) has three rows (one earlier
anchor and \(j,18\)), and \(O\) has two actual earlier rows
\(i_1,i_2\) of distinct \(m\)-amplitudes by the same reason.
Neither is a future row of the tableau relative to 18.

In fact the true \(h\) is supported only on \(G\). If
its common \(v\)-amplitude is nonzero, then the actual
\(Bv\in\mathbb Rh\) has a nonzero scalar at \(j\) by
\(b_j\ne0\), so \(h\) is proportional to \(Bv\) and
has no support in the zero-\(v\) class or \(d\) class.
If its common amplitude is zero, use the true rows
\(h\odot v\) and \(h\odot d\). They kill \(E_6\) because
\(h\) kills actual \(E_9\), and the actual products cost
\(3+6=9\) and \(2+6=8\), respectively; equivalently
backward budgets \(2+3+6=11\) and \(2+2+6=10\).
Both rows are localized on \(p\), hence belong to \(K\).
The first is supported only on the two \(O\) rows. Their
distinct \(m\)-amplitudes separate \(1,m\), which \(K\)
kills, so that row is zero. The second is supported
only on the isolated \(d\)-class and is zero by its
constant pairing. Thus \(h\) is zero on \(O\) and the
\(d\)-class also in this case. This derives the support
by a paid real comparison, not by sign assumptions or
multiplication by an ungraded class indicator.

Take
\[
 S_{18}=\lambda_0 e_{i_1}^{\mathsf T}
               +(1-\lambda_0)e_{i_2}^{\mathsf T}+\nu h .
\]
It fixes the constant, uses a single true clock and has
nonzero diagonal \(\nu h_{18}\) when \(\nu\ne0\). Its score
coefficient at \(j\) has the required ratio by (1).
Choose \(\lambda_0,\nu\ne0\) with
\[
        \lambda_0(1-\lambda_0)(m_{i_1}-m_{i_2})^2
                            +\nu\,h(m^{\odot2})=0 .            \tag{2}
\]
If \(h(m^{\odot2})\ne0\), take \(\lambda_0=1/2\)
and solve with \(\nu\ne0\). Otherwise take \(\lambda_0=1\)
and any nonzero \(\nu\). The read \(h(m^{\odot2})\) is
*arbitrary*; no unearned grade-twelve zero is used.

Here is the exact transport at total grade at most eleven.
When one factor has grade at most four, that factor is
constant separately on \(G\) and \(O\), because true
\(E_4\) has just the scalar, \(d,v\) features on this
clock, and \(d=0\) on both groups. Call its constants
\(L_G,L_O\). Since \(h\) is supported on \(G\) and kills
\(\mathbf 1\), the difference between the transported
product and product of transported factors is precisely
\(\nu(L_G-L_O)h\) applied to the other actual factor.
If that factor has grade at most nine, the read vanishes
by true \(hE_9=0\). Otherwise the low factor has grade
at most one and \(L_G=L_O\) from the common clock.
If neither factor has grade at most four, their only
possible splits are \((5,5),(5,6),(6,5)\). On both groups
each genuine profile is affine in \(m\), with the **same
slope** on both, since its local feature form is exactly
\(\text{constant}+a v+b m\) with \(d=0\). Each factor is
killed by \(h\); the \(h\)-read of their product is the
product of their slopes times \(h(m^{\odot2})\), using
\(h\mathbf1=hm=0\) on \(G\). The ordinary two-anchor
product deviation is the same slope product times
\(\lambda_0(1-\lambda_0)(m_{i_1}-m_{i_2})^2\). These two
contributions cancel by (2). This proves all product
splits and closes the exceptional silent scored pair.

For the early row-15 application the original two
vanishing reads give terminal-only outgoing by the
[row-15 interlock](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-row-fifteen/README.md#3-two-vanishing-original-reads-clear-all-nonterminal-outgoing-taps),
which already excludes the raw and unit cases. This
packet covers every remaining silent pair with those
premises. It is exact written algebra and comparison
rank only, not an exclusion of all noninvariant E8.
