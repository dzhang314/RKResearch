# The full noncore quadratic at five forward and four adjoint head lengths

**Result.** There is no original strict real nineteen-stage ordinary
rooted order-twelve tableau with
\[
 bA=bY,\quad (bA)_{18}\ne0,\qquad
 (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\quad
 (\dim L_4,\dim L_5)=(4,5),\quad (r,q)=(5,4),
 \qquad d=Ac-c^2/2\notin U .
\]
Here \(C=\operatorname{diag}(c),\,Y=I-C,\,B=\operatorname{diag}(b)\).
The invariant cores \(U,K\) are in the true forward \(F_6\) and
dual \(W=\operatorname{Ann}(E_6)\), respectively. The proof treats
both \(Bd\notin K\) and \(Bd\in K\), without an eighth-rank
assumption or support restriction on the actual second adjoint.
It does not exclude \(d\in U\), a smaller dual head, or other
width-nineteen charts. The unrestricted real interval stays **19–21**.

Throughout a grade is rooted size minus one, \(P_j\) means scalar
degree at most \(j\), and \(J\) is primitive from zero. A coordinate
is *honest* if every actual \(F_6\) read there is zero, even if
its weight is zero. A *raw* coordinate has actual \(b_i=0\).
No clock merger, new tableau, or change of chronological
order is used.

## 1. The original boundary rooms and the noncore geometry

Use the
[adjoint head ledger](../erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank)
and the
[terminal alias ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four).
At \(q=4\) the exact adjoint shapes (equally in \(C\) or \(Y\)) are
\[
 \dim K=1,\qquad W=L_5=K+sP_3(C),\quad
 L_4=K+sP_2(C),\quad W+WC=K+sP_4(C).
\]
The invariant \(K\) is supported on a single numerical clock
\(\kappa\); there are at least six effective \(s\)-labels modulo \(K\).
Consequently any one-clock row in the spread is in \(K\):
its polynomial would otherwise have five distinct roots in
degree at most four. In particular any two honest same-clock
physical peers have a contrast in \(K\); this is not an
assertion that repeated numerical clocks are forbidden.
The spaces \(\{l\in W:lC^j\in W,\ 0\le j\le m\}\) are
\(K+sP_{3-m}\) for \(0\le m\le3\), and \(K\) at \(m=4\).
For example the actual \(E_6+CE_6+C^2 E_6\) has rank sixteen.
Genuine \(L_3\) has rank at least two by strict adjoint growth
and at most three by the two marks into \(W\); hence the true
\(E_8\) has rank sixteen or seventeen. Neither alternative
is used to recover a false higher-grade scalar separation.

The terminal is honest literal physical 19, with \(c_{19}=1\)
and \(b_{19}=1/42\). Put
\[
 F=XD,\qquad D=132X^5-330X^4+300X^3-120X^2+20X-1,
 \qquad \Xi=Z(D)\subset(0,1),\quad\mathcal N=\{0,1\}\cup\Xi .
\]
The original terminal model and sixth and seventh pure rooms are
\[
 \begin{split}
 F(c)&=e_{19}+U_0+wQ(c), & U_0&\in U,\quad Q\in P_4,\\
 F_6&=U+wP_4(C),&
 F_7&=U+wP_5(C)+\mathbb R(JF)(c).
 \end{split}                                                     \tag{1}
\]
The fixed Lobatto rule \(\omega\) on \(\mathcal N\) is positive
and exact through degree eleven, as proved in the
[fixed cardinal rule](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md#3-original-honest-scalar-axes-and-the-three-linear-residuals).
The actual origin is honest; every nonterminal honest clock
lies in \(Z(F)=\{0\}\cup\Xi\) by (1).
Each pure grade-six column vanishes at physical origin
and terminal. Each adjoint in \(W\) vanishes at the terminal.

Here is the part of the
[primal noncore argument](../erk12-nineteen-aligned-five-seven-five-head-noncore-complete/README.md#1-replace-the-literal-pair-by-two-genuine-invariant-amplitudes)
independent of \(q\). In \(F_6/U\), the nonzero \(d\) multiplier
is constant: otherwise its first degree-five overflow is a true
mark \(C^j d\), \(j\le4\), and cannot agree with degree at most
four on the at least seven effective forward head labels.
Rescale \(w\) so \(d=w+u\), \(u\in U\), and absorb \(uQ\) in
the invariant term in (1). Thus
\[
 F(c)=e_{19}+\widetilde U_0+dQ(c),\qquad
 F_6=U+dP_4(C),\qquad
 F_7=U+dP_5(C)+\mathbb R(JF)(c).                                 \tag{2}
\]
True \(F_4=dP_2(C)\), since the three independent marks already
fill rank three. Therefore \(d^2=dP(c)\) for \(P\in P_2\):
at each dirty coordinate \(d_i\ne0\),
\[
                              d_i=P(c_i).                        \tag{3}
\]
In particular all reads at roots of \(P\) have \(d_i=0\).
Also \(F_3=dP_1(C)\): equality with \(F_4\) would put the
four independent \(dP_3\) in \(F_4\) by a true clock mark.
The exact rank and full sixth spread give
\[
 F_5=dP_3(C)+\mathbb R u_*,
 \qquad U=\langle u_*,Cu_*\rangle,\qquad
 u_*=u_\lambda+u_\mu, \quad \lambda\ne\mu .                       \tag{4}
\]
Indeed the kernel of the projection of \(F_5\) modulo \(U\) has
dimension one. If its span and clock mark did not span the
two-dimensional \(U\), \(F_5+CF_5\) could not fill \(F_6\).
The two components \(u_a\) of \(u_*\) are nonzero and supported
on the numerical fibres \(a=\lambda,\mu\); they are not
assumed to be literal axes.

The actual product \(5+6=11\) puts \(BF_5\) in \(W\);
the full spread puts \(BF_6\) in \(W+WC\). Each localized
part of \(BU\) is therefore in \(K\), by commutation with \(C\).
Also all marks through three of \(Bd\) belong to \(W\), since
\(C^j d\in F_{2+j}\subset F_5\). We have proved
\[
                            BU\subset K,\qquad Bd\in K+\mathbb R s.       \tag{5}
\]

## 2. A fixed quadratic and an exact signed Cauchy relation

At any occupied numerical clock \(a\) put
\[
             M_a=\sum_{c_i=a}s_i d_i,\qquad S_a=\sum_{c_i=a}s_i .
\]
Since \(sP_3(C)\subset W\), tests against \(dP_4(C)\) and
\(P_6(c)\) make these pooled moments vanish through degrees
seven and nine, respectively. The first row \(M\) is not zero.
If it were, (2) on each clock, using \(s_{19}=0\) and the
separate localized \(U\) components, would give \(F(a)S_a=0\).
Its six possible sites cannot support ten zero moments.
Each localized component of \(s\) would then kill \(1,d,U\),
hence all of \(E_6=P_6(c)+F_6\), and so lie in \(K\).
This contradicts the choice of \(s\) modulo \(K\).

There are at least nine actual labels with \(M_a\ne0\).
Omit the two \(U\) clocks, leaving at least seven labels with
an actual nonterminal \(U\)-free dirty read. Equations (2)–(3)
at those reads give the exact degree-at-most-six identity
\[
                                 F=P Q.                          \tag{6}
\]
Thus \(P\) is a nonzero multiple of a simple fixed quadratic
divisor of \(F\), and \(Q\) its fixed complementary quartic
up to inverse scale. Define the rational functions
\(S(X)=\sum_a S_a/(X-a)\), \(M(X)=\sum_a M_a/(X-a)\).
Equation (2) gives \(F(a)S_a=Q(a)M_a\) for each \(a\).
The difference between \(S\) and \(M/P\) has only possible
simple poles on \(Z(PQ)\): at a \(P\)-root all the individual
\(d\)-reads are zero, so \(M\) is regular. Both functions decay
as \(O(X^{-11})\) by the true moments. The difference is zero:
\[
                                S=M/P.                           \tag{7}
\]
In particular if \(P(a)\ne0\), the actual \(s\)-pool of
\(\Delta=P(c)-d\) on that fibre is zero. Neither a nonzero
\(s\)-pool nor a nonzero individual ordinary weight is
assumed at each active clock.

## 3. Three paid exclusion tests used below

* **Two-honest input space.** Suppose the discrepancy
  \(\Delta\) on all raw coordinates, and any specifically
  named exceptional scored nonhonest coordinates, agrees
  with the restriction of \(a_\lambda u_\lambda+a_\mu u_\mu\).
  Include all coordinates where that correction could be nonzero,
  except honest reads (which kill \(U\)) and literal 19.
  Every remaining nonhonest read has \(d_i=P(c_i)\).
  For \(f\in XP_2\), the original vector
  \[
                     V_f=P(c)f(c)-df(c)-\alpha u_*
  \]
  has scalar model \(Pf\) and true grade at most five by (4).
  One linear equation \(a_\lambda f(\lambda)=a_\mu f(\mu)=\alpha\)
  clears the specified actual axes, leaving dimension at least two
  of \(f\)'s. Honest reads are \(Pf\); zero, \(P\)-roots and
  literal later unit cause no earlier tap.
  If \(x,y\) are the first two **distinct** positive honest
  clocks outside \(P\) in actual earliest-reveal order, true
  grade-six honesty forces
  \(J[Pf](x)=0\) and \(J[Pf](y)=A^{\rm pool}_{yx}P(x)f(x)\).
  The latter coefficient sums the taps to any earlier honest
  peers at \(x\). The
  [120 fixed quadratic orientations](../erk12-nineteen-aligned-five-seven-five-head-solitary-paired-raw-close/README.md#5-exact-finite-gate)
  show that these two primitive functionals and evaluation at \(x\)
  are independent on \(XP_2\). The two equations therefore
  cannot hold on the two-dimensional input room.

* **Reflected cubic.** Let \(Z_3\) be a nonzero multiple of a
  fixed cubic divisor of \(F\). Suppose an actual row
  \(q_0=bYZ_3(C)-l\), with \(l\in L_4\), is supported on
  honest coordinates \(i\) with \(e_i\in E_6\), and is nonzero
  there with \(q_{0i}=b_iY_i Z_3(c_i)\).
  Take its last nonzero physical read \(i\). Strictness gives
  \((q_0 A)_i=0\); also \(lA\in W\) kills \(e_i\).
  The actual reflected Fubini row
  \[
                   b\,T(Y)A-b(JT)(Y)\in W,\qquad
                   T(X)=X Z_3(1-X)
  \]
  is paid through cost \(5+6=11\). For a true column of
  grade six and model \(p\), this is the identity
  \(\int_0^1 T(1-X)Jp(X)\,dX
      =\int_0^1 (JT)(1-X)p(X)\,dX\).
  Hence \(J[X Z_3(1-X)](Y_i)=0\). The
  [reflected cubic gate](../erk12-nineteen-aligned-five-seven-cubic-reflected-row/README.md#2-original-strict-row-evaluation-and-its-true-grade-cap)
  applies when \(Z_3\mid D\), including \(c_i=0\).
  If the cubic includes zero, then \(c_i\) must be a fixed
  interior, and the
  [origin-factor reflected gate](../erk12-nineteen-aligned-five-seven-five-head-solitary-affine-regular-cubic/README.md#5-exact-origin-factor-reflected-tests)
  excludes it. These uses need no reversed tableau.

* **Forward fixed quartic.** If
  \(V=(C-a)(C-b)(P(c)-d)\) vanishes at all nonhonest axes,
  with \(G=(X-a)(X-b)P\) a multiple of a fixed simple quartic
  divisor of \(F\), then \(V\) has true grade at most four
  and model \(G\). At least one honest fixed positive interior
  outside \(G\) will be explicitly earned in each use. At the
  first physical positive honest nonzero \(G\)-read, the strict
  advance of \(V\) is zero if \(G(0)=0\), or that of \(CV\)
  is zero if \(G(0)\ne0\). The original primitive is
  \(J[X(G/X)]\) or \(J[XG]\) respectively, paid through grade
  at most six and therefore exact at that honest receiver.
  It cannot vanish by the
  [fixed divisor gate](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md#2-strict-first-honest-primitives-and-the-exhausted-degrees)
  at \(m=0\).

A final basic support fact used in these applications is as follows.
An honest coordinate \(i\) with \(e_i\in E_6\) has positive
ordinary weight \(\omega_{c_i}\). For its actual model \(P_i\),
the six moments against \(X^j,\ 0\le j\le5\), are \(b_i c_i^j\).
Using the fixed rule on the left makes a seven-site signed
difference with six moments zero. It has at most six occupied
sites because \(P_i(0)=0\) when \(i\ne1\), or \(P_i(1)=0\)
when \(i=1\). Thus its coefficients are zero. The honest read
\(P_i(c_i)=1\) gives the weight claim. Also any raw-supported
origin-zero vector in \(E_6\) lies in \(F_6\): its true model is
\(XP_0\) with \(\deg P_0\le5\), and the six actual ordinary
moments give \(\int_0^1 XP_0^2=0\).

## 4. Nonzero ordinary image modulo K

If \(Bd\notin K\), normalize the actual generator \(s=Bd\);
(5) permits this in all the flags above. Now \(S/P=O(X^{-13})\).
At every non-\(P\)-root it matches the ordinary dirty residue
even individually, since \(s_i=b_i d_i\); a \(P\)-root can
have only a simple pole since \(s\) vanishes there. Outside
\(\kappa\) a clean scored axis is honest by (2) and (5).
Thus the original ordinary Cauchy row minus the fixed rule
minus \(S/P\) has only simple poles on
\(\mathcal N\cup\{\kappa\}\), and decays as \(O(X^{-13})\)
by actual order twelve. It vanishes. There is positive honest
mass at every fixed site outside \(Z(P)\cup\{\kappa\}\);
in particular at least two interior sites.

If \(Q(\kappa)=0\), take \(Z_3=(X-\kappa)P\) and
\(l=sY(C-\kappa I)\in L_4\). The cubic mask kills all
the actual \(\kappa\) rows, and the corrected row kills every
other dirty or raw coordinate by \(s=Bd\). The nonzero
reads are honest off \(\kappa\), with \(s_i=0\), so their
axes belong to \(E_6\). The reflected cubic test applies.

If \(Q(\kappa)\ne0\), (2) and (6) give the entire original
nonterminal fibre equality
\[
                   Q(\kappa)\Delta^\kappa=\widetilde U_0^\kappa,
                                                                    \tag{8}
\]
where the left restriction excludes literal 19 if needed.
This clears the raw or nonhonest scored exceptional reads
on that fibre by one localized \(U\) component; its honest
reads are already zero in (8). Every other raw axis is
silent for both \(s\) and \(K\), hence in \(E_6\).
It cannot be a raw origin by the honest-axis decoder, so it
is genuine pure by the origin-zero raw support fact and is
in \(U\) by locality. Thus every off-\(\kappa\) raw
discrepancy lies in \(U\) on its fibre with its literal
restriction. All scored \(U\) support is confined to
\(\kappa\) by (5). The two-honest input space now applies.

## 5. Zero ordinary image modulo K

Suppose \(Bd\in K\), so \(BF_6\subset K\). The \(b\)-pool
of (2), separately on each clock, yields
\(F(a)b_a=b_{19}\delta_{a,1}\): each localized product
row belonging to \(K\) kills the constant.
Consequently the ordinary pooled weights are exactly
\(\omega\) on \(\mathcal N\) by the original scalar moments.
Every scored row off \(\kappa\) is honest by \(BF_6\subset K\).
There is exactly one scored honest at every fixed site off
\(\kappa\), and no additional honest raw there (a same-clock
honest contrast would lie in \(K\)). Thus a raw origin is
possible only at \(\kappa=0\).

Call a clock \(a\ne\kappa\) *bad* when the raw \(s\)-pool
of \(\Delta\) there is nonzero. Outside the two \(U\)
clocks, a raw \(d=0\) row would be honest, which was just
excluded, and a dirty row satisfies (3). So bad clocks must
be \(U\) clocks. If \(Q(a)\ne0\), the off-\(\kappa\)
version of (8) puts the entire discrepancy in \(U_a\);
scored \(U\) is zero and \(s\) annihilates \(U_a\),
so this is not a bad clock. Thus bad clocks are fixed
complementary \(Q\)-roots and \(P(a)\ne0\).
At any nonbad off-\(\kappa\) clock the raw \(\Delta\) vector,
extended by zero, annihilates \(W\), has zero literal origin
read, and is pure by the raw support fact. It lies in \(U\)
by locality. Moreover at a unique scored honest off-\(\kappa\)
clock outside \(P\) and the bad clocks, the actual \(s_i=0\)
by (7) after subtracting the zero raw pool. Its coordinate
axis is in \(E_6\).

**If \(Q(\kappa)\ne0\).** With no bad clock, (8) and the
off-\(\kappa\) raw fit give the two-honest test.
With one bad clock \(a\), use \(Z_3=(X-a)P\). Remove the
entire actual \(\kappa\)-part of \(bYZ_3(C)\) as \(l\in K\).
Indeed if \(Y_\kappa P(\kappa)=0\) this part vanishes;
otherwise (8), multiplied by \(B\), puts
\(P(\kappa)b^\kappa=(Bd)^\kappa+B\widetilde U_0^\kappa/Q(\kappa)\)
in \(K\) (physical 19 is not in the remaining case).
All other nonzero reads are the quiet honest ones just
proved. There is at least one positive interior outside
\(P,a,\kappa\). Use the reflected cubic test.
With two bad \(a,b\), both \(U\) clocks are marked by
the forward fixed quartic test. The \(\kappa\) discrepancy
is zero by (8) since there is no \(U\) there. Every
other nonhonest read is either at a marked \(U\) clock
or is dirty and fitted. Some fixed positive interior
outside \(G\) is honest: if \(\kappa\) is a fixed interior label in \(\Xi\) and
\(Q(\kappa)\ne0\), it is a \(P\)-root and already marked.

**If \(Q(\kappa)=0\) and \(\kappa\) is a \(U\) clock.**
With no bad off-\(\kappa\) clock, use \(Z_3=(X-\kappa)P\)
with no correction; its nonzero rows are quiet honest.
With one bad \(a\) off \(\kappa\), mark both \(U\)
clocks in the forward quartic and leave every other
honest score. There is at least one positive honest
interior not marked. There cannot be two bad clocks
outside this \(\kappa\).

**If \(Q(\kappa)=0\) and \(\kappa\) is not a \(U\) clock.**
Here a clean read at \(\kappa\) is honest, and all dirty
reads fit (3). Since \(P(\kappa)\ne0\), the aggregate
dirty \(b\)-weight is zero by \(Bd\in K\).
Thus the actual honest \(\kappa\) pool is the positive
fixed weight. First suppose \(K\) has no honest entry
there. There is exactly one honest peer and it is
scored: another honest contrast would be in \(K\).
It is \(s\)-silent by (7) since all the other peers fit
(3). With zero bad clocks use the two-honest test
(the actual raw \(\kappa\) reads fit). With one bad \(a\),
take \(Z_3=(X-a)P\) and remove as \(l\) only the dirty
\(\kappa\)-part \(Y_\kappa Z_3(\kappa)(Bd)^\kappa/P(\kappa)\)
in \(K\); the quiet honest \(\kappa\) read is retained.
Use the reflected cubic test. With two bad \(a,b\)
take the forward fixed quartic; the actual honest
\(\kappa\) read is retained if not a root.

Finally suppose \(K\) does touch an honest coordinate at
\(\kappa\). Since \(K\) kills \(1,d\) and all dirty
reads there equal \(P(\kappa)\ne0\), its sum on the
honest group is zero. Hence there are at least two
honest entries in its support. Their actual contrast
spans \(K\) because they have identical genuine \(E_6\)
reads. There are exactly two honest peers at this
clock by rank one, and no other \(K\) support. Now
\(BF_6\subset K\) yet has zero entries at the honest
peers, so \(BF_6=0\). All scored rows are honest.
A raw honest peer at \(\kappa\) is possible and is
retained as an actual honest donor or receiver, not
assigned an ordinary score. With zero bad clocks use
the reflected mask \((X-\kappa)P\). With two bad
clocks mark the two \(U\) clocks in the forward
quartic: every genuinely nonhonest read, including
dirty raws at \(\kappa\), is cleared, while a possible
raw honest peer at \(\kappa\) keeps its model and is
included in choosing the earliest honest receiver.
The remaining one-bad case requires the next test.

## 6. One bad clock with a genuine honest K contrast

Write \(a\) for the one bad clock, and \(\mu\) for the
other \(U\) clock. Let \(Z_3=(X-a)P\). At **every actual**
honest coordinate \(i\), the true advance \(Au_*\in F_6\)
has zero read. The true \(A(Cu_*)\in F_7\) reads
\(\zeta JF(c_i)\) by (2), since its other terms are in
\(U+dP_5(C)\). Thus a single fixed \(\gamma=\zeta/(a-\mu)\),
possibly zero, satisfies
\[
                            (A u_a)_i=\gamma JF(c_i)
\]
at all actual honest reads. This is the only seventh-grade
input and does not upgrade honesty beyond six.

Choose the first actual positive honest clock \(x\)
outside \(Z_3\), then the first different such clock \(y\).
At least two distinct positive interiors survive, from their
fixed positive ordinary pools and \(BF_6=0\). Earliest
selection includes any raw honest peer. For the true
degree-three \(f=X(X-a)(X-x)\) use \(V_f\) from §3.
On the nonbad \(\mu\) raw fibre the discrepancy has the
single amplitude \(a_\mu u_\mu\); choose
\(\alpha=a_\mu f(\mu)\). At the bad clock \(a\) the scalar
difference is killed by \(f(a)=0\), so the only nonhonest
contribution to \(V_f\) is exactly \(-\alpha u_a\).
Indeed all scored stages are honest, the other nonbad
raw discrepancies lie in the asserted clock components
of \(U\), and every dirty \(\kappa\) read fits (3).
At an honest stage \(V_f\) has its scalar read \(Pf\).
Before each of \(x,y\) every possible honest contribution
vanishes: zero and masked sites have zero scalar value,
and any earlier occurrence of \(x\) is also killed by \(f(x)\).
The literal unit is after both receivers. True grade-six
advance at \(x,y\) therefore gives
\[
                      J[Pf](x)=-\alpha\gamma JF(x),\qquad
                      J[Pf](y)=-\alpha\gamma JF(y).
\]
No division by an actual residue or by \(JF(x)\) is needed.
The resulting necessary relation is
\[
 JF(x)\,J[X(X-x)Z_3](y)-JF(y)\,J[X(X-x)Z_3](x)=0.                \tag{9}
\]

For a monic \(Z_3=X^3+wX^2+vX+u\) the scaled primitive
is
\[
 60J[X(X-x)Z_3](y)
 =-30xu y^2+20(u-xv)y^3+15(v-xw)y^4+12(w-x)y^5+10y^6.
\]
Also
\(42JF(y)=y^2(792y^5-2310y^4+2520y^3-1260y^2+280y-21)\).
The fixed split at 479 gives the five distinct
simple reductions \(64,163,240,317,416\) for the \(D\)-roots;
the leading coefficient, scaling denominators, zero and unit
retain the required guards. More explicitly all actual roots
are integral at any place over 479 because \(D/132\) is monic
with integral coefficients there; its split simple reduction
makes their reductions distinct. Thus every characteristic-zero
choice of the three omitted roots and two **ordered** receivers
reduces to one of the 80 replayed assignments. Each value of
(9), scaled by \(42\cdot60\), is nonzero modulo 479
(product \(363\)). This closes the last case.

Run [replay.py](replay.py) and [NoncoreFourAdjointTrace.lean](NoncoreFourAdjointTrace.lean)
for the exact arithmetic, the latter a stock module with only
\(\mathrm{Init}\). The actual rooted, rank, support, and
chronology arguments in this packet are written, not a native
Lean theorem.
