# Actual tail ranks and pair positions in the coupled radial case

This companion continues the [checksummed late-double proof](README.md).
Sections 1–3 and the original replay remain in that archive. The
arguments below use the true nineteen-stage tableau. They are written
necessary conditions, not an exclusion of the whole case or a change
to the real ERK12 interval of 19–20 stages.

## 4. A cut pairing locates the physical match without the regular profile

This section requires the aligned, full-spread \\((5,7)\\) double
escape with multiclock \\(h\\), quadratic head in the invariant
core, and the genuine coupled radial identities
\\(Bv=h p_1(C)\\ne0\\), both complementary coefficients nonzero,
and \\(N_1=\\nu X\\ne0\\). It does not require the regular Cramer
profile or a silent origin. The radial census and couplings in
§1 make every physical stage \\(3,\\ldots,18\\) active for \\(h\\).
At a complete double the two ratios \\(b_i/h_i\\) differ, including
at unit. At the sole possible root of \\(p_1\\) use the two
distinct heads \\(0,R_3(c_i)\\), as in §1: one peer has zero
ordinary weight and the other has nonzero weight. Thus there
is at most one numerical label carrying a zero ordinary weight.
At numerical zero the active origin itself prevents a middle
double; for a silent origin, use the canceled original marker
from the grade-seven alias identities.

**The cut inequality.** At a cut after physical \\(k\\), suppose
the remaining middle stages have at most six sites, at least
three labels, and a complete nonunit double at \\(r\\). Let
\\(U\\) consist of actual \\(E_6\\) vectors zero through the cut and
also on literal stage 19. Let \\(T\\) be the subspace of
\\(bP_4(C)+hP_2(C)\\) whose entries vanish strictly after the cut.
Then
\\[
                 \\dim U+\\dim T\\le3.                         \\tag{7}
\\]
The scalar model \\(Q\\) of a vector in \\(U\\) lies in
\\(X(1-X)P_4\\), by the exact endpoint reads. It determines the
vector: if \\(Q=0\\), the \\(bP_5\\) pairings kill each \\(b\\)-weighted
clock pool in the middle tail. Only doubles and at most one
ordinary-silent singleton remain. The \\(hP_3\\) pairings kill
their at most four \\(h\\)-weighted pools; unequal \\(b_i/h_i\\)
on each double and nonzero \\(h_i\\) on each singleton give zero
at every physical site.

The backward presentation \\(bp(C)+hs(C)\\) is injective:
pair a zero row with \\(p(C)\\mathbf1\\) to get \\(\\int_0^1p^2=0\\),
then use the distinct active \\(h\\) labels. Thus that row room
has dimension eight. On \\(T\\) the projection to \\(p\\) is
injective, since \\(s\\) alone cannot vanish at three tail labels
unless zero. It gives a polynomial subspace
\\(S\\subseteq(X-1)(X-r)P_2\\), by the terminal and two-peer reads.
Disjoint support and strictness make the pairings with
\\(\\mathbf u,C\\mathbf u,A\\mathbf u\\) vanish. Since \\(hP_2\\subset L_4\\),
the remaining scalar pairings are
\\(\\int pQ=\\int pXQ=\\int pJQ=0\\), at total grades 10, 11, 11.
Equivalently every \\(Q\\) is orthogonal to \\(S+XS+J^*S\\), where
\\(J^*\\) integrates to one.

If \\(m=\\dim S>0\\), this test space has dimension at least \\(m+2\\).
For a polynomial with roots \\(1,r\\), its reverse primitive
cannot be an affine polynomial times itself: that affine
factor would have to vanish at both roots by multiplicity.
This proves the claim for \\(m=1\\). For \\(m=2\\), either \\(S+XS\\)
has dimension four, or \\(S=p_0P_1\\), and \\(J^*p_0\\) is outside
\\(p_0P_2\\). For \\(m=3\\), use \\(p_0=(X-1)(X-r)\\) and the same
argument. All test polynomials have degree at most five and
vanish at one; a nonzero test \\((1-X)g\\) pairs positively with
\\(X(1-X)g\\). This proves (7) for the cuts used here, where
\\(\\dim T\\ge 8-(19-k)>0\\).

**The second primitive excludes a second pair.** On a complete
double at \\(x\\) the actual marker has \\(w=\\pi(x)-m(x)v\\),
\\(\\pi=D_5/\\nu\\). Here \\(\\pi(x)\\ne0\\), since otherwise the
second coupling would force equal heads. Only the pointwise
formula at the paired label is needed. For any suffix-zero
row \\(r_0=bp(C)+hs(C)\\) of the above grades,
\\[
 r_0 A=b(J^*p)(C)+hL(C)+\\gamma Bw,\\qquad \\deg L\\le3.
\\]
The difference with the scalar primitive is in \\(W=L_5\\) by
integration by parts at grades \\(4+7=5+6=11\\), and \\(Bw\\)
spans the complement to \\(hP_3\\). At a complete double the
two \\(h_i\\)-normalized zero reads can be subtracted. The identity
\\((b_i/h_i)w_i=\\pi(x)(b_i/h_i)-m(x)p_1(x)\\) gives
\\[
                        (J^*p)(x)+\\gamma\\pi(x)=0.            \\tag{8}
\\]

Suppose two complete pairs lie among physical \\(14,\\ldots,18\\),
with other site \\(z\\). If the pair labels are \\(1,r\\), use
\\(p=(X-1)(X-r)\\) and \\(s=-(b_z/h_z)p\\). These give zero reads
at 14 through 19. The unit pair in (8) forces \\(\\gamma=0\\),
but \\(J^*p(r)=-(1-r)^3/6\\ne0\\).
If both labels \\(r,s_0\\) are nonunit, put
\\(g=(X-1)(X-r)(X-s_0)\\). For each \\(L=1,X\\), take \\(p=gL\\)
and \\(s=-(b_z/h_z)(z-1)L(z)(X-r)(X-s_0)\\). Again the row
vanishes on 14 through 19, and (8) requires both primitive
evaluation vectors at \\(r,s_0\\) to be proportional to the
same vector \\((\\pi(r),\\pi(s_0))\\). Their determinant is
\\[
                    \\frac{(r-1)^3(r-s_0)^3(s_0-1)^3}{120},
\\]
which is nonzero. The endpoint cubes follow by rescaling each
integral; subtracting the endpoint rows gives the difference
cube. The total degree is at most nine, and \\(r=0,s_0=2\\)
fixes the factor \\(1/120\\).

The optional prior unit fold in §1 would put two complete
pairs within physical \\(14,\\ldots,18\\): unit 17/16 and nonunit
15/14, or unit 17/15 and nonunit 16/14. Both are impossible.
Thus the match is literally 15/16 and the two locations 17/18
have distinct other labels, by the same matched inlet.

**The first thirteen physical reads already suffice.** Keep the genuinely
coupled radial hypotheses above, with either status of the literal origin.
The five physical rows 14–18 have four distinct \(h\)-active labels,
with the sole complete pair at 15/16. The original cubic head has
\(v_{15}\ne v_{16}\): at the pair label the radial identity
\(\Delta=\delta/\prod_{i=3}^{18}(X-c_i)\), \(\delta\ne0\), has a genuine
double pole with coefficient \(h_{15}h_{16}(v_{15}-v_{16})^2\).
The active-origin occupancy bound rules out a middle zero pair if
\(h_1\ne0\); in the silent case \(h_1=0\) contributes no term.

The four genuine rows \(hC^j\), \(0\le j\le3\), annihilate \(E_6\).
So does \(h\operatorname{diag}(v)\): multiplication by the actual
\(v\in F_3\) sends \(E_6\) into \(E_9\), which \(h\in L_2\) annihilates
by the exact grade budget \(2+3+6=11\). Now take \(u\in E_6\) zero
through physical 13. Physical 19 contributes to none of these rows.
Vandermonde on the four tail labels gives zero \(h\)-pools; hence
among rows 14–18 only an \(h\)-neutral contrast at 15/16 can remain.
The additional \(h\operatorname{diag}(v)\) read kills it since the
two head values differ. The full prefix kernel is therefore exactly
\(\mathbb R e_{19}\), and \(E_6\) has rank 13 on its first thirteen rows.

The constrained space with zero reads at 1, 2 and 19 has dimension 11:
these reads are independent on the genuine columns \(\mathbf1,e_2,e_{19}\).
Its first eleven middle reads (physical 3–13) are an isomorphism,
so all their shorter prefixes have full row rank as well. The argument
uses no ordinary weight signs, scalar model at the origin, or Cramer
prefix guard. It does not replace the grade-four comparison that already
earned the physical tail inventory.

These are necessary conditions in the coupled radial chart,
not an exclusion of it.

## 5. No complete clock-one pair in the last six middle stages

Still in the genuinely coupled radial chart of §4, with either
origin status, no complete unit pair lies in physical 13–18.
Since the nonunit match is 15/16 and §4 forbids two pairs in
14–18, the only possible unit pairs there are 13/14 and 13/17.
Put \\(x=c_{15}=c_{16}\\), \\(\\rho=1-x\\), \\(\\upsilon=1-c_{17}\\),
and \\(\\tau=1-c_{18}\\). The three reflected labels are distinct,
and \\(\\rho,\\tau\\ne0\\). With \\(\\beta=bY\\), the last row gives
\\(\\beta_{18}/h_{18}=-1/\\tau\\).

Choose a contrast \\(\\mathbf z_0\\) at the match, with
\\(h\\mathbf z_0=0\\) and \\(\\beta\\mathbf z_0\\ne0\\). Its actual advance
\\(\\mathbf w_0=A\\mathbf z_0\\) has \\(h\\)- and \\(\\beta\\)-active reads
only at 16–18. The genuine \\(hA,(hY)A\\) marks give
\\(h\\mathbf w_0=hY\\mathbf w_0=0\\), while the three true
\\(\\beta\\)-primitive identities give
\\[
 \\frac{\\beta Y^j\\mathbf w_0}{\\beta\\mathbf w_0}
       =\\frac{2\\rho^j}{j+2},\\quad 0\\le j\\le2,
 \\qquad \\beta\\mathbf w_0=\\frac{\\rho}{2}\\beta\\mathbf z_0\\ne0 .
\\]
They use only the original paid grades. The three \\(h\\)-weighted
reads are proportional to the barycentric weights. Pairing with
the quadratic cardinal numerators at 18 and 17 gives normalized
\\(\\beta\\) moments \\(\\rho(2\\upsilon-\\rho)/6\\) and
\\(\\rho(2\\tau-\\rho)/6\\), respectively. The first is nonzero
by \\(\\beta_{18}/h_{18}\\ne0\\), so their ratio gives
\\[
          \\frac{\\beta_{17}}{h_{17}}
            =\\frac{2\\tau-\\rho}{\\tau(\\rho-2\\upsilon)} .
\\]

Let the remaining singletons be \\(z,y\\) with \\(y=c_{18}\\),
and write \\(R_z,R_y\\) for their \\(b_i/h_i\\) ratios. For
\\(L\\in P_2\\) satisfying \\(R_zL(z)=R_yL(y)\\), choose the
original row \\(bp(C)+hs(C)\\) with
\\(p=(X-1)(X-x)L\\) and \\(s=-R_zL(z)(X-1)(X-x)\\).
It vanishes on 13–19 by the two pairs and the calibration at
the singletons. The second primitive at the unit pair forces
\\(\\gamma=0\\) in (8); at the nonunit pair it then forces
\\(I(L)=\\int_x^1(X-1)(X-x)L(X)\\,dX=0\\).
The two nonzero functionals \\(I\\) and \\(L\\mapsto R_zL(z)-R_yL(y)\\)
are therefore proportional. Put \\(\\mu=(1+x)/2\\).
For pair 13/17, the displayed ratio gives \\(2\\tau=\\rho\\)
because \\(\\beta_{17}=0\\). For pair 13/14, the other singleton
is 17, and applying proportionality to \\(L=X-\\mu\\)
gives \\((2\\tau-\\rho)(\\tau-\\upsilon)/(2\\tau^2\\upsilon)=0\\),
so again \\(2\\tau=\\rho\\). Thus \\(y=\\mu\\).
Now \\(L=(X-y)(X-z)\\) satisfies the singleton calibration,
but symmetry gives \\(I(L)=I((X-\\mu)^2)=-(1-x)^5/120\\ne0\\).
This excludes both complete unit pairs, not an earlier unit
peer, a unit singleton, or a second nonunit pair.

## 6. A second nonunit pair must be consecutive at 13/14

Keep the genuinely coupled radial hypotheses, with either origin
status. Write \\(r=c_{15}=c_{16}\\), \\(\\mu=(1+r)/2\\),
\\(\\rho=1-r\\), and \\(\\lambda=(2\\tau-\\rho)/(2\\tau)\\), with
\\(\\tau=1-c_{18}\\) as above. Any other complete pair in 13–18
has a nonunit label \\(s\\ne r\\) and includes row 13, by §§4–5.
The true grade-three row \\(R=bp(C)+hs_1(C)\\), with
\\[
 p=(X-1)(X-r)(X-\\mu),\\qquad s_1=\\lambda(X-r),
\\]
is supported through row 14. It vanishes at the matched pair and
terminal directly, and at 17 and 18 the two reflected-clock
ratios from §5 give the zero read
\\(-(\\beta_i/h_i)(c_i-\\mu)+\\lambda=0\\) after factoring out
\\(h_i(c_i-r)\\). Its reverse scalar primitive is
\\(q=J^*p=-(X-1)^2(X-r)^2/4\\).

Set \\(a=c_{14}\\). Both \\(RA^2\\) and \\(R(C-aI)A\\) are true
grade-five rows supported through row 12: the two advances
move the first support left twice, and in the second row
\\(C-aI\\) kills row 14 before the advance. They vanish on both
peers of each complete pair at \\(r,s\\). As in (8), the
grade-five row form \\(bP(C)+hL(C)+\\gamma Bw\\) then gives equal
ratios \\(P(r)/\\pi(r)=P(s)/\\pi(s)\\) for each row. Integration by
parts gives their scalar model difference
\\[
             J^*((X-a)p)-J^*q=(X-a)q .
\\]
It is zero at \\(r\\), hence must vanish at \\(s\\). Since \\(s\\ne r,1\\),
\\(q(s)\\ne0\\) and \\(a=s\\). Thus if the second nonunit pair exists
within 13–18, its other member is row 14, never row 17 or 18.

For the remaining consecutive pair, put \\(t=1-r,\\ u=1-s\\).
The first of those two rows gives the necessary selector
\\[
 t^5D_5(u)-D_5(t)u^3(10t^2-15tu+6u^2)=0.
\\]
This follows by integrating \\(q\\) and reflecting \\(D_5\\).
The numerator vanishes at \\(u=t\\) and is \\(-t^5\\ne0\\) at
\\(u=0\\); deflating the forbidden value \\(u=t\\) leaves a
nonzero polynomial of degree at most four. This does not
exclude the remaining consecutive pair or the wider chart.

## 7. The grade-five prefix excludes a bridge through row 12

Suppose the two nonunit pairs are \(s=c_{13}=c_{14}\) and
\(r=c_{15}=c_{16}\), as in §6. We will show that row 12
cannot share its clock with 17 or 18, and that the first
eleven reads of \(E_5\) are independent. The argument uses
the actual grade-five rank to construct an input and then
excludes that input by a paid primitive identity.

**What a bridge would force.** Since \(E_5+CE_5\subset E_6\),
\(E_5\subset\operatorname{Ann}(W+WC)\). The latter has
dimension twelve by the full spread, and also contains
\(\mathbf e_{19}\). The [terminal scalar model](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md)
of \(\mathbf e_{19}\) first appears in grade six, so this
annihilator is \(E_5\oplus\mathbb R\mathbf e_{19}\).
Here \(W+WC=hP_4+\operatorname{span}(Bw,BwC)\).
On its vectors vanishing through row 11, the \(hP_4\) rows
separate every \(h\)-weighted pool on the at most five middle
tail labels. Row 19 is silent. Each singleton therefore
vanishes, and each complete pair retains just its \(h\)-neutral
contrast. On each pair the \(Bw\) read is a nonzero multiple
of the \(h\,\operatorname{diag}(v)\) read, by the coupled
identity of §4; the head values differ on that pair. The
rows \(Bw,BwC\) hence give two independent Vandermonde tests
on the contrast amplitudes. With no bridge there are only
two pair contrasts and none survives. With a bridge at
\(t=c_{12}=c_j\), \(j=17\) or \(18\), there are three pair
contrasts and exactly one line survives apart from the
terminal axis. Each of its three contrast amplitudes is
nonzero. The direct sum supplies an actual
\(\mathbf g\in E_5\) on that line, with \(g_{12}\ne0\).

**The bridge would force a nonzero advance.** Use the
grade-three \(R\) and primitive \(q\) of §6. The true rows
\(R(C-sI)A\) and \(RA^2\) are supported through 11 and 12,
respectively, and their scalar parts differ by \((X-s)q\).
They have the same complement coefficient \(\gamma\) in
(8), because their scalar parts agree at \(r\) and
\(\pi(r)\ne0\). If \(t=1\), the first row vanishes on both
bridge peers and its scalar part is zero at one. But at
a nonterminal unit pair \(\pi(1)=D_5(1)/\nu\ne0\), so (8)
would force \(\gamma=0\), contrary to the nonzero
\(J^*q(r)=-(1-r)^5/120\). Thus \(t\ne1\).

In the nonunit case, the peer at \(j\) has zero \(RA^2\)
read. Subtracting the two \(h\)-normalized bridge reads,
with \(\omega_i\coloneqq b_i/h_i\), gives
\[
 (RA^2)_{12}=-h_{12}(\omega_{12}-\omega_j)(t-s)q(t)\ne0 .
\]
Here \(t\ne r,s\) by the multiplicity cap, and the peer ratios
are unequal. Since \(RA\) is supported through 13,
\((RA^2)_{12}=(RA)_{13}A_{13,12}\); in particular
\((A\mathbf g)_{13}=A_{13,12}g_{12}\ne0\).

**One Hermite test is enough.** For any \(\mathbf g\in E_5\)
with scalar model \(G\), and any \(H\in P_6\) with \(H(1)=0\),
the original order identities give
\[
 \mathbf b^\top H(C)\mathbf g+
 \mathbf b^\top H'(C)A\mathbf g
       =\int_0^1(HG+H'JG)\,dX=0,
 \qquad (JG)(X)=\int_0^X G(t)\,dt .
\]
The costs are \(6+5=11\) and \(5+6=11\); the boundary at
zero vanishes because \(JG(0)=0\). This is also the existing
[Lean backward-model pairing](../rk-native-paid-backward-model-pairing/RKPaidBackwardModelPairing.lean#L108)
with test \(H'\) and grades \(m=n=5\): its backward primitive
is \(H(1)-H=-H\). Choose
\[
                   H(X)\coloneqq(X-r)(X-s)^2(X-t)(X-1)^2.
\]
The first weighted sum vanishes on the whole support of
\(\mathbf g\), including row 19. The true \(A\mathbf g\)
vanishes through row 12, so the \(hP_3\) tests again leave only
the two middle \(h\)-neutral contrasts at \(r,s\). The
contrast at \(s\) is nonzero by the row-13 read.
The true \(h\,\operatorname{diag}(v)\) row annihilates \(E_6\)
at cost \(2+3+6=11\); hence the contrast at \(r\) is also
nonzero. Its ordinary \(b\)-pool is nonzero by the unequal
pair ratios. Since \(H'(s)=H'(1)=0\) but \(H'(r)\ne0\), the
second weighted sum is nonzero. This contradiction excludes
the bridge.

Thus \(E_5\) already has rank eleven through row 11 with the
consecutive two-pair hypothesis. No regular-prefix guard,
new scalar replay, or unrestricted stage lower bound is
used here.

## 8. No bridge from 11 to 17 or 18

Retain the two nonunit pairs of §7. We now exclude
\(t=c_{11}=c_j\), \(j\in\{17,18\}\), without further
marker-degree, origin-status or forward prefix guards. A bridge would determine the
two-dimensional space of scalar models of grade-five inputs
vanishing through 9. But the forward chronology forces a polynomial
in that space with incompatible low derivatives, or three different
clocks at which two ratios must agree.

**Two strict steps.** By §7 the five distinct middle labels on
11–18 have the three pairs \(r,s,t\) and two singletons. Apply
the same \(E_5\oplus\mathbb R e_{19}=\operatorname{Ann}(W+WC)\)
argument as in §7 to the cut after 10: there is a genuine
\(g\in E_5\) supported on the three \(h\)-neutral contrasts and
the terminal, with each contrast nonzero. On the three labels,
its ordinary pools \(m_x\) satisfy
\[
 \sum m_x\pi(x)=\sum x m_x\pi(x)=0 .
\]
In particular \(A_{12,11}\ne0\). Otherwise \(Ag\) vanishes
through 12 and lies on the two contrasts at \(r,s\) and the terminal,
by the \(hP_3\) tests. It cannot be purely terminal: its scalar
model is the primitive from zero of a polynomial vanishing at zero,
while the terminal model \(XD_5\) has nonzero derivative there.
A zero scalar model for \(g\) is impossible by the nonzero ordinary
pools and the \(bP_6\) tests. Thus both contrasts of \(Ag\) are
nonzero by the additional \(h\operatorname{diag}(v)\) test of §4.
The Hermite polynomial of §7 gives the same contradiction (even
if \(t=1\)).

Set \(S=R(C-sI)\) with \(R\) from §6. It has grade four and is
supported through 12. The identity
\(XJf=J(Xf)+J^2f\) makes
\(S(CA-AC-A^2)\) annihilate \(E_5\) at cost \(4+2+5=11\).
The row is supported through 11, so §7 gives
\[
 S(CA-AC-A^2)=0 .
\]
At 11 this forces \(S_{12}=0\), since \(A_{12,11}\ne0\) and
\(c_{12}\ne t\). Also \(S_{11}\ne0\): \(S_j=0\), the ordinary
ratios differ at this pair, and the scalar part of \(S\) is nonzero
there provided \(t\notin\{1,(1+r)/2\}\). We verify both exclusions
before using this assertion.

**The pair equations.** Put \(a=1-r\), \(y=(1-X)/a\),
\(u=(1-s)/a\), \(v=(1-t)/a\) (here \(v\) is a scalar, not the
original head), \(D(y)=D_5(1-ay)\), and
\[
 Q(y)=y^2(y-1)^2,\qquad
 P(y)=30\left((u-y)Q(y)+\int_0^y Q(w)\,dw\right).
\]
The scalar model of \(SA\) is \(-a^5P/120\). The row vanishes
on all three pairs and its grade-five residual belongs to \(W\).
Thus (8) gives
\[
 D(x)=P(x)D(1)\quad(x=u,v),\qquad P(1)=1 .
\]
This immediately excludes \(v=0\). Since \(SA^2\) has grade six,
its residual annihilates \(E_5\) and is terminal-zero. It therefore
belongs to \(W+WC\) by §7. On the pairs the scalar part must be
\(D\) times an affine polynomial. Equivalently
\[
 0=\det[ P(x),xP(x),\int_0^x P(w)\,dw ]_{x=1,u,v}
   =-10u^3v^2(u-1)(u-v)(v-1) B(u,v),
\]
where
\[
 B=18u^3v-18u^3-12u^2v^2-21u^2v+33u^2
    +18uv^2-4uv-15u-4v^2+5v .
\]
For the following computations set
\[
 F=\frac{D(u)-P(u)D(1)}{u-1},\quad
 G=\frac{D(v)-P(v)D(1)}{v-1},\quad
 U=\operatorname{Res}_a(F,\operatorname{Res}_v(G,B)).
\]
These are polynomials. Up to nonzero scalar the [exact replay](bridge11.py) gives
\(U=u^{15}(u-1)^7(6u^2-15u+10)^5U_{68}\), where \(U_{68}\) is
irreducible of degree 68. The full-degree factor lists at 19, 31
and 37 have only 0 and 68 as common subset sums. The quadratic is
positive everywhere,
so \(U_{68}(u)=0\). Take the place \(u\equiv26\pmod{29}\)
of this field; the root is simple. The \(a\)-leader of \(F\)
is a unit there. Upon reducing the two polynomials
\(F,\operatorname{Res}_v(G,B)\) at this place, their gcd is \(a-21\).
Thus \(a\) is integral and reduces to 21 at any extension.
Likewise \(B\) has unit \(v\)-leader and gcd \(v-5\)
with \(G\) after reduction. Hence \(v\equiv5\), in particular
\(v\ne1/2\). This establishes \(S_{11}\ne0\), and the commutator
identity at 10 now gives \(A_{11,10}=0\) because \(c_{10}\ne t\).

**Pull back the contrast.** The map \(A\) takes \(E_5\) inputs
zero through 9 into \(E_6\) outputs zero through 11, since the
newest tap vanishes. Modulo the terminal this is a map between
two-dimensional spaces, by §§4 and 7. It is injective. Indeed,
if the output is purely terminal, the same scalar derivative at
zero shows that the input is pure. It vanishes at 19 by the true
\(5+6\) product with \(e_{19}\). There are at most six middle labels in 10–18, so the ordinary \(bP_6\) tests kill all ordinary pools.
Only the at most four doubles and at most one ordinary-silent
singleton survive (all silent ordinary middle sites share the
sole possible root of the affine ordinary product). The \(hP_4\) tests then kill those pools as
well, so the input vanishes.

Write \(Y_*=(I-C)/a\). The vector \((Y_*-vI)g\) belongs to the
target. Thus there is a true input \(k\in E_5\) zero through 9
satisfying
\[
 Ak=-a(Y_*-vI)g+\lambda e_{19}.
\]
Normalize \(g\) so that its three ordinary pools, indexed by
reflected labels, are
\[
 m_x=\frac{1}{P(x)\prod_{w\in\{1,u,v\}\setminus\{x\}}(x-w)}
       \qquad(x=1,u,v)
\]
by the two pool equations. For \(f\in P_6\) with \(f(0)=0\),
use the true §7 derivative pairing with \(H(X)=f((1-X)/a)\).
Since \(H'=-f'(y)/a\), it gives
\[
 K(f)\coloneqq b^\top f(Y_*)k
    =-\sum_x (x-v)m_x f'(x)-z f'(0),
 \qquad z=-b_{19}(Ak)_{19}/a .
\]
The value of \(z\) is fixed by \(K(yD)=0\): the scalar model of
\(k\) belongs to \(XP_4\), and \(D_5\) is orthogonal to \(P_4\)
with weight \(X(1-X)\). This uses no grade above eleven.

**Three properties of the resulting scalar space.** Let \(G_0,K_0\)
be the original scalar models of \(g,k\) in the original clock \(X\).
Both lie in \(XP_4\). Their moments against \(X^i(1-X)\) for
\(0\le i\le4\) follow from the ordinary pools and the last formula
with \(f(y)=ay(1-ay)^i\). The Gram matrix
\((1/((i+j+2)(i+j+3)))_{0\le i,j\le4}\) is invertible modulo 29.
At the place above, \((m_1,m_u,m_v,z)\equiv(9,20,10,24)\).
The columns of coefficients of \(G_0,K_0\) from \(X\) through \(X^5\)
therefore reduce to
\[
 (2,16,24,4,7)^\top,\qquad (23,23,17,21,0)^\top .
\]
They are independent. Thus these two models span the entire
space in question, whose dimension is at most two by §7. The line
with derivative zero at zero is spanned by
\(J_0=K_0'(0)G_0-G_0'(0)K_0\).
We will use the following exact consequences.

* \(J_0\) has order exactly two at zero and no repeated nonzero root.
* \(J_0'\) cannot vanish at both \(x,2x\) for \(x\ne0\).

Indeed the cubics \(J_0/X^2\) and \(J_0'/X\) retain full degree
modulo 29; the first has nonzero constant and is squarefree,
and the second is coprime to its double-argument polynomial.

* At three distinct real labels where \(D_5\ne0\), the two
  ratios \((G_0/D_5,K_0/D_5)\) cannot have the same ordered pair
  of values.

To see this, for \(p=G_0,K_0\) take
\[
 C_p(X,Z)=\frac{p(Z)D_5(X)-p(X)D_5(Z)}{Z-X}.
\]
Use the fixed quartic Sylvester matrix (also at specializations
where a leading coefficient vanishes). Its resultant has degree at most 32
in \(X\). It is divisible by \(D_5(X)^4\): replacing the second
quartic by \(G_0(X)C_{K_0}-K_0(X)C_{G_0}\) introduces \(D_5(X)\)
in every coefficient, while scaling the resultant by \(G_0(X)^4\).
Here \(G_0,D_5\) are coprime modulo 29 with both degrees
preserved, and the leader of \(D_5\) is a 29-adic unit. The integral quotient
has degree 12 and is squarefree modulo 29, hence squarefree.
At any of three proposed labels the Sylvester matrix would lose at
least two dimensions by the other two common roots, so the resultant
would have at least a double zero there. This gives the third property.
All these reductions concern only the scalar coefficients; no
earlier physical clock needs to be integral at this place.

**Finish at the original prefix.** The [forward rank lemma](PREFIX-CUT.md)
gives a grade-four input \(H\) zero through 7 in either sixth/seventh
chronology. Use its scalar normalization \(x=X/\tau\).

* If the eighth/ninth clocks differ, \(NH\) is a genuine
  grade-five input zero through 9. With distinct sixth/seventh
  clocks its scalar model begins at degree three. It cannot lie
  on the line of \(J_0\), which begins at degree two. With paired
  sixth/seventh clocks its scalar model has derivative zero at
  \(1,2\), which violates the second test after rescaling.
* If the eighth/ninth clocks agree and sixth/seventh differ,
  \((Z-x_8I)H\) is a genuine grade-five input zero through 9.
  Its model \((x-x_8)x^2(x-2)^2\) has a repeated nonzero root.
  This violates the first test after rescaling.
* If both pairs agree, \(H_8=0\) would again make \(NH\) zero
  through 9 and give the derivative contradiction. So \(H_8\ne0\).
  The three complete pairs at \(2,x_6,x_8\) then have distinct
  nonzero clocks. Each has \(D_5(\tau x)\ne0\).
  For any grade-five input zero through 9, with scalar model
  \(P_0\) in the original clock, write its genuine reads on these
  pairs as \(P_0(\tau x)+V q_2(x)+\ell w\).
  Subtract the peer reads using the affine marker of §4.
  At each of the three labels this leaves
  \(P_0(\tau x)+\ell D_5(\tau x)/\nu=0\).
  Apply this to \(g,k\) to violate the third test.

This excludes the bridge. The same proof covers a third pair
at 11/12 **if \(S_{12}=0\)**: it uses the same three-contrast
census and support through 11, with the second peer now at 12.
It does not exclude an actual 11/12 pair with \(S_{12}\ne0\)
or the consecutive 13/14 pair considered alone.

**Dependency and grade audit.** The starting assumptions are
exactly the genuine coupled radial chart of §4, with either
literal-origin status and both pairs of §7; no assumptions from
the regular Cramer-profile §§2–3 of the archived proof are used.
The [radial pole census](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md#2-exact-common-denominator-from-the-physical-pole-budgets)
provides activity and the multiplicity cap;
the [cubic core](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md)
provides the two products \(Bv=h p_1(C),h\operatorname{diag}(v)\in W\), the actual first-five reads,
and the pure flags. Use the canceled original marker of §4
at a possible silent numerical origin; no division by a clock
value there is allowed. The
[terminal model](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade)
is used both for \(E_5\oplus\mathbb R e_{19}\) and for its
nonzero scalar derivative at zero.

The row \(S\) is of the form \(bp_4(C)+h s_2(C)\), so it has
the stated scalar pairing on \(E_7\) at cost \(4+7=11\).
The commutator is a pure output there. Its primitive residuals
\(SA-b(J^*p_4)(C)\), \(SA^2-b((J^*)^2p_4)(C)\) cost
\(5+6=6+5=11\); the latter is terminal-zero. In the forward
support counts the \(hP_3\) and \(h\operatorname{diag}(v)\)
tests on \(E_6\) cost \(2+3+6=11\); the \(hP_4\) and
\(bP_6\) tests on \(E_5\) cost \(2+4+5=6+5=11\).
The product with the genuine terminal axis costs \(5+6=11\).
The only integrations used on the pulled-back input are the
paid derivative pairing at \(6+5=5+6=11\) and its degree-at-most-
five specializations. The separate forward rank lemma uses
genuine grades at most six. The exact replay checks the rational
identities and finite-field arithmetic; this is not a native
Lean certificate or an improvement to the real 19–20 bound.
