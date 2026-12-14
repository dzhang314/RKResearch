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
