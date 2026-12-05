# Nonterminal C(2) rank (13,15,19): seventeen-live rational profiles and the early paired-core chronology

**Scope.** Let an original real ordinary order-fourteen 20-stage lower triangular tableau have \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\), and suppose \(C(2)\) holds. Grades are tree order minus one. Use the actual second reflected defect \(d\), genuine spaces \(E_j,F_j,M_j=\operatorname{Ann}E_{13-j}\), and literal joint-zero coordinate space \(K\) (axes at \(b_i=d_i=0\)). A dirty row has \(d_i\ne0\), and a weighted clean row has \(d_i=0,b_i\ne0\). The [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md) pays the original \(D_1=0\), \(M_j=d\mathcal P_{j-2}(C)\) through \(j=6\), \(e_8=16,e_9=17,e_{10}=18\), \(f_6=6\), and \(F_3\subset K\). The literal first row is zero at clock zero by \(C(2)\); all pure vectors vanish there. Hence \(f_7=7\) and the scalar/pure grade-seven split is direct, as in the [exact-pair reduction](../dirk14-width-twenty-nonterminal-zero-eight-c2-exact-pairs/README.md).

We obtain three new restrictions.

* With live numerical \(d\)-pools there are at most seventeen distinct dirty clocks. At seventeen, exactly three literal ghosts and seventeen singleton dirties occur, with no weighted clean, \(f_4=2,f_5=4\), and genuine rational profiles below. The degree-at-most-four denominator of the rational head cannot be shortened by cancellation, and its numerator is an anchored degree-seven or degree-eight orthogonal mesh.
* In the eight-zero-pool exact-pair chart, no completed dirty numerical pair, including the origin pair, can occur before the fourth distinct nonzero exterior clock appears. At most one proper pair completes before the fifth debut, at most two before the sixth. If the fourth proper debut is implicit, the fifth is explicit, and at most one completed pair **including the origin** can precede the fifth.
* In the silent \(f_5=3\) exact-pair alternative all four literal ghosts precede the second proper exterior debut, at least three precede the first. In the seventeen-live alternative all three ghosts precede the second proper exterior debut.

These are structural restrictions, not exclusions of the complete seventeen-live or eight-zero-pool charts. The one-triple zero-eight case transfers to the exact-pair chart by the [earlier causal shear](../dirk14-width-twenty-nonterminal-zero-eight-c2-triple-shear/README.md); no new shear or projected-order assertion is used here.

## 1. The high-label live count

Write \(n\) for the number of distinct actual dirty numerical labels, \(k=\dim K\), and \(m\) for the physical weighted clean count. Then \(n+k+m\le20\). The genuine cubic defect
\[
                       g=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3
\]
is nonzero: at the first nonzero clock, prior clocks are zero, \(C(2)\) makes the diagonal \(c_i/2\), hence \(g_i=c_i^3/6\ne0\). A nonzero clock exists from ordinary quadrature. Thus \(f_3\ge1,k\ge1\), and strict pure growth gives \(f_4\ge2\). At \(n\ge17\) at most two weighted clean labels exist. The joint quartic and fifth-direction gates of §4 of the cyclic ingress give \(F_4\subset K\) and \(f_5\le k+1\).

If \(k\le1\) this is impossible. If \(k=2\), \(F_4=K\) is invariant, so the outgoing two-detector cut of the [ghost restrictions](../dirk14-width-twenty-nonterminal-live-ghost-rank-restrictions/README.md) gives \(f_5\ge4>k+1\). Thus \(k\ge3\), excluding \(n\ge18\).

At \(n=17\) we must have \(k=3,m=0\), exactly one dirty row per numerical label. If \(f_4=3\), invariant \(F_4=K\) similarly forces \(f_5\ge5>k+1\). Hence \(f_4=2\). The actual fifth signed map
\[
        \Gamma:F_5\longrightarrow M_7/(d\mathcal P_5(C)),
                    \qquad\Gamma(f)=[d\odot f]
\]
has one-dimensional target. If it is zero, the no-clean square gate gives \(F_5\subset K\) and strict growth forces \(F_5=K\) of rank three. Choose the first two distinct nonzero exterior clocks \(a,t\) and scalar inputs \(X(X-a)(X-t)q(X)\) with \(\deg q\le1\). Their exterior prefix vanishes; the actual \(A\)-outputs at those two witnesses are their primitive evaluations because the scalar error lies in \(F_5=K\). This primitive map has rank two by three distinct double roots at \(0,a,t\) in degree at most five. But the actual \(A|_K\) exterior map kills rank-two \(F_4\) inside rank-three \(K\), since \(AF_4\subset F_5\), so has rank at most one. The two exterior clocks exist by ordinary scalar moments, since all weights on \(K\) are zero.

Therefore \(\Gamma\ne0\). If \(f_5=3\), the unit outgoing advance from \(F_4\) makes \(F_4\) noninvariant and \(F_5=F_4+CF_4\subset K\), also impossible. Thus \(f_5=4\), and \(\ker\Gamma=K\) by the no-clean square gate. For a genuine moving fifth vector \(w\),
\[
              F_5=K+\mathbb Rw,\qquad
              M_7=d\mathcal P_5(C)+\mathbb R(d\odot w).
\tag{1}
\]
In particular the literal first zero row cannot lie in \(K\), so is among the seventeen physical dirties.

## 2. A rational head with exactly the full defect denominator

Every clock-invariant part of \(F_6\) lies in \(K\): localize on a clock. There is at most one dirty row at that clock; \(d\) annihilates \(F_6\), so its dirty value is zero even with ghosts at the same clock. There are no weighted cleans. Hence \(K\) is the maximal invariant component. The actual \(F_6\) has rank six, \(F_7\) rank seven, and \(F_6\) is noninvariant. Its three-dimensional complement to \(K\) has one clock exit. Compress the symmetric diagonal \(C\) to this orthogonal complement. The exit functional and its first two iterates under the compression are independent: their common nullspace would otherwise be invariant for the compression, have zero exit, and give a further invariant subspace of \(F_6\). A vector killed by the first two exit rows but not the third generates the three-power chain by successive clock applications. Clear its literal ghost values. We obtain an actual head \(h\) and
\[
       F_6=K+h\mathcal P_2(C),\quad F_7=K+h\mathcal P_3(C),
                  \quad w|_{\rm ext}=h R(C)|_{\rm ext},\quad\deg R\le1 .
\tag{2}
\]
For the last bound, \(w\in F_6\) initially gives degree at most two; \(Cw\in F_6\) and the four independent powers in \(F_7/K\) imply at least four distinct dirty head-live labels, so comparison of multipliers of degree at most three kills the quadratic coefficient. The polynomial \(R\ne0\).

Let \(V(X)\coloneqq\prod_{i\ {\rm dirty}}(X-c_i)\) and \(\mu_i\coloneqq1/V'(c_i)\). The barycentric identity
\[
 \sum_i\mu_i Q(c_i)=0\quad(\deg Q\le15),\qquad
 \sum_i\mu_i Q(c_i)=\operatorname{lc}(Q)\quad(\deg Q=16)
\tag{3}
\]
is the leading coefficient of ordinary degree-sixteen interpolation. In particular the nullspace of moments through \(r\), \(0\le r\le15\), is exactly the vectors \(\mu_iP(c_i)\) with \(\deg P\le15-r\), by Vandermonde and dimension.

The actual \(d\) annihilates scalar powers through degree eleven; \(d\odot h\) annihilates scalar powers through degree seven by multiplying \(h,Ch,C^2h\in F_6\) by scalar polynomials through degree five and using \(d\in M_2\). Therefore
\[
               d_i=\mu_iD(c_i),\quad d_i h_i=\mu_iH(c_i),
                       \qquad\deg D\le4,\ \deg H\le8 .
\tag{4}
\]
All actual \(D(c_i)\ne0\).

**There is no cancellation in this fraction.** Reduce \(H/D=H_0/D_0\) and put \(m_0=\max(\deg H_0,4+\deg D_0)\le8\). If \(m_0\le7\), \(H_0(\mathbf c)\) differs from \(hD_0(C)\) only on \(K\), hence belongs to \(F_7\) by (2) and has scalar degree at most seven. This contradicts the direct scalar/pure seventh split: its scalar evaluation is nonzero on the seventeen distinct dirty labels. Hence \(m_0=8\).

For \(j=7,\ldots,11\), clock advances give \(E_j|_{\rm ext}\supset\mathcal P_j(\mathbf c)|_{\rm ext}+h\mathcal P_{j-4}(C)|_{\rm ext}\). Multiplication by \(D_0(C)\) gives the evaluations of \(D_0\mathcal P_j+H_0\mathcal P_{j-4}\subset\mathcal P_{j+4}\). The polynomial summands intersect in \(D_0H_0\mathcal P_{j-8}\) (zero at \(j=7\)), by coprimality and \(m_0=8\). Hence their sum has dimension \(j+5\) and equals the whole \(\mathcal P_{j+4}\). Its evaluations are injective since \(j+4\le15<17\). The actual exterior rank is \(e_j-3=j+5\), since literal \(K\subset E_j\). Thus
\[
                      E_j|_{\rm ext}
                       =\mathcal P_{j+4}(\mathbf c)/D_0(\mathbf c),
                                  \qquad7\le j\le11 .
\tag{5}
\]
The quotient here is pointwise division by nonzero values.

Write \(D=D_0B\). The genuine \(d\) annihilates the whole \(E_{11}\); (4) and (5) yield \(\sum_i\mu_i B(c_i)p(c_i)=0\) for every \(\deg p\le15\). If \(B\) is nonconstant, use \(p=X^{16-\deg B}\), whose degree is at most fifteen, and (3) gives the nonzero leading coefficient of \(B\). Contradiction. Thus
\[
     \gcd(H,D)=1,\qquad E_j|_{\rm ext}=\mathcal P_{j+4}(\mathbf c)/D(\mathbf c)
                                  \quad(7\le j\le11).
\tag{6}
\]

## 3. Anchored numerator and a polynomial identity for the entire hull

The true \(b\odot h,b\odot C^2h\in M_6=d\mathcal P_4(C)\). Comparing their polynomial coefficients on all seventeen dirty labels gives \(b\odot h=dQ(C)\) with \(\deg Q\le2\). By (4),
\[
                               b_i H(c_i)=\mu_iD(c_i)^2Q(c_i).
\tag{7}
\]
The literal first row is dirty at origin and every pure vector vanishes there, so \(H(0)=0\) and \(D(0)\ne0\). For \(\deg p\le5\), exact ordinary quadrature and (7) give
\[
                    \int_0^1 H(x)p(x)\,dx
                        =\sum_i\mu_i D(c_i)^2Q(c_i)p(c_i)=0 ,
\]
by (3), since the polynomial on the right has degree at most fifteen. Thus \(\deg H\ge7\): if at most six, test by \(H/x\) and obtain the positive weighted square integral. Hence \(H\) is an anchored degree-seven or degree-eight mesh orthogonal to \(\mathcal P_5\). In degree seven it is a multiple of \(XJ_6^{[x]}\); in degree eight it is \(\lambda X(J_7^{[x]}+tJ_6^{[x]})\) with \(\lambda\ne0\), using the usual monic orthogonal polynomials for \(x\,dx\). This follows by removing the paid anchor and using the positive Gram.

If \(\deg H=7\), \(m_0=8\) requires \(\deg D=4\). Also \(\deg Q=2\) is necessary: ordinary exact quadrature on \(H^2/X\) is within degree thirteen, and (7) makes its strictly positive integral equal the barycentric moment of \(D^2Q(H/X)\). If \(Q\) is zero or of degree at most one, that polynomial has degree at most fifteen and its moment vanishes.

The genuine \(w\in F_5\) and \(h,Ch,C^2h\in F_6\) give products annihilated by \(d\in M_2\) at total grade eleven. In exterior coordinates
\[
         \sum_i\mu_i c_i^k\,\frac{H(c_i)^2 R(c_i)}{D(c_i)}=0,\quad k=0,1,2 .
\]
The criterion following (3) supplies \(G\) of degree at most thirteen taking the values \(H(c_i)^2R(c_i)/D(c_i)\) at every dirty label. Thus
\[
                              H^2R-DG=\kappa V
\tag{8}
\]
as polynomials: all seventeen distinct labels are roots of the left side, whose degree is at most seventeen. The constant \(\kappa\ne0\). Otherwise coprimality of \(H,D\) implies \(D\mid R\), impossible for \(\deg D\ge2\) as \(R\ne0,\deg R\le1\). When \(\deg D\le1\), \(m_0=8\) forces \(\deg H=8\), and the degree of \(H^2R\) is at least sixteen while that of \(DG\) is at most fourteen. This too is impossible. Since \(D(c_i)\ne0\), \(\gcd(D,V)=1\), and (8) also forces \(\gcd(D,R)=1\). For \(\deg D\le3\), \(\deg H=8\); constant \(R\) would make both terms on the left of (8) degree at most sixteen. Thus \(R\) must then be nonconstant.

Equations (6)--(8) are exact necessary restrictions on the rational-head chart. No positivity of individual weights or locations of the unknown clocks has been used.

## 4. Initial literal masks in the seventeen-live and silent exact-pair charts

A useful prefix fact follows from the original \(C(2)\): the restriction of \(F_4\) through the first two distinct nonzero **physical** clocks has rank at least two. Let \(r\) be the first proper clock, \(t\ne0,r\) the next distinct proper clock's first appearance. At earlier \(r\)-rows \(C(2)\) gives total tap into \(r\)-rows (including the diagonal) equal to \(r/2\), so \(g_i=r^3/6\); at earlier zero rows \(C(2)\) gives total such tap zero, hence \(g_i=0\). All of \(g,Cg,Ag\) are in \(F_4\). If the prefix through \(t\) had rank one, \(Cg=r g\) there would force \(g_t=0\), and \(Ag\) proportional to \(g\) would force \((Ag)_t=0\). Since all earlier \(r\)-rows have equal nonzero \(g\), and all earlier zero rows and the new pivot have zero \(g\), the total tap into \(r\)-rows must vanish. The \(C(2)\) condition at \(t\) would then make its diagonal \(t/2\), hence \(g_t=t^3/6\ne0\), contradiction.

In both charts \(F_4\subset K,f_4=2\). The prefix through the first proper exterior debut \(a\) must already contain two distinct nonzero physical clocks: otherwise the same calculation would give \(g_a=a^3/6\ne0\), contradicting exterior pure silence. Thus the rank-two restriction of \(F_4\) already occurs on literal ghosts strictly before \(a\).

Let \(a,t\) now denote the first two proper **exterior** debuts. For the actual rows into \(K\), \(B=A|_{{\rm ext},K}\), consider inputs \(X(X-a)(X-t)\mathcal P_1\). Their two primitive evaluations at \(a,t\) have rank two by the double-root argument. Their exterior numerical values vanish throughout those witnesses' prefixes, including repeats, so the actual \(A\)-outputs there equal the two-row \(B\)-map on the scalar values at the literal masks.

In the silent exact-pair \(f_5=3\) chart, \(F_5\subset K\) and \(K\) has four axes by the exact-pair theorem. The two outputs are exactly the independent primitives, and \(B\) kills \(F_4\) since \(AF_4\subset F_5\). Its rank is at most \(4-2=2\); the first two proper rows already attain two. Their taps are supported on literal ghosts strictly before the second debut, with rank-two \(F_4\)-restriction there. Thus at least four ghosts precede the second debut, accounting for all four. At the first exterior debut \(a\), the input \(X(X-a)\) gives nonzero primitive \(-a^3/6\); that mask row is nonzero while annihilating the rank-two prefix \(F_4\). At least three ghosts precede the first.

In the seventeen-live chart, the two-row calculation has errors in the one-dimensional exterior line of the actual \(w\in F_5\). Modulo the restriction of that line, the two primitive outputs have rank at least one. The two-row \(B\)-map modulo this line kills \(F_4\) because \(AF_4\subset F_5=K+\mathbb Rw\); its earlier ghost prefix already has rank-two \(F_4\)-restriction. Hence at least three ghosts precede the second exterior debut, which accounts for all three.

## 5. Exact-pair scalar rows and the fourth/fifth causal cut

In either residual fifth-rank exact-pair alternative, the earlier theorem pays
\[
 F_6=K+w\mathcal P_1(C),\quad F_7=K+w\mathcal P_2(C),\quad
                       \dim(F_5\cap K)=3 .
\]
All eight dirty numerical labels have exactly two actual rows, with unequal head values on each pair. The first actual zero row is outside \(K\), and its head is zero. Let \(T\) be the principal lower triangular exterior array deleting the four literal masks, clear \(w\) on \(K\) at grade six, and set \(Jp(X)=\int_0^X p(x)\,dx\). The genuine scalar error for degrees at most six and the omitted \(K\)-input's actual image both lie in \(F_7\), since \(K\subset F_6\). Therefore
\[
                      Tp-Jp\in w\mathcal P_2,\qquad \deg p\le6 .
\tag{9}
\]
Also \(Tw,T(Cw)\in w\mathcal P_2\) by genuine advances.

Let \(a,t,u\) be the first three distinct proper exterior debuts in physical chronology. The inputs \(p=X(X-a)(X-t)(X-u)q\), \(\deg q\le2\), vanish throughout the exterior prefix **strictly before the fourth proper debut**, including any repeats there. Their three primitive evaluations have rank three by four distinct double roots at \(0,a,t,u\) in degree at most seven. Equation (9) puts them in the quadratic head band. In particular the three actual witness heads are nonzero. Any completed pair in this prefix, including the origin pair, would have zero \(T\)-output at both rows and equal primitive values at their label. Its unequal heads would force the quadratic multiplier in (9) to vanish there for every input, reducing the rank on those first three witnesses to at most two. Contradiction. Thus no pair completes before the fourth proper debut.

For any actual dirty pair at label \(\xi\), with indices \(i,j\), define
\[
             \Lambda_\xi\coloneqq\frac{w_j\mathbf e_i^{\mathsf T}
                                 -w_i\mathbf e_j^{\mathsf T}}{w_j-w_i}.
\]
Only the nonzero head difference is divided by. The functional evaluates scalar inputs at \(\xi\) and kills the head band. Equation (9) gives
\[
                            \Lambda_\xi T p=Jp(\xi)\qquad(\deg p\le6).
\tag{10}
\]
By triangularity its two literal rows see only inputs through the later physical member. No reordered method is asserted.

If two nonzero pairs complete before the fifth proper debut, use \(p=XV_4\) where \(V_4\) is the hull of the first four proper labels. Both \(p,Xp\) vanish throughout the prefix before the fifth. Equation (10) gives \(Jp=J[Xp]=0\) at both completed proper labels. Then \(J^2p=XJp-J[Xp]\), of degree seven, has triple roots at both (its successive derivatives are \(Jp,p\)), and at least a double root at zero. Impossible. Thus at most one proper pair completes there. If three nonzero pairs complete before the sixth, use \(p=XV_5\): \(Jp\) has a double root at each completed proper label and zero, again impossible for degree seven. Thus at most two proper pairs complete before the sixth.

The missing literal direction defines a scalar cut: take a covector on \(K\) with kernel \(F_5\cap K\), and let \(\lambda(p)\) be its value on the scalar input placed just on the masks. When \(\deg p\le5\) and \(\lambda(p)=0\), the omission is genuinely in \(F_5\), so
\[
                            Tp-Jp\in w\mathcal P_1 .
\tag{11}
\]
Expanding \(CT-TC-T^2\) on such inputs by (9), (11), and the true \(Tw,T(Cw)\) advances puts its image in \(w\mathcal P_2\); scalar terms cancel by \(XJ-JX=J^2\). Only the first application needs (11).

Let \(v\) be the fourth proper exterior debut. If its actual diagonal is nonzero, consider the cut in the two-dimensional space \(X V_3\mathcal P_1\), where \(V_3=(X-a)(X-t)(X-u)\). Every cut input vanishes strictly before the fourth debut. Its commutator vanishes at the three earlier live heads, so its quadratic multiplier is zero. Its actual value at the fourth pivot is minus the square of the diagonal times the input there. Thus every cut input vanishes at \(v\). The cut on this two-dimensional space is nonzero and proportional to evaluation at \(v\); in particular \(p_4=XV_4=X(X-v)V_3\) belongs to the cut. Its commutator is again zero on the whole exterior array by the same three witnesses. This input first pivots at the fifth proper debut and is nonzero there, so the fifth actual diagonal is zero.

In this implicit-fourth case \(p_4\) vanishes throughout the prefix before the fifth debut. Its primitive on that prefix lies in the affine band by (11). Any completed pair there, including the origin, forces the affine multiplier to vanish at that label by unequal heads. Two completed labels would make it zero identically. The primitive would then be zero at the four proper distinct debuts and zero, with derivative \(p_4\) zero at each, impossible for degree six. This proves the stronger completed-pair limit in the implicit-fourth chart. The explicit-fourth chart and later chronology after the forced fifth pivot remain open.

## Replay

The shared verifier pins the prior rank, cubic silence and exact-pair theorems. The small exact replay checks the barycentric and degree/intersection calculations, detector dimensions and root multiplicities, and combined-row/commutator coefficient identities. These deductions are not a new end-to-end native Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
