# Complete exclusion of four distinct clean labels in the nonterminal fourteen-live chart

**Scoped theorem.** Consider an original real ordinary order-fourteen lower triangular width-20 tableau with \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\), \(C(2)\) failing. Suppose there are exactly two literal joint ghosts, exactly four weighted clean rows at distinct labels, and fourteen actual dirty rows at distinct labels, where dirties are the support of the original reflected quadratic defect \(d\). This configuration is impossible, for either seventh pure allocation \(f_7=7\) or \(8\).

This eliminates the first of three surviving physical fourteen-live-label charts of the [ghost rank restrictions](../dirk14-width-twenty-nonterminal-live-ghost-rank-restrictions/README.md). It does not eliminate the three-clean or six-ghost charts or the entire width-20 problem.

The key is an actual rank-one forward cubic projection, which forces an early exterior origin and therefore a scalar endpoint anchor without assuming \(C(2)\) or an original literal zero row. The single-exit case then uses the previously proved parameter-free moving-Jacobi, fixed Radau and Lobatto norm gates.

## 1. The only fourth direction and an earned exterior endpoint

Use the original pure and ordinary spaces \(F_j,E_j\) and reflected annihilators \(M_j=\operatorname{Ann}E_{13-j}\). The [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md) supplies \(f_3=2,f_6=6\), actual \(M_j=d\mathcal P_{j-2}(C)\) for \(2\le j\le6\), the six-dimensional cyclic part \(d\mathcal P_5(C)\subset M_7\) of codimension one, and the joint cubic silence. Hence the two literal joint-zero axes \(K=F_3\).

For each \(v\in F_4\) the genuine signed products give polynomials \(P,Q\) with
\[
     d\odot v=dP(C),\quad b\odot v=dQ(C),
     \qquad \deg P\le4,\quad \deg Q\le2.
\]
The induced signed contrast \(b\odot P(C)-d\odot Q(C)\) is supported on the four weighted cleans. The inherited at-most-three-clean quartic gate says a nonzero such contrast must use all four distinct clean labels. Moreover it is zero exactly for \(v\in K\): if zero, test against \(P\) to force \(P=0\) by the true ordinary square and signed moments; then the two pointwise products are zero. Thus the contrast map has rank at most one, since any two independent contrasts would have a nonzero linear combination vanishing at one clean row. As \(f_4\ge3\) by strict growth, \(F_4=K+\mathbb R w\), with \(w\) cleared on \(K\), and its dirty profile \(P_4\ne0\) and signed ordinary numerator \(Q_2\) satisfy
\[
       w_i=P_4(c_i)\ (d_i\ne0),\quad
       b\odot w=dQ_2(C),\quad
       P_4(c_i)\ne0\ (b_i\ne0,d_i=0).
\tag{1}
\]
All weighted clean values of \(F_6\) vanish because \(b\odot F_6\subset M_6=d\mathcal P_4\).

Take the actual principal exterior array \(T\), deleting just the two literal mask coordinates \(K=F_3\), and for scalar polynomials write \(Jp(x)=\int_0^x p\). For all \(\deg p\le3\), the true scalar discrepancy and the correction from the omitted literal mask inputs belong to \(F_4\), since \(AK\subset F_4\). Therefore
\[
                          Tp-Jp\in\mathbb R w
                         \quad\hbox{on exterior coordinates}.
\tag{1a}
\]
The exterior quadrature has at least two distinct nonzero labels by positive ordinary square tests (all weights on \(K\) are zero). Let \(a,t\) be their first two distinct nonzero labels in actual exterior chronology, with hull \(V_2=(X-a)(X-t)\). If no exterior origin occurs through the second witness, the space of inputs \(V_2\mathcal P_1\) vanishes throughout that exterior prefix. Its two primitive evaluations at \(a,t\) have rank two: a kernel primitive of degree at most four would have a root at zero and double roots at \(a,t\), impossible. By (1a) their rank is at most one. Thus an exterior origin necessarily precedes the second proper witness.

Use the anchored cubic \(p=XV_2\). Its actual inputs and \(T\)-outputs vanish throughout that prefix, including every origin. Its two primitive values at \(a,t\) cannot both vanish (that would give three distinct double roots in degree at most four). Hence (1a) is a nonzero multiple of the whole exterior head \(w\). In particular \(w_i=0\) at every exterior origin in this prefix, without any pair-distinctness assumption on the exterior clocks.

Take the first such origin. If it is dirty, then \(P_4(0)=0\) by (1), and the nonzero clean contrasts in (1) exclude any weighted clean at clock zero. If it is a weighted clean, then there is a clean clock zero; there is at most one distinct nonzero exterior label strictly before the origin, so this zero clean is one of the first two actual clean rows (the four clean labels are distinct). These two alternatives exhaust exterior physical rows. Writing \(S_4\) for the monic hull of the four clean labels, we have proved
\[
                    (S_4 P_4)(0)=0,
       \qquad \text{any weighted clean at zero is among the first two actual cleans.}
\tag{1b}
\]
This is an earned endpoint and chronology statement, not a claim that the first original tableau row is zero.

## 2. The two-clock-exit allocation would make all four clean labels Gauss

Let \(G=F_6+CF_6\), whose dimension is seven or eight, since the genuine \(F_6\) is noninvariant and \(G\subset F_7\), \(f_7\le8\). If \(\dim G=8\), then necessarily \(f_7=8\), \(\delta=1\), and \(G=F_7\). All \(F_7\) values vanish at weighted cleans because \(F_6\) does. The actual scalar loss \(L_7(\mathbf c)\in F_7\) forces all four clean labels to be Gauss roots, all nonzero.

Let \(v=P_4(\mathbf c)-w-k\), where \(k\in K\) clears its actual two mask values. This is a genuine grade-four numerical input with scalar profile \(P_4\), supported on the four actual clean rows and nonzero at all of them by (1). In actual forward chronological order, let \(a',t'\) be the first two clean labels, both nonzero by the Gauss conclusion. The usual two-pivot quartic argument applies to this actual clean input. The commutator \(CA-AC-A^2\) sends a grade-\(j\) scalar-plus-pure input into \(F_{j+2}\) by the scalar identity \(xJ-Jx=J^2\). At the first pivot on \(v\), its coefficient is literally \(-a_{ii}^2 v_i\), since all strict earlier inputs vanish. It is zero there by the grade-six pure silence on cleans, so this actual diagonal is zero. The primitive tests on \(C^k v,\ k=0,1,2\), then give
\[
                           \int_0^{a'} x^k P_4(x)\,dx=0
                                     \quad(k=0,1,2),
\]
using genuine errors in \(F_5,F_6,F_7\). At the second actual clean pivot of \((C-a'I)v\), its grade-seven commutator similarly refunds that diagonal, and degree-six/seven primitive errors give
\[
                    \int_0^{t'} x^k(x-a')P_4(x)\,dx=0
                                      \quad(k=0,1).
\]
Rescale by \(a'\). The [universal quartic two-pivot determinant](../dirk14-width-nineteen-nonc2-joint-quartic-silent/README.md#3-the-universal-two-pivot-quartic-determinant) on the two remaining shifted Legendre coefficients is
\[
                         \frac{T^4(T-1)^6}{9}(10T^2-15T+6),
                   \quad T=t'/a'\notin\{0,1\}.
\]
It is nonzero for every real such \(T\) by strict positivity of the quadratic. Contradiction. Thus the case \(\dim G=8\) is impossible, leaving only the single-exit value seven, for either pure seventh rank.

## 3. One exit, its actual scalar polynomial, and complementary clean roots

Let \(U\) be the maximal \(C\)-invariant subspace of \(F_6\), which contains \(K\). A same-clock local vector of \(U\) has \(b\)-product in \(d\mathcal P_4\); at the fourteen distinct dirty labels, all but at most one force the representing polynomial zero. Thus it vanishes at every nonzero ordinary weight. It also vanishes on every dirty coordinate, since each dirty label has exactly one actual dirty row and \(d\) annihilates \(F_6\); clock localization tests its \(d\)-pairing at just that label. This holds even at a label shared with a weighted clean or literal ghost. Consequently \(U=K\).

The remaining actual dimension-six \(F_6\) has just one clock exit. Therefore its four-dimensional complement to \(K\) is generated by a four-power cyclic chain:
\[
                     F_6=K+h\mathcal P_3(C),\qquad
                     G=K+h\mathcal P_4(C).
\tag{2}
\]
For completeness, compress the symmetric diagonal \(C\) to the orthogonal complement of \(K\) in \(F_6\), of dimension four. Let \(B\) denote this symmetric compression and \(\ell\) its rank-one exit functional. The independent rows \(\ell,\ell B,\ell B^2,\ell B^3\) span its dual: otherwise the common kernel of all powers is invariant under \(B\), has zero exit, and would be a nonzero \(C\)-invariant complement inside \(F_6\), contradicting \(U=K\). Choose \(h\) killed by the first three rows but not the fourth. Then \(C^j h=B^j h\) for \(j\le3\), and these four vectors are independent by their successive exit moments. They span the complement. This is the usual single-exit compression of the earlier [localized pure-core proof](../dirk14-width-nineteen-nonfull-localized-pure-core/README.md), stated here without the older width or endpoint assumptions.

The \(h\) in (2) is cleared on \(K\). The actual \(w\in F_4\) from (1) has the form \(w=hR(C)\), with \(\deg R\le1\): initially \(\deg R\le3\), and \(C^2w\in F_6\) forces degree at most one. The polynomial comparison is valid because \(h\) is nonzero on at least ten distinct dirty labels: \(w=P_4\) there and a nonzero quartic-at-most has at most four roots among fourteen distinct labels. Consequently its head powers through degree five are independent, and the actual grade-eight subspace
\[
                     Z_8=G+CG=K+h\mathcal P_5(C)
\]
has rank eight. Here \(G\subset F_7\), hence \(Z_8\subset F_8\) in both pure seventh allocations; neither \(G=F_7\) nor any formula for its additional pure line is assumed. Also \(b\odot h=dQ_1(C)\) with \(\deg Q_1\le1\), because both \(b\odot h\) and \(b\odot C^3h\) are in \(d\mathcal P_4\); comparing their representing polynomials at all fourteen dirty labels removes the highest three coefficients.

The original ordinary dimension \(e_8=16\) follows from the four single gains between \(e_7=15\) and \(e_{11}=19\). Since \(\mathcal P_8(\mathbf c)\) has rank nine and \(Z_8\subset E_8\) rank eight, there is a nonzero scalar polynomial \(S\), \(\deg S\le8\), with \(S(\mathbf c)\in Z_8\). Its evaluation is genuinely nonzero (at least fourteen distinct labels). The pure grade-eight moment pairing gives
\[
                             \int_0^1 S(x)q(x)\,dx=0
                                         \quad(\deg q\le5).
\]
The genuine pure \(Z_8\) vanishes at every clean row by (2), so \(S\) has all four distinct clean labels as roots, whether or not any of them is zero. Write \(S=S_4 B_0\), with \(S_4\) the monic hull of those four labels and \(\deg B_0\le4\). In its actual head representation off \(K\), \(S(\mathbf c)=h Q_5(C)\), \(\deg Q_5\le5\). On the fourteen dirty labels the relations \(w=hR=P_4\) give
\[
                         S R=P_4 Q_5
\]
as a polynomial identity (degrees at most nine). At each of the four clean labels, \(P_4\ne0\) and \(S=0\), so \(Q_5=S_4 L\) for a nonzero polynomial \(L\) of degree at most one. Hence
\[
                             B_0 R=P_4 L .
\tag{3}
\]

The following elementary factor alternatives show that \(B_0\) is proportional to \(P_4\). If \(L\) is constant, \(h=B_0/L\) at all dirty labels: this follows from \(hR=P_4\) wherever \(R\ne0\), and from \(hQ_5=S\) at a root of \(R\), since there \(P_4=0\) excludes a clean label and \(S_4 L\ne0\). If \(\deg B_0\le3\), the induced contrast \(b(B_0/L)-dQ_1\) is clean-supported and killed by the genuine universal cubic gate in §3 of the cyclic ingress (its scalar and marked degree caps are three and one). Thus \(h\) would be jointly silent and in \(K\), impossible. So \(\deg B_0=4\), and (3) forces \(R\) constant, giving the stated proportionality.

If \(L\) is affine nonconstant and divides \(R\), proportionality follows directly from (3). Otherwise \(L\mid B_0\); write \(B_0=L B_1\), \(\deg B_1\le3\), and \(P_4=B_1 R\). Again \(h=B_1\) at every dirty label, including any root of \(R\) by the \(hQ_5=S\) identity (such a root is neither clean nor a root of \(L\)). This is the same impossible universal cubic contrast, since \(b\odot h=dQ_1\). All scalar comparisons include dirty labels with zero ordinary weights, and no division by an unevaluated pole is performed.

Thus, up to nonzero scale,
\[
                                S=S_4 P_4 .
\tag{4}
\]
By (1b) the factorization (4) proves \(S(0)=0\). Since \(S\) is orthogonal to \(\mathcal P_5\), its degree is at least seven: otherwise \(S/x\) would have degree at most five and pairing with it gives the positive \(x\)-weighted square integral. The only possible degrees are seven and eight. In degree seven the mesh is the fixed Radau hull \(xJ_6^{[x]}(x)\) for the weight \(x\,dx\); \(P_4\) is now a complementary cubic factor. In degree eight the mesh is \(x(J_7^{[x]}+\lambda J_6^{[x]})\) up to scale for one real \(\lambda\), and \(P_4\) is its complementary quartic. These facts follow directly by dividing by the anchor and using the positive orthogonal-polynomial Gram. They agree with the earlier fixed and moving meshes, with the anchor here paid by (1b).

## 4. The actual reflected pivots close both meshes

Let \(\theta=bP_4(C)-dQ_2(C)\) in the original forward coordinates and switch to true reversed transpose \(N\), reflected clock \(Y=I-C\). Write its scalar quartic-at-most as \(P(y)=P_4(1-y)\). The actual signed contrast is supported on all four distinct clean rows. Its first physical nonzero pivot in reverse cannot have \(y=1\), because (1b) excludes a last forward clean at zero (either there is no such clean or it is among the first two). The genuine grade-six commutator there refunds its diagonal (it belongs to \(M_6=d\mathcal P_4\)), and the grade-five and grade-six primitive errors give
\[
                                  JP(u)=J[yP](u)=0
\tag{5}
\]
at that actual pivot \(u\). This uses only the actual \(M_5,M_6\), not the unpaid assumption \(M_7=d\mathcal P_5\).

For the fixed degree-seven Radau mesh, \(u\ne0\) automatically (its only endpoint in reflected coordinates is \(1\)). The pinned all-140 fixed reflected Radau norm in §2 of the [earlier nonfull closure](../dirk14-width-nineteen-nonfull-closure/README.md#2-the-physical-reverse-pivots) excludes the first primitive zero in (5) at any omitted root for a complementary cubic.

For the moving degree-eight mesh with \(u\ne0,1\), its reflected hull is exactly \((y-1)(J_7^{[1-y]}+\lambda J_6^{[1-y]})\) up to scale. The actual quartic \(P\) of (4) is a divisor excluding \(u\) since (1) ensures nonzero value there. The pinned [degree-260 moving norm gate](../dirk14-width-nineteen-nonfull-moving-mesh-norm/README.md) excludes the simultaneous primitive zeros (5) for every such real pivot and arbitrary other root arrangement. No unknown real parameters are reduced modulo a prime.

Finally if the first reflected pivot has \(u=0\) (last forward clean at one), the moving hull has both anchors and is the fixed Lobatto polynomial \(y(y-1)J_6^{[y(1-y)]}(y)\) up to scale by its orthogonality. Let \(a\) be the next actual reflected clean pivot. It is neither zero nor one: the four clean clocks are distinct, the first reflected is zero, and if a forward zero clean exists, it was among the first two of the four, not the third. To skip the first reflected origin, use \(Y\theta\). Its input is zero through that first actual origin; the grade-seven commutator is zero at that row. The clean-origin refund of §2 of the cyclic ingress gives \(M_7\cap\{z:z_i=0\}=d\mathcal P_5(Y)\) at this actual weighted clean origin. Thus the commutator is in the cyclic part and vanishes at the first nonzero proper pivot of \(Y\theta\); its actual diagonal is zero. The genuine grade-six primitive error, already cyclic, forces \(J[yP](a)=0\). The pinned all-90 fixed Lobatto complementary-quartic norm of the earlier nonfull closure excludes exactly this at any interior omitted root, allowing other factors at the endpoint \(1\). All needed degree-seven refunds here use this actual chronological origin, not an artificial projected row.

This closes every degree-seven or degree-eight mesh supplied by §3. Hence the original four-clean singleton chart is impossible for both \(f_7=7\) and \(f_7=8\).

## Replay

No new large norm is copied or recomputed in this packet. The shared verifier pins the exact inherited mathematical determinant and norm endpoints. The small additional replay checks the new complement and intersection dimensions and grade budgets. The physical proof and its old norm transfers are mathematical, not a new end-to-end native Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
