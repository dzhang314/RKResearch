# Complete exclusion of fourteen live dirty labels in the nonterminal C(2) rank window

**Scoped theorem.** No real ordinary order-fourteen lower triangular width-twenty tableau in the original nonterminal rank window
\[
                b_s\ne0,\quad c_s\ne1,\qquad (e_6,e_7,e_{11})=(13,15,19)
\]
satisfying \(C(2)\) can have fourteen distinct numeric labels in the support of the true second reflected defect \(d\) with live numerical signed pools. We close the last one- and two-mask allocations. This does not exclude thirteen live labels, or a different rank tuple, or raise the unrestricted real stage lower bound.

## 1. The remaining slot counts and a universal signed contrast

Write \(K\) for the literal joint-zero coordinate space, of rank \(k\), and \(m\) for physical weighted cleans. Use the general [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md) and [fifteen-live census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md): \(k+m\le6\), \(k\ge1\) by the true nonzero jointly silent cubic, \(f_6=6,f_7=7\) with direct scalar/pure split in grade seven, and \(F_7=F_6+CF_6\). Every pure vector vanishes at the literal first zero row. All \(F_6,F_7\) vanish at weighted cleans. Their labels are pairwise distinct; a weighted clean at zero must literally be first. The maximal \(C\)-invariant part of \(F_6\) has rank at most four.

The [high-mask proof](../dirk14-fourteen-live-high-mask-complete/README.md) excludes \(k\ge5\); the [nonorigin four-mask proof](../dirk14-fourteen-live-four-mask-nonorigin-complete/README.md) and [first-ghost four-mask proof](../dirk14-fourteen-live-four-mask-first-ghost-complete/README.md) exclude \(k=4\). For \(k=3\) use the [low-mask census](../dirk14-fourteen-live-low-mask-invariant-reduction/README.md), [zero-clean completion](../dirk14-fourteen-live-three-mask-zero-clean-complete/README.md), and [three-clean completion](../dirk14-fourteen-live-three-mask-three-clean-complete/README.md). The low-mask census also excludes \(k\le2,m\le3\). Thus the only remaining allocations are
\[
                (k,m)=(1,4),\ (1,5),\ (2,4).
\tag{1}
\]

The reverse scalar/marked contrast gates of the cyclic ingress will be used directly on genuine vectors
\[
       \theta=bP(\mathbf c)-dQ(\mathbf c)
\]
supported only on weighted clean rows. The relevant facts are:
* if \(\deg P\le3,\deg Q\le1\), then \(P=0\);
* if \(\deg P\le4,\deg Q\le2\), then a nonzero \(P\) requires at least four distinct clean labels with nonzero contrast.

These facts need no assumption that a corresponding forward pure vector belongs to grade three or four. To check this scope, in reversed coordinates with operator \(N=A^{\mathsf T}\) in reverse physical order and clock \(Y=I-C\), the displayed contrast is literally a signed grade-three or grade-four input: its scalar polynomial is \(P(1-Y)\) and its correction lies respectively in \(M_3=d\mathcal P_1\) or \(M_4=d\mathcal P_2\). The proof of §3 of the cyclic ingress for the cubic uses just this input, the signed moment caps, the fact that multiplying a nonzero contrast by any nonzero degree-at-most-two mask cannot kill it by the ordinary square test, and genuine reverse primitive/commutator laws through \(M_7\) with the actual origin refund. No other forward condition on the vector producing \(\theta\) is used there. For the quartic at support at most two the hull square test applies immediately; at exactly three, the clean hull times \(P\) is orthogonal to \(\mathcal P_6\), hence a multiple of \(L_7\). The three clean labels are then genuine Gauss roots and the first reverse quartic pivot uses only the genuine \(M_5,M_6\) primitive and commutator laws; the fixed 105-role complementary-quartic norm contradicts it. Again this proof uses only the displayed signed input and its degree caps.

## 2. Transfer of the four-clean proof with one literal mask

In \(k=1,m=4\), the nonzero cubic already pays \(F_3=K\), hence the literal first row is not a ghost. There are fifteen dirty rows at fourteen labels, but this possible repeated dirty label does not obstruct the original one-mask quartic proof in §2 of the fifteen-live census.

Indeed \(f_4\ge2\) gives a true quartic vector \(v\) with nonzero polynomial dirty profile \(P_4\), with \(d\odot v=dP_4(C), b\odot v=dQ_2(C)\). The universal quartic contrast gate requires all four weighted clean labels, and \(P_4\ne0\) at each. The actual \(E_4\) input \(P_4(\mathbf c)-v-k_0\) with actual mask correction \(k_0\in K=F_3\) is supported on the four weighted cleans, because \(v=P_4(c_i)\) on every physical dirty row (including both copies at any repeated dirty label), and \(v=0\) at every clean. The first two distinct nonzero clean pivots would give the three-plus-two primitive determinant contradiction of the [earlier nonterminal four-clean proof](../dirk14-width-twenty-nonterminal-live-four-clean-complete/README.md), §2: both actual diagonals are zero by grade-six/seven commutators on this input and its first-label clock mask. The first three and second two primitives cost only the true \(F_5,F_6,F_7\), all zero at cleans. Its exact determinant is nonzero at the two distinct nonzero pivot clocks. Thus a weighted clean at zero must exist and is literally first. No equality or distinctness of any dirty labels was needed.

The contrast \(bP_4-dQ_2\) supported on the four clean labels has scalar hull \(S_4P_4\) orthogonal to \(\mathcal P_5\), by exact ordinary degree \(4+4+5=13\) and signed degree \(2+4+5=11\). It is anchored at zero and has degree seven or eight by positive Gram for \(x\,dx\). The reflected primitive closure in §4 below applies directly to this contrast. This excludes \(k=1,m=4\) including the physically repeated dirty label; it does not assert the earlier fifteen-live slot count.

## 3. Singleton dirties and rank-one invariant core contradict the cubic gate

Both other allocations of (1) have fourteen singleton dirty rows. For \(k=1,m=5\), \(F_3=K\) is a genuine invariant line not including the first coordinate. If \(k=2,m=4\) and the literal first row is a ghost, let \(K_*\) be the rank-one span of the other literal axis: then \(F_3=K_*\) by the genuine nonzero jointly silent cubic and pure first-row zero. In either case the genuine rank-one \(K_*\subset F_6\) is the maximal \(C\)-invariant part: any clock-localized invariant vector, after clearing the paid masks, is zero on weighted cleans and the first row if it is a ghost, and also on the singleton dirty coordinate at each label by the actual local \(d\)-annihilation. This remains valid at overlapping clean/dirty clocks.

The one-exit compression \(F_7=F_6+CF_6\) on the complementary rank five gives a genuine head, cleared on \(K_*\), satisfying
\[
              F_6=K_*+h\mathcal P_4,\qquad F_7=K_*+h\mathcal P_5 .
\tag{2}
\]
With \(\mu_\xi=1/V'(\xi)\) for the fourteen-label dirty hull, the actual signed moments through eleven and the \(d\odot h\) moments through nine yield
\[
                 d_\xi=\mu_\xi D(\xi),\qquad
                 d_\xi h_\xi=\mu_\xi H(\xi),\qquad
                          \deg D\le1,\quad\deg H\le3 .
\]
The \(d\odot h\) moment budget uses \(h C^4\in F_6\) and then multiplication by scalar powers through degree five, spending at most grade eleven. Since all dirties are singleton, \(D(\xi)\ne0\) there; hence \(Dh=H\) pointwise on dirties, and \(H\ne0\) by the genuine head rank and zero values at all remaining exterior coordinates.

The true \(b\odot h,b\odot C^4h\in M_6=d\mathcal P_4\) imply \(b\odot h=dQ_0\) with constant \(Q_0\): compare their representing polynomials at fourteen distinct dirty labels, so the degree-at-most-eight equality \(X^4Q=Q'\) is a polynomial identity. This gives the actual clean-supported contrast
\[
                             bH-d DQ_0 .
\]
On every dirty row it vanishes because \(Dh=H\) and the true \(b\odot h=dQ_0\); on joint-zero ghost rows it also vanishes. The scalar degree is at most three and the signed degree at most one. The universal cubic contrast gate of §1 therefore forces \(H=0\), contradiction. No grade-three membership of \(D(C)h\) was assumed. This excludes \(k=1,m=5\) and the literal-first-ghost \(k=2,m=4\) case.

## 4. The last possible two-mask, four-clean scalar mesh

In the remaining \(k=2,m=4\) case the literal first row is not a ghost. Both axes of \(K\) are true \(F_7\) vectors by the ghost refund: a literal axis belongs to \(E_7=\operatorname{Ann}(d\mathcal P_4)\) and its scalar profile is a multiple of shifted \(L_7\) by ordinary scalar/pure pairing through degree thirteen and zero ordinary weight. The first-row evaluation zero forces that multiple zero. If \(K\not\subset F_6\), its codimension-one advance to \(F_7\) gives identical exterior traces of \(F_6,F_7\) outside \(K\), of rank \(7-2=5\), invariant under \(C\). Clock localization kills every such trace, since the trace is zero on weighted cleans and has only one dirty row at each label with a nonzero \(d\)-coefficient. Contradiction. Thus \(K\subset F_6\), and the same localization establishes that \(K\) is its maximal invariant part.

The one-exit compression with complementary rank four now gives
\[
                      F_6=K+h\mathcal P_3,\qquad
                      F_7=K+h\mathcal P_4 .
\]
The same moment and true \(b\)-product calculations as in §3 give
\[
         d_\xi=\mu_\xi D(\xi),\quad d_\xi h_\xi=\mu_\xi H(\xi),
                     \quad\deg D\le1,\quad\deg H\le4,\qquad
                                  b\odot h=dQ_1,\quad\deg Q_1\le1 .
\]
Here the \(d\odot h\) moments extend through eight by \(hC^3\in F_6\), and \(X^3 Q=Q'\) has degree at most seven. Again \(H\ne0\) and \(Dh=H\) on all fourteen singleton dirties. The true contrast
\[
                                \theta=bH-d DQ_1
\]
is supported only on the four weighted cleans. Its scalar degree is at most four and signed degree at most two, so the universal quartic gate of §1 requires all four clean labels, and \(H\) is nonzero at each.

Write \(S_4\) for their monic hull. Pairing \(S_4\theta=0\) with polynomials of degree at most five, using true degree-thirteen ordinary and degree-eleven signed quadrature, gives \(S_4H\perp\mathcal P_5\). Also \(S_4H\) is anchored at zero: if the literal first row is dirty, \(H(0)=D(0)h_1=0\); if it is a weighted clean origin, \(S_4(0)=0\). Since \(H\ne0\), positive \(x\,dx\) Gram gives degree at least seven (otherwise \(S_4H/X\in\mathcal P_5\) yields a strictly positive squared norm). Thus its degree is seven or eight.

We now apply the exact reflected primitive closure of §4 of the [earlier nonterminal four-clean theorem](../dirk14-width-twenty-nonterminal-live-four-clean-complete/README.md) to either this contrast or the first-mask contrast of §2. We explicitly record the needed profile and physical hypotheses, without assuming the earlier non-\(C(2)\) rank geometry. In reflected coordinates \(Y=I-C\), \(P(y)=H(1-y)\) (or \(P_4(1-y)\) from §2), the mesh is anchored at reflected one, orthogonal to \(\mathcal P_5\), and of degree seven or eight. Its only four omitted roots are the four distinct clean labels, each with nonzero actual contrast and nonzero complementary polynomial value. The reverse first support pivot cannot have \(y=1\), because a possible weighted clean at forward zero is literally first among the four. If that first reflected pivot has \(y=u\ne0,1\), the genuine grade-four signed commutator is in cyclic \(M_6=d\mathcal P_4\) and zero at the actual clean pivot. Its zero diagonal then gives the two zero primitives
\[
                           JP(u)=J(yP)(u)=0
\]
by the true \(M_5,M_6\) primitive bands. In degree seven the mesh is fixed reflected Radau \((y-1)J_6^{[1-y]}\), and \(P\) is its complementary cubic. The omitted proper root has the nonzero first primitive by the pinned all-140 fixed norm. In degree eight the monic mesh is \((y-1)(J_7^{[1-y]}+\lambda J_6^{[1-y]})\) for real \(\lambda\); its complementary quartic satisfies the exact moving anchored Jacobi gate which forbids these two simultaneous primitive zeros. Both gates allow arbitrary physical chronology and use no sign or root location assumptions beyond their paid nonzero non-one pivot.

If the reverse first support is the clean reflected origin \(u=0\), the mesh has both anchors zero and one, so degree seven is impossible by positive \(y(1-y)\)-Gram, and the degree-eight mesh is fixed Lobatto. Multiply the actual signed contrast by \(Y\) to skip this first reflected origin. Its grade-seven commutator is zero at that origin since the input is zero there. The exact local refund \(M_7\cap\{z:z_i=0\}=d\mathcal P_5\) at the true weighted clean reflected origin (from §2 of the cyclic ingress) applies, not a presumed globally cyclic \(M_7\). Thus the actual second reflected clean diagonal is zero, and the genuine cyclic grade-six primitive gives \(J(yP)=0\) at that second pivot. That pivot is neither zero nor one: four distinct clean labels exist, and any forward zero clean is literally first and hence last in reverse support. The pinned all-90 fixed Lobatto complementary-quartic norm contradicts this. Therefore both the §2 reflected-mesh case and the last singleton case are impossible.

This exhausts (1), hence finishes the fourteen-live support count for the original nonterminal \(C(2)\) rank tuple. The higher-count and zero-pool completions reduce this tuple to thirteen live dirty labels; we make no claim to exclude that last count.

## Replay

All arithmetic is inherited from the exact pinned endpoints. The replay uses only the shared manifest verifier, not copied norm scripts. This is a mathematical proof and census closure, not a new standalone Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
