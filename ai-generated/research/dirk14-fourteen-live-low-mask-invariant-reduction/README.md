# Fourteen-live nonterminal DIRK14: small clean counts and invariant extra core

**Scoped theorem.** In the original real ordinary order-fourteen lower triangular width-twenty \(C(2)\) rank window \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\), suppose there are exactly fourteen distinct dirty numerical labels of the true quadratic reflected defect \(d\), with live numerical pools. We exclude:
* at most two literal joint-zero masks and at most three weighted cleans;
* three literal masks and one or two weighted cleans;
* three literal masks, no weighted clean, and maximal clock-invariant part of \(F_6\) larger than the three masks.

In the surviving three-mask zero-clean case, the genuine spaces have the noninvariant three-head bands, and there are exactly three actual dirty pairs at distinct numerical labels. We establish the grade-eight rank and scalar-line refund, but do not here exclude their remaining chronology. Larger clean counts remain separate.

## 1. Low clean-count census

Use the general \(C(2)\) facts and primitive gates in the [fifteen-live census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md), §§1--4. They apply independently of the previous count fifteen, as follows. With literal ghost coordinate space \(K\), \(k=\dim K\), and physical weighted clean count \(m\), we have \(k+m\le6,\ k\ge1,\ f_4\ge2,\ F_4\subset K\) whenever \(m\le3\). The first row is literal zero at clock zero, all pure vectors vanish there, \(f_6=6,\ f_7=7\), the seventh scalar/pure split is direct, and \(F_7=F_6+CF_6\). All \(F_6,F_7\) vanish at weighted cleans, whose labels are distinct, and zero if present must literally be first. A weighted clean forces the actual fifth map \(\Gamma:F_5\to M_7/(d\mathcal P_5)\) to vanish. The true joint-silence bounds, outgoing two-detector cut and the two-debut primitive rank test in that census require at least six dirty labels and the same rank staircase, not distinctness of all physical rows.

If \(k\le1,\ m\le3\), the quartic silence already contradicts \(f_4\ge2\). For \(k=2,\ m\le2\), \(F_4=K\) invariant forces \(f_5\ge4>k+1\). If \(k=2,m=3\), the same invariant gain requires a visible fifth quotient of dimension at least two, since \(\Gamma=0\) and its silent kernel has rank at most two. The visibility map may be taken as the genuinely clean-supported contrast \(bP_5-dQ_3\) from that census. A nonzero contrast of support at most two must use exactly two Gauss labels of \(L_7\), with complementary quintic nonzero at zero. If the first row is dirty, choose a nonzero combination vanishing at one clean; its required nonzero quintic at zero contradicts the zero first-row pure value. If the first row is a weighted clean origin, choose to vanish at one of the two proper cleans; the remaining nonzero contrast would use the zero clock, not Gauss. If the first row is a ghost, the silent quartic has rank at most one, impossible. Thus the \(k=2,m=3\) case is also excluded.

For \(k=3,m\le2,\Gamma=0\), the first non-ghost alternatives give \(F_5\subset K\) by the one-clean square gate, or by the two-clean complementary quintic gate: two clean Gauss roots give a quintic nonzero at literal zero, impossible for a first dirty, and a first weighted clean at zero is not Gauss. So \(F_5=K\), \(f_4=2\), which the actual two-debut primitive rank excludes. Here its inputs \(X(X-a)(X-t)\mathcal P_1\) vanish at the first two proper exterior labels and every earlier exterior origin or repetition. Their two primitive evaluations have rank two by the double-root argument, whereas the exterior \(A\)-map on \(K\) kills \(F_4\) and has rank at most one.

If the first row is a ghost, the other two literal axes \(K_0\) contain \(F_4\); thus \(F_4=K_0\) invariant forces \(f_5\ge4\). For \(m\le1\) zero \(\Gamma\) gives \(F_5\subset K_0\), impossible. For \(m=2\) the complementary quintic visibility quotient has dimension at most one and silent kernel in \(K_0\), giving \(f_5\le3\), also impossible. These cases cover three masks with one or two weighted cleans and the zero-\(\Gamma\) zero-clean possibility.

For the remaining \(k=3,m=0\) we have \(\Gamma\ne0\). Its silent kernel is in \(K\), so \(f_5\le4\). If \(f_4=3\), the invariant gain \(F_4=K\) would give \(f_5\ge5\); if \(f_5=3\), the unit gain from rank-two \(F_4\) would give \(F_5=F_4+CF_4\subset K\), since invariance would require two new dimensions, contradicting \(\Gamma\ne0\). Thus
\[
               f_4=2,\qquad F_5=K+\mathbb Rw,\qquad
               M_7=d\mathcal P_5+\mathbb R(d\odot w).
\tag{1}
\]
In particular the first row is dirty at zero: the three-dimensional actual \(K\subset F_5\) cannot include the first coordinate. There are seventeen dirty rows at fourteen labels.

## 2. Exclude the rank-four invariant core

The maximal clock-invariant part \(U\subset F_6\) contains \(K\) and has rank at most four by the general projection cap in the census. If its rank is four, choose its extra direction \(u\) clock-localized on one repeated dirty label \(\sigma\), with literal mask coordinates cleared. Such a direction exists because clock localization decomposes invariant subspaces, and any singleton dirty entry of a localized \(F_6\) vector is killed by \(d\). We have \(U=K+\mathbb Ru\), and \(\langle d,u\rangle=\langle d\odot w,u\rangle=0\) by (1) and the true annihilators. Also \(b\odot u\in d\mathcal P_4\) is supported at this sole label, so a representing polynomial has thirteen other distinct dirty roots and must vanish identically. Every supporting row of \(u\) therefore has ordinary weight zero.

The rank-two one-exit compression gives
\[
                  F_6=U+h\mathcal P_1,\qquad F_7=U+h\mathcal P_2 .
\tag{2}
\]
All local \(E_7\) restrictions at a dirty label must have full physical coordinate rank: otherwise some nonzero covector supported there is in \(M_6=d\mathcal P_4\), which is impossible by the thirteen other dirty roots. At every label different from \(\sigma\) this local rank is at most two by (2); at \(\sigma\) it is at most three (constant, \(u\), \(h\)). Thus physical dirty multiplicities are at most two away from \(\sigma\) and at most three there. The local \(u\) has at least two nonzero entries and at most three.

If it has two entries at physical \(i<j\), the two annihilations above imply \(w_i=w_j\), since \(d_i u_i\ne0\). All true \(E_5\) values agree on this pair by (1). If \(d_i+d_j\ne0\), the actual [grade-six causal shear](../dirk14-degree-six-causal-same-clock-shear/README.md) with parameter \(d_i/(d_i+d_j)\) is paid: both weights zero, both dirty entries nonzero, invertibility from \(d_j\ne0\), and exact original \(D_1=0\). It creates one more joint-zero ghost and keeps fourteen distinct dirty labels, all numerical pools unchanged (including if a third dirty shares \(\sigma\)). The original first row is not in the support of \(u\) because pure values are zero there, so the transformed first row is still dirty. The terminal weighted row is not in the pair either. The transformed tableau preserves all elementary weights through fourteen, \(C(2)\), and all three original ranks. Thus the [four-mask fourteen-live nonorigin exclusion](../dirk14-fourteen-live-four-mask-nonorigin-complete/README.md) contradicts it.

If \(d_i+d_j=0\), the direction \(u\) is a multiple of the indicator of its two physical rows. Normalize it to this indicator. Their heads in (2) differ, otherwise their coordinate difference lies in \(M_6\), again impossible. Since \(w,Cw\in F_6\), the class of \(w\) modulo \(U\) is a constant multiple of \(h\) (the second next clock power is independent). But \(w_i=w_j\) and \(U\) is constant there, so this multiple is zero and \(F_5=U\). Carry out exactly the causal scalar-base projection along \(U\) of the [fifteen-live invariant completion](../dirk14-fifteen-live-three-mask-invariant-and-triple-complete/README.md), §§3--4. Delete the three literal axes and the earlier of the two pair rows, and subtract its input value from the later row at the same clock. The literal origin remains with scalar base one and head zero. The sole residual has scalar base zero and nonzero projected head. Every other retained row is base-live; repeated base-live pairs at other labels have different actual head values by the local rank argument above. A third original dirty at \(\sigma\), if present, remains one base-live row there. At least five distinct nonzero base-live labels exist. Since the entire projected-out space is \(F_5=U\), the genuine projected scalar primitive errors through degrees five and six are in the affine and quadratic head bands, respectively, and both marked advances are quadratic head multiples. These are precisely the hypotheses of the cited optional-zero-base-residual full-affine obstruction. Its proof permits any completed base-live repeats: its detector count imposes one root per extra label, and the later residual/origin comparisons expressly cover sharing a base-live location. Thus the same proof contradicts this case without asserting RK order for the projection.

If \(u\) has three nonzero entries, \(\sigma\) is a full dirty triple with all three ordinary weights zero. The physical excess three and the local rank bound leave exactly one other dirty pair, at \(\tau\ne\sigma\), and twelve singleton dirty labels. The triple cannot be at the literal origin because all three of its supporting entries are nonzero and the first row is dirty. More precisely the first row is not a member of the triple, which does not yet exclude another first row at the same clock; full triple multiplicity makes that impossible as well.

Let \(\mu_\xi=1/V'(\xi)\) for the hull \(V\) of the fourteen dirty labels. The true \(d\)-moments through degree eleven and \(d\odot h\)-moments through six (using \(h,Ch\in F_6\)) give
\[
          [d]_\xi=\mu_\xi D(\xi),\quad [dh]_\xi=\mu_\xi H(\xi),
                      \qquad\deg D\le1,\ \deg H\le6 .
\]
The head \(h\) is cleared on \(K\). At singleton dirties the true pair equation is \(D(\xi)h_\xi=H(\xi)\), with \(D(\xi)\ne0\). If \(H=0\), the head is supported on just the two repeated labels, contradicting the three independent head powers modulo \(U\) in (2). Therefore \(H\ne0\), and the genuine \(E_6\) vector \(H(\mathbf c)-D(C)h-k_0\) with \(k_0\in K\) is supported only at the triple and pair. Multiplying it by \(C-\tau I\) leaves a genuine \(E_7\) vector supported solely at the triple, with scalar profile \((X-\tau)H\) of degree at most seven and pure discrepancy in \(F_7\). All its ordinary weights vanish. True scalar/pure pairing through degree thirteen forces \((X-\tau)H\) orthogonal to \(\mathcal P_6\), so \((X-\tau)H=\kappa L_7\) with \(\kappa\ne0\). Thus \(\tau\) is not zero. The literal first row now lies at a singleton dirty origin (it cannot be in the triple or at the nonzero pair clock), and has zero \(h\)-value, so \(H(0)=0\). This contradicts \(L_7(0)\ne0\). This argument does not divide by any repeated pooled value. All possible rank-four invariant cores are excluded.

## 3. The three-pair rank-eight refund in the noninvariant case

Thus \(U=K\), and the one-exit compression on the rank-three complement gives
\[
          F_6=K+h\mathcal P_2,\quad F_7=K+h\mathcal P_3,\quad
                            w=hR(C)\text{ off }K,\ \deg R\le1 .
\tag{3}
\]
The last bound follows from \(w,Cw\in F_6\) and independence of the additional next head power. Clear both heads on genuine \(K\); \(R\ne0\). Since all exterior local \(E_7\) values lie in the constant and \(h\) span, the same local covector argument allows only singleton or pair dirty multiplicities, with unequal heads on every pair. There are exactly three pairs on distinct labels \(\sigma,\tau,\rho\).

The true moment formulas now give \(D,H\) of degrees at most one and five, respectively: \(h,Ch,C^2h\in F_6\) pays the \(d\odot h\) moments through seven. Again \(D,H\ne0\), this time because \(D\) is nonzero at eleven singleton dirty labels, and \(H=0\) would put \(h\) on just three repeated labels, contrary to its four independent head powers in \(F_7/K\). There can be one repeated label at a root of \(R\); the earlier two-pair proof's guarantee of unequal fifth-grade marks on both pairs does not extend automatically.

Let \(S_3=(X-\sigma)(X-\tau)(X-\rho)\) and reduce \(H/D\) by their gcd. If the reduced degrees have maximum \(\max(\deg H_0,4+\deg D_0)\le4\), multiplication of their actual singleton profile relation by \(S_3\) would put a nonzero scalar polynomial of degree at most seven in \(F_7\), with head multiplier of degree at most three and all repeated coordinates killed. Contradiction. Thus this maximum is exactly five and the original \(D,H\) are coprime. In \(E_8\) exterior, the contained polynomial span \(\mathcal P_8+h\mathcal P_4\) has relation space given by \(p=HL,\ q=-DL\), \(\deg L\le3\): the relation \(p+hq=0\) implies \(Dp+Hq=0\) at eleven singleton dirty labels, hence identically of degree at most nine. At each actual pair, unequal heads impose \(L=0\) at its clock, and these conditions suffice. The relation space is therefore one-dimensional, \(L\in\mathbb R S_3\), and the total rank is \(9+5-1=13=e_8-3\). This is the entire actual \(E_8\) exterior.

It follows exactly as in the [fifteen-live two-pair completion](../dirk14-fifteen-live-noninvariant-two-pair-complete/README.md), §1, that
\[
         F_8|_{\rm ext}\subset h\mathcal P_4+\mathbb R S_0(\mathbf c)
\tag{4}
\]
where for any chosen proper repeated label \(r\), \(S_0(r)\ne0\). Indeed subtract the genuine \(h\mathcal P_4\) part and correct on \(K\) to get a scalar pure polynomial of degree at most eight, anchored at zero and orthogonal to \(\mathcal P_5\) by the true degree-thirteen pairing. This polynomial plane has dimension two. One nonzero line \(S_3H\) already has evaluation in \(h\mathcal P_4\), and vanishes at \(r\). The plane is spanned by \(X J_6^{[x]},X J_7^{[x]}\) for the weight \(x\,dx\); these consecutive monic orthogonal polynomials cannot share a root by positive Gram (integrate \(x J_7^{[x]} J_6^{[x]}/(X-r)\) in the two ways giving zero and the positive norm of \(J_6^{[x]}\)). This earns the nonzero scalar line at \(r\). No pure grade-eight direct split is asserted.

The actual noninvariant three-pair chronology, including a possible repeated root of \(R\), remains for a separate argument.

## Replay

This is a mathematical transfer of prior exact endpoints. The shared verifier pins their manifests and all entries. No duplicate arithmetic script, new native Lean certificate, or unrestricted stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
