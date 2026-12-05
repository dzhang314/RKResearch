# Complete four- and five-ghost clean-label restrictions in the nonterminal live chart

**Scoped theorem.** In the original real ordinary width-20 order-fourteen lower triangular nonterminal window \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\), with \(C(2)\) failing and at least thirteen distinct actual dirty labels, the following additional configurations are impossible:
\[
                         k=4,\ \ell\le3,\qquad
                         k=5,\ \ell\le2 ,
\]
where \(k\) is the literal joint-zero ghost count and \(\ell\) the number of distinct weighted clean labels. Repeated physical labels and canceled signed pools are allowed. The new cases beyond the [earlier ghost restrictions](../dirk14-width-twenty-nonterminal-live-ghost-rank-restrictions/README.md) are four ghosts with three clean labels, and five ghosts with two clean labels.

This leaves, in the non-\(C(2)\) thirteen-live-label census, only the two-ghost and three-ghost cases with at least four distinct weighted clean labels. The other rank windows and \(C(2)\) lane are separate.

## 1. Four literal ghosts and three clean labels

Use the true spaces, grades and original cyclic adjoint bands of the [nonterminal cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md): \(f_3=2,f_6=6,f_7=7+\delta\), \(M_j=d\mathcal P_{j-2}(C)\) through \(j=6\), and the extra one-dimensional quotient of \(M_7\) by \(d\mathcal P_5\). Write \(K\) for the literal joint-zero space.

The at-most-three-clean quartic gate makes \(F_4\subset K\). If \(f_4=4\), the invariant equality \(F_4=K\) requires two new dimensions at grade five, impossible; thus \(f_4=3\). If \(f_5=4\), its unit next gain from \(F_4\) forces \(F_5=F_4+CF_4\subset K\), hence \(F_5=K\). This is excluded by the invariant succeeding-space cut of §1 of the ghost restrictions, since the preceding \(f_4=3\) has codimension one inside it. Therefore \(f_5=5\) and \(f_6=6\) is a unit gain.

If \(K\subset F_5\), then \(F_5=K+\mathbb R w\) for an actual fifth head and its next noninvariant unit gain gives \(F_6=K+w\mathcal P_1\). The complete [four-ghost forward obstruction](../dirk14-width-twenty-nonterminal-extreme-four-ghost-closure/README.md) excludes precisely this geometry, in both \(\delta=0,1\), irrespective of the support census. Consequently \(K\not\subset F_5\). In particular \(F_4\) must be invariant, since otherwise \(F_4+CF_4=K\) already belongs to \(F_5\). We have \(F_5\cap K=F_4\).

By §1 of the [three-clean exclusion](../dirk14-width-twenty-nonterminal-live-three-clean-exclusion/README.md), the genuine signed map \(\Gamma(f)=[d\odot f]\) from \(F_5\) to \(M_7/(d\mathcal P_5)\) is zero when there are at least two distinct weighted clean labels. Every invariant subspace of \(F_5\) is then contained in \(K\): its same-clock local vectors have actual \(d\)- and \(b\)-products in \(d\mathcal P_5\) and \(d\mathcal P_3\), supported at one numerical label, so their representing polynomials vanish at all other (at least twelve) dirty labels and are identically zero. Therefore the maximal invariant subspace of \(F_5\) is \(F_4\).

The single clock exit of the actual \(F_5\) gives a two-power complementary chain \(h,Ch\) (take a vector in the rank-one exit kernel on its two-dimensional complement, as in the three-clean proof). Thus \(F_5=F_4+h\mathcal P_1\), \(F_6=F_4+h\mathcal P_2\). The two actual \(d\)-products \(d\odot h,d\odot Ch\in d\mathcal P_5\) make the first polynomial degree at most four by comparison at the thirteen distinct dirty labels. The products \(b\odot h\in d\mathcal P_3,\ b\odot C^2h\in d\mathcal P_4\) similarly make the first polynomial degree at most two. These are exactly the scalar and signed degree caps of the universal at-most-three-clean quartic gate, forcing \(h\) jointly silent. It follows that \(h,Ch\in K\), so \(F_5\subset K\) of rank five inside rank four, impossible. This excludes the new four-ghost case.

## 2. Five ghosts with two clean labels: the invariant four-rank fifth mask

Suppose next \(k=5,\ell=2\). Again \(F_4\subset K\) by the joint quartic gate, and \(\Gamma=0\) by the distinct-clean theorem just used. If \(F_5\subset K\), the five-ghost proof of §3 of the ghost restrictions applies from its joint-silence conclusion onward; it uses only this silence, \(f_6=6\), the invariant cuts and the scalar/pure rank budgets, and excludes both \(\delta\) alternatives. Thus \(F_5\) must have a visible direction off \(K\).

For \(f\in F_5\), its actual products have form \(d\odot f=dP_5(C),\ b\odot f=dQ_3(C)\). The degree-at-most-five \(P_5\) is unique since there are thirteen actual dirty labels. The contrast \(bP_5-dQ_3\) is supported on the two clean labels; multiplying by their monic hull \(S_2\) and pairing against every degree-\(\le6\) polynomial shows \(S_2 P_5\) orthogonal to \(\mathcal P_6\). Thus either \(P_5=0\) and the vector is jointly silent, or \(P_5\) is proportional to the quintic complementary factor of the fixed \(L_7\) after removing the two distinct clean roots. These roots are therefore genuine Gauss labels in \((0,1)\), and the visible quotient has precisely rank one. Choose \(w\in F_5\) with nonzero complementary profile \(P_5\). It equals \(P_5(c_i)\) on every dirty coordinate, vanishes on every weighted clean, and \(P_5(0)\ne0\).

If \(f_5=f_4+1\), its true unit gain would make \(F_5=F_4+CF_4\subset K\) by the invariant cut, contrary to visibility. Hence \(f_4=3,f_5=5\). Its joint-silent intersection \(L=F_5\cap K\) has rank four. Both \(w,Cw\) are genuine \(F_6\) and independent on the exterior: \(P_5\ne0\) at at least eight distinct dirty labels, so no affine relation can annihilate those head values. With \(f_6=6\) and \(L\subset F_6\), this forces
\[
                 F_5=L+\mathbb R w,\qquad
                 F_6=L+w\mathcal P_1(C),\qquad
                 F_6\cap K=L.
\tag{1}
\]
Moreover \(CL\subset F_6\cap K\), so \(L\) is clock-invariant.

Project this actual invariant rank-four space within the five literal ghost slots using same-clock earliest pivots. Write \(\pi,E,Q=I-E\pi,X'=\pi CE,A'=\pi AE,v=\pi\mathbf1\) for reduction, reinsertion, removed projection, retained clock and causal operator, and retained scalar base. The fifteen exterior rows remain literal, with base one, and a single ghost slot remains. The true ordinary scalar moments are preserved. The projected scalar discrepancy for every \(\deg p\le5\) is
\[
      A'p(X')v-(Jp)(X')v\in\pi F_6=(\pi w)\mathcal P_1(X'),
\tag{2}
\]
because \(AL\subset AF_5\subset F_6\).

At the first three distinct nonzero base-live retained labels, with hull \(V_3\), if no base-live origin occurs through their prefix, \(V_3\mathcal P_2\) gives rank-three primitive outputs, impossible in the rank-two range (2). Thus there is a base-live origin. The anchored \(XV_3\mathcal P_1\) gives rank two on these proper labels, since simultaneous zero primitive outputs would give too many double roots in degree at most six. Its two projected discrepancy vectors span the whole \(\pi F_6\); on this prefix their values are \(-v_i Jp(c_i)\). Hence all of \(\pi F_6\) vanishes at every origin in the prefix.

No such origin can be an exterior row: the weighted clean labels are nonzero Gaussian, and at a dirty origin \(w_i=P_5(0)\ne0\). The single retained ghost slot is therefore at clock zero, with nonzero base, and all fifteen exterior bases equal one. In particular the retained scalar base is nonzero in every coordinate. If \(\lambda\) denotes the actual reduction functional at the retained zero ghost, it is supported on the original zero-clock ghost block and \(\lambda(\mathbf1)\ne0\). We have \(\lambda(F_6)=0\). Moreover \(L\) is all of \(K\) except one local linear direction at zero: every proper-clock ghost coordinate axis belongs to \(L\).

## 3. The unit seventh allocation fails in the projected scalar/head calculus

Suppose \(\delta=0\), so \(f_7=7\). The actual noninvariant \(F_6\) has its unit clock gain, hence \(F_7=L+w\mathcal P_2(C)\). Let \(D=\operatorname{diag}(v)\) on the retained coordinates, which is invertible by §2, and put
\[
                   T=D^{-1} A'D,\qquad h=D^{-1}\pi w .
\]
This is still a causal lower triangular array commuting with the same numerical scalar clock convention (conjugation by \(D\) commutes with \(X'\)); scalar evaluations have base one in these coordinates. Formula (2) and its degree-six counterpart give
\[
 \begin{array}{ll}
 Tp-Jp\in h\mathcal P_1,&\deg p\le5,\\
 Tp-Jp\in h\mathcal P_2,&\deg p\le6,\\
 Th\in h\mathcal P_1,\qquad T(X'h)\in h\mathcal P_2 .
 \end{array}
\tag{3}
\]
The first two use the actual correction \(AL\subset F_6\). For the marked laws, reinsertion of \(\pi w,\pi Cw\) differs from the true inputs only by members of \(L\subset F_5\); their true extensions lie in \(F_6,F_7\), respectively. Thus all stated memberships hold for the projected array. No preservation of arbitrary rooted products or RK order by this linear projection is asserted.

The [refunded five-debut single-head obstruction](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md) applies to exactly these linear laws with no masks left. To make clear that its use here does not require an unpaid nonlinear transport, its entire argument uses:
* The commutator \(X'T-TX'-T^2\) sends each scalar degree-\(\le5\) input to \(h\mathcal P_2\), by expanding (3) and \(xJ-Jx=J^2\). This refunds the first three head-zero candidates and the fifth proper diagonal by actual triangularity.
* Its mixed inputs are \(P-hq\), with \(\deg P\le5,\deg q=0\) in the affine comparison and \(\deg P\le6,\deg q\le1\) in the quadratic comparisons. Their output errors are exactly the memberships (3); the same-root-count and repeated-clock interpolation arguments are numerical linear arguments on this retained principal array.
* Its final polynomial primitive comparison also uses only these degree-five/six scalar laws and the fifth zero diagonal. It assumes no actual rooted products in the projected arrays.

All scalar/head and physical prefix premises of the cited proof are therefore exactly paid here. At least five distinct nonzero retained labels exist by the actual ordinary integrals: all original weights on \(K\) vanish, and a degree-nine polynomial \(xV^2\) for the hull of at most four nonzero contributing labels would contradict positive ordinary quadrature. The proof excludes five proper debuts through (3). Hence \(\delta=0\) is impossible.

## 4. The extra seventh allocation fails at the retained zero ghost

For \(\delta=1\), use the actual origin functional \(\lambda\) of §2. As in §2 of the [six-ghost proof](../dirk14-width-twenty-nonterminal-live-six-ghost-closure/README.md), the spanning prefix property in (2) implies \(\lambda A E_6=0\): the projected scalar row at this origin kills every scalar polynomial of degree at most five, so grouped taps weighted by the scalar bases vanish at each of the at most three numerical labels in its base-live prefix. Every \(\pi E_6\) input there is a function of the clock multiplied by the corresponding base, because the two spanning error vectors in (2) are of that form. Thus the projected row kills \(\pi E_6\). The removed components are in \(L\) and \(\lambda AL=0\) since \(AL\subset F_6\), giving the asserted actual \(\lambda A E_6=0\). No multiplicativity of \(\lambda\) is assumed.

On its actual zero-clock ghost block, the restrictions of \(F_5,F_6\) equal that of \(L\), since \(\lambda F_6=0\) and \(L\) is the local kernel of this functional within \(K\). We claim the restriction of \(F_4\) there is also the same.

If \(F_4\) is noninvariant, the rank-three \(F_4\subset K\) has \(F_4+CF_4=L\), by the rank-four \(F_5\cap K=L\); restriction to clock zero proves the claim. If \(F_4\) is invariant, both \(F_4,L\) split by clock, with \(L/F_4\) a one-dimensional quotient supported at a single clock. If that clock is nonzero, the restrictions at zero equal each other as desired. Otherwise all proper ghost coordinate axes (already in \(L\) by §2) lie in \(F_4\). Causally project this actual invariant \(F_4\) inside \(K\). All remaining ghost slots are at zero, with any base values. The true degree-at-most-four projected scalar error lies in the projection of \(F_5\), since \(AF_4\subset F_5\). Its restriction at exterior rows has rank one by (1). Its first two distinct nonzero base-live labels must be exterior, as all remaining ghost slots are at zero. The anchored scalar input \(XV_2\mathcal P_1\), of degree at most four, has rank-two primitive outputs at these witnesses (its simultaneous kernel primitive would have double roots at zero and the two proper labels, more than degree five), contradicting that rank-one exterior trace. Hence this last case is impossible, proving the claimed restriction equality.

We can now apply exactly the rooted-product refund proved and audited in §2 of the six-ghost proof, using the restriction equality just earned in place of its former rank-four \(F_5=F_4+CF_4\) premise. In detail, at the local zero-clock ghost block every root branch factor with a leaf child is zero; other factors restrict to genuine pure vectors of their extension grades. The grade-seven multi-branch possibilities \(2+5,3+4,2+2+3\) reduce to true grade-six local products: the \(2+5\) reduction uses \(F_5|_0=F_4|_0\) just proved. If \(F_3\) is noninvariant, \(F_4=F_3+CF_3\) makes \(F_4|_0=F_3|_0\) for the \(3+4\) and \(2+2+3\) reductions. If \(F_3\) is invariant, its zero-block restriction has dimension at most one because the actual quadratic defect is nonzero at the first proper row (the literal first row cannot be zero under \(L_7(\mathbf c)\in F_7\)). If that restriction is nonzero and the quadratic defect is active there, it equals the grade-two restriction. Otherwise the only nontrivial possibility has \(F_3\) consisting of a quadratic supported at one proper clock and an extra zero-local direction. The six-ghost proof excludes this original cubic configuration directly by its first different proper clock: all earlier proper rows have the same nonzero quadratic value by the cubic scalar relation at that clock, and the genuine zero \(A\mathbf g\) there forces incompatible diagonal values from the quadratic/cubic scalar primitives. This proof is independent of the ghost count or fifth ranks.

All grade-seven multi-branch rooted weights are thus killed by \(\lambda F_6=0\). Unary ones are killed by the actual \(\lambda A E_6=0\), and all nonleaf weights through grade six restrict to their true pure parts at zero. The single-vertex coefficient is zero in any zero-profile combination of trees. Therefore \(\lambda(F_7)=0\). But the original \(L_7(\mathbf c)\in F_7\) has \(\lambda\)-value \(L_7(0)\lambda(\mathbf1)\ne0\). This contradiction excludes \(\delta=1\), completing the five-ghost two-clean proof.

## Replay

The small replay checks rank and degree transfers, including the projected affine/quadratic scalar laws and the extra invariant fourth projection budget; shared verifier pins the previous exact mathematical endpoints. No previous large norm receipts are copied. This is a written mathematical proof, not a new native Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
