# Fifteen live DIRK14 labels in the nonterminal C(2) rank tuple: complete census and the one-exception rational profile

**Scope.** Consider a real ordinary order-fourteen width-20 lower triangular tableau with \(C(2)\), \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\), and exactly fifteen distinct actual dirty labels of the true quadratic adjoint defect \(d\), with live numerical pools. Grades are rooted order minus one. Write \(K\) for the literal joint-zero axes (\(b_i=d_i=0\)), \(k=\dim K\), and \(m\) for the physical weighted clean count (\(d_i=0,b_i\ne0\)).

We reduce the entire census to the following four possibilities:

| Literal masks | Weighted cleans | Physical dirties | Remaining fifth space |
|---|---:|---|---|
| \(k=3\) | 0 | 17, one triple or two pairs | rank 4, moving |
| \(k=4\) | 1 | 15 singleton | rank 3, silent |
| \(k=4\) | 0 | 16, one repeated pair | rank 3 silent or rank 4 moving |
| \(k=5\), literal first ghost | 0 | 15 singleton | rank 3, silent |

Every remaining case has \(f_4=2\). In the last three lines a genuine four-dimensional literal mask \(K_*\subset F_6\) and a common rank-two exterior head describe \(F_6,F_7\). Their coprime rational pooled profile has denominator degree at most two and numerator degree at most seven. The numerator is the genuine scalar profile of a vector supported only on the sole exceptional row or repeated pair: it is fixed shifted \(L_7\) for the first-ghost case, and is a weighted reproducing kernel times \(X\) for a nonorigin clean or repeated exception. The old full-mask rank-four obstruction applies also to these physical cases.

These reductions are not a complete exclusion of the fifteen-live count or of the separate C(2) cases with smaller support. No unrestricted new stage bound is claimed.

## 1. Clean-row silence and the literal first origin

The [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md) supplies the genuine \(D_1=0\), \(M_j=d\mathcal P_{j-2}(C)\) for \(2\le j\le6\), and \(f_6=6\), with a noninvariant \(F_6\). Since \(C(2)\) makes the first literal row zero at clock zero, the extra scalar seventh loss \(L_7(\mathbf c)\in F_7\) is impossible. Thus \(f_7=7\), the seventh scalar/pure split is direct, and
\[
                         F_7=F_6+CF_6.
\tag{1}
\]
Since \(b\odot F_6\subset M_6=d\mathcal P_4\), all \(F_6\) vanish on weighted clean rows; consequently so do all \(F_7\) by (1).

Every weighted clean axis \(\mathbf e_i\) belongs to \(E_7=\operatorname{Ann}M_6\). If two weighted cleans shared the same clock, all of \(E_7=\mathcal P_7(\mathbf c)+F_7\) would have equal values there, contradicting membership of their individual axes. Hence **all weighted clean labels are distinct**. Moreover a weighted clean at clock zero must be the literal first row: otherwise the scalar profile \(P\) of its \(E_7\) axis has \(P(0)=0\) by evaluating at the first physical row (all pure values zero there), but \(P(0)=1\) by evaluating at its own clean axis (all \(F_7\) values zero there).

The actual fifth map \(\Gamma:F_5\to M_7/(d\mathcal P_5)\), \(\Gamma(f)=[d\odot f]\), must be zero if any weighted clean exists. Otherwise \(M_7\) is entirely dirty-supported and that clean axis is in \(E_6\). For its degree-at-most-six scalar profile \(P\), the equality \((C-c_i I)\mathbf e_i=0\) gives \((X-c_i)P(\mathbf c)\in F_7\), contrary to scalar/pure directness unless \(P=0\). A weighted clean axis cannot itself be pure. Thus any weighted clean pays \(\Gamma=0\).

We always have \(f_4\ge2\) from the nonzero cubic defect and strict growth, and \(k\ge1\) by joint cubic silence. In this fifteen-label case \(k+m\le5\).

## 2. Eliminate all allocations with more than two weighted cleans

If \(m\le3\), the universal joint quartic gate of the cyclic ingress already yields \(F_4\subset K\). The only possible \(m=4\) allocation has \(k=1\), with singleton dirties and one literal pure ghost (indeed \(F_3=K\) by the nonzero cubic). This last case is also impossible, as follows.

If the quartic is silent its rank is immediately too large for the one literal mask. Otherwise take the actual visible quartic \(f\in F_4\), with \(d\odot f=dP_4(C),b\odot f=dQ_2(C)\), and \(\deg P_4\le4,\deg Q_2\le2\). Its clean contrast is nonzero on all four clean labels: a support of at most three is excluded by the universal quartic gate. Since the literal mask \(K=F_3\) is already in grade four, the actual vector \(v=P_4(\mathbf c)-f-k_0\), with \(k_0\in K\) correcting its mask value, is a genuine grade-four input supported on precisely those four rows. This correction has been explicitly paid by \(k=1\); it is not asserted for higher mask counts.

The actual \(F_7\) are silent at every clean by (1). Thus the first forward clean pivot of \(v\) has diagonal zero from the grade-six commutator \(CA-AC-A^2\); its first three primitive conditions have zero discrepancy there by grades five, six, seven. At the second distinct clean pivot, \((C-aI)v\) skips the first and its grade-seven commutator refunds the second diagonal; the two further primitive conditions follow. These are exactly the universal forward \(3+2\) quartic pivot determinant of §2 of the [four-clean proof](../dirk14-width-twenty-nonterminal-live-four-clean-complete/README.md#2-the-two-clock-exit-allocation-would-make-all-four-clean-labels-gauss), whose determinant is nonzero for two distinct nonzero pivots. Consequently one of the four clean labels is zero, necessarily the literal first row by §1.

Let \(S_4\) be the hull of the four clean clocks. The actual signed contrast \(bP_4(C)-dQ_2(C)\) is clean-supported, so \(P_4S_4\) is orthogonal to \(\mathcal P_5\) by scalar moments, using the degree bounds \(4+4+5\le13\) ordinary and \(2+4+5\le11\) signed. Its anchor at zero and the positive weighted square test force degree seven or eight. Reflect this mesh by \(Y=1-X\). Its first support pivot in the genuine reverse chronology has \(y\ne1\), because the sole forward zero clean is literally first. If \(y\ne0\), the actual signed grade-six commutator is cyclic and zero at this clean, hence its diagonal zero; the two genuine primitives through \(M_5,M_6\) give zero at that pivot for the complementary cubic/quartic factor \(P_4(1-Y)\) and its first clock multiple. These are precisely the anchored degree-seven fixed Radau and degree-eight moving Jacobi gates from the [earlier nonfull closure](../dirk14-width-nineteen-nonfull-closure/README.md#2-the-physical-reverse-pivots) and [moving norm](../dirk14-width-nineteen-nonfull-moving-mesh-norm/README.md), applied with the earned nonzero non-one pivot.

If the first reflected clean is zero, the mesh has both anchors and is the degree-eight fixed Lobatto polynomial (lower degree contradicts the positive \(x(1-x)\)-weighted square). Multiply the actual signed contrast by \(Y\) to skip this first reflected origin. Its grade-seven commutator vanishes there by zero input prefix, so it is in \(d\mathcal P_5\) by the actual reflected-origin refund of §2 of the cyclic ingress. At the next proper reflected clean pivot it thus refunds the actual diagonal, and the genuine degree-six primitive equation gives zero for the clock-multiplied complementary quartic. This pivot is neither zero nor one, since the forward clean zero is literally first among four. The all-90 fixed Lobatto norm of the same earlier closure excludes it. Thus the \(m=4,k=1\) allocation is impossible with no condition on the ordering of the dirty clocks.

Hence \(F_4\subset K\) in every remaining census. We have \(k\ge2\). If \(k=2\) and \(m\le2\), \(F_4=K\) invariant gives \(f_5\ge4\) by the outgoing two-detector cut, versus the preceding \(f_5\le k+1\) gate. Only \(k=2,m=3\) would remain. Since there are weighted cleans, \(\Gamma=0\). Here \(F_4=K\) rank two and \(f_5\ge4\), so the visible quotient of \(F_5\) has dimension at least two. Its kernel is the jointly silent part inside \(K\), by the genuine no-contrast square gate. For every such fifth vector \(f\), its contrast \(bP_5-dQ_3\) is supported on the three clean labels. Choosing a nonzero linear combination which vanishes at one clean gives a nonzero contrast supported on at most two labels. The existing two-clean fifth gate in the cyclic ingress then requires precisely two Gauss roots of shifted \(L_7\), and its numerator is proportional to \(L_7\) divided by their two-root hull, so \(P_5(0)\ne0\).

If the literal first row is dirty, this contradicts its zero \(F_5\) value, because \(d_1\ne0\) makes \(f_1=P_5(0)\). If the literal first row is a weighted clean origin, choose the vanished label to be one of the two proper cleans; the remaining two labels contain zero, so they cannot both be Gauss roots, also contradiction. If the first row is a ghost, \(F_4\subset K\) has zero value at that axis and hence rank at most one, impossible. This excludes \(k=2,m=3\), and proves \(k\ge3\) in the entire surviving fifteen-live census.

## 3. Three masks; then the actual first-ghost exclusions

For \(k=3\) we have \(m\le2\). If \(m\le1,\Gamma=0\), the kernel square gate gives \(F_5\subset K\), hence \(F_5=K\), \(f_4=2\). This is impossible by the actual two-debut primitive rank from the [sixteen-live proof](../dirk14-width-twenty-nonterminal-c2-sixteen-live-invariant-pair/README.md#1-the-literal-census-and-the-first-dirty-origin): the two exterior primitive reads on \(X(X-a)(X-t)\mathcal P_1\) have rank two, but \(AF_4\subset F_5=K\) makes the actual exterior map out of rank-three \(K\) have rank at most one. In particular \(m=1\) is impossible because a weighted clean gives \(\Gamma=0\).

If \(k=3,m=2\), then again \(\Gamma=0\). In the first-dirty case any nonzero fifth contrast requires the same two-Gauss complementary quintic as in §2, violating \(f_1=P_5(0)=0\); in the first-weighted-clean case one clean is at zero and cannot be Gauss. Thus \(F_5\) is silent in either case and the same rank-three two-debut contradiction applies. In the first-ghost case the effective literal mask \(K_0\) excluding that axis has rank two, and \(F_4=K_0\) invariant forces \(f_5\ge4\). The visible fifth quotient has dimension at most one, since the two-clean complementary polynomial is unique up to scale. Its silent kernel is in \(K_0\), forcing \(f_5\le3\). Thus \(m=2\) is impossible as well.

The sole remaining \(k=3\) option has \(m=0,\Gamma\ne0\), seventeen physical dirties at fifteen distinct labels, so one triple or two pairs. The unit gain and invariant fourth cuts as in the sixteen-live proof force \(f_4=2,f_5=4,F_5=K+\mathbb Rw\), with \(w\) moving. This first row is dirty. We leave this two-extra-row case open.

For \(k=4,m\le1\) the literal first row cannot be a ghost. If \(\Gamma\ne0\), \(M_7\) is dirty-supported, giving membership of the first joint-zero axis in \(E_6\); its scalar profile is zero by ordinary positive Gram through degree six, contradicting pure zero values at that first row. If \(\Gamma=0\), \(F_5\) is silent as \(m\le1\). The three other ghosts form \(K_0\), so \(F_5=K_0\), \(f_4=2\), and the same two-debut rank contradiction applies to \(A|_{K_0}\): its scalar test inputs \(X(X-a)(X-t)\mathcal P_1\) also vanish at the omitted literal first origin. Hence all four literal masks are separate from the first row in these cases.

## 4. The full four-axis refund and the fifth rank

We use a general invariant-cut restriction at these \(C(2)\) ranks: every clock-invariant subspace \(U\subset F_6\) has dimension at most four. To prove it, apply the causal same-clock echelon projection along \(U\), with reduction \(\pi\), zero reinsertion \(E\), and \(Q=I-E\pi\) onto \(U\). These maps commute with the clocks; \(T=\pi AE\) is causal lower triangular. Ordinary scalar moments are preserved because \(b\) annihilates \(U\), with scalar base \(\beta=\pi\mathbf1\) and output functional \(b^{\mathsf T}E\). The genuine degree-at-most-six scalar error \(T(\beta p)-\beta Jp\) is in \(\pi F_7\) since \(U\subset F_6\) and \(AU\subset F_7\). If \(\dim U\ge5\), its codomain has rank at most two. Choose the first three distinct nonzero base-live retained clocks, with hull \(V_3\); they exist from preserved ordinary moments. The inputs \(X V_3\mathcal P_2\) vanish throughout their base-live prefix (base-zero rows are automatically zero). Their three primitive values have rank three by the four-double-root argument, with the three nonzero base values just scaling them. This is impossible. Hence \(\dim U\le4\).

If \(k=5,m=0\), the dirties are singleton. Suppose first the literal first row is dirty. Each ghost axis belongs to \(E_7=\operatorname{Ann}(d\mathcal P_4)\) and has scalar profile a multiple of \(L_7\) by the ordinary positive Gram through degree six; its first value zero forces that multiple zero. Hence \(K\subset F_7\). If the preceding \(F_6\) omitted one direction of \(K\), its exterior trace would equal the \(F_7\) trace of rank two and be invariant under \(C\); localization on singleton dirty labels contradicts \(d\)-annihilation. Thus \(K\subset F_6\), violating the invariant dimension bound just proved. This closes the entire first-dirty five-ghost chart.

If \(k=5,m=0\) and the first row is a ghost, the four other ghost axes \(K_0\) lie in \(F_7\) by the same scalar profile proof. Here \(\Gamma\ne0\) is impossible by pure first zero values as in §3, so \(F_5\subset K_0\). If \(K_0\not\subset F_6\), the exterior traces of \(F_6,F_7\) outside \(K_0\) would coincide at rank three, invariant under \(C\). They have zero value at the first physical ghost, and at most one dirty at each clock. Clock localization and \(d\)-annihilation make such a nonzero trace impossible, even if a dirty has clock zero. Thus \(K_0\subset F_6\).

Now consider both \(k=4\) cases. The first row is not a ghost by §3; hence \(K\subset F_7\) by the scalar profile proof. If \(K\) misses one direction in \(F_6\), their exterior traces at rank three again coincide and are clock invariant. In \(m=1\) the physical dirties are singleton and the one weighted clean may share one clock with a dirty; on such a local trace, the \(d\) test kills the dirty and the \(b\) test then kills the clean, with both tests paid by \(F_6\). Thus an invariant nonzero trace is impossible. In \(m=0\) there is just one repeated dirty pair at one label; a clock-local trace is zero on singleton labels and has dimension at most one at the sole pair by its actual two \(d\)-coefficients. It cannot have rank three. Hence \(K\subset F_6\) in both cases.

In all three remaining four-axis cases, write \(K_*=K\) if \(k=4\) and \(K_*=K_0\) in the first-ghost \(k=5\) case. We have \(K_*\subset F_6\), and the general invariant dimension bound makes it the maximal invariant part. The two-dimensional complement has one clock exit, so the exact symmetric compression gives
\[
                     F_6=K_*+h\mathcal P_1(C),\qquad
                     F_7=K_*+h\mathcal P_2(C),
\tag{2}
\]
clearing \(h\) on the literal \(K_*\).

If \(\Gamma\ne0\), this can only be the \(k=4,m=0\) case (first ghost and weighted clean both exclude it). Rank five would give \(F_5=K_*+\mathbb Rw\) with a genuine fifth head proportional on the exterior to \(h\) (use \(Cw\in F_6\) and the independent next power in \(F_7\)). The genuine [refunded five-knot obstruction](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md) excludes this, with repetitions allowed and \(K_*\) paid at grade five. The unit gain from \(F_4\subset K_*\) cannot produce a moving \(F_5\), so the surviving moving rank is \(f_4=2,f_5=4\), with rank-three joint-silent fifth kernel as in the sixteen-live proof.

If \(\Gamma=0\), \(F_5\subset K_*\) by the at-most-one-clean gate. Its full rank-four option \(F_5=K_*\) is also impossible, by the old scalar/head rank-four obstruction. We justify the transfer carefully because the physical repetitions differ from the original exact-pair chart. The principal exterior array has the literal first zero row, with head zero, and scalar errors of degrees five and six respectively in \(h\mathcal P_1,h\mathcal P_2\), because \(K_*\subset F_5\) and \(AK_*\subset F_6\). Also \(Th,T(Ch)\in h\mathcal P_2\). There is at most one pair of repeated numerical exterior clocks: the repeated dirties for \(m=0,k=4\), a possible dirty sharing its clock with the sole clean for \(m=1,k=4\), or a dirty at zero sharing the literal first ghost's clock in the \(k=5\) case. On every such actual repeat, the two heads must differ: otherwise all \(E_7\) values agree there by (2), making their coordinate difference a vector in \(M_6=d\mathcal P_4\) supported only on that label. There are fourteen other distinct dirty labels, which force the representing polynomial zero (also immediate if one of the peers has \(d=0\)). In particular a possible later physical zero peer has nonzero head.

These are exactly the scalar/head, chronology and unequal-head-repeat hypotheses used by §§3--5 of the [exact-pair full-rank-four obstruction](../dirk14-width-twenty-nonterminal-zero-eight-c2-exact-pairs/README.md#3-full-f_5k-would-make-both-fourth-and-fifth-proper-debuts-explicit). To detail the transfer, its first-three affine two-detector test forbids a completed unequal-head repeat before the fourth proper debut, and the first three heads are nonzero. The fourth and fifth proper debuts are explicit by the actual quadratic commutator band. The exact constant-pivot arithmetic uses just the first four proper distinct clocks. A later origin strictly before the fifth forces its affine multiplier at zero to vanish, which gives the same negative-discriminant guard. Any completed proper unequal-head repeat before the fifth is excluded by the same mixed affine compensation rank and nonzero derivative of the primitive \(X^2V_5\); this step does not need every other numerical label repeated. With neither type of repeat in that preceding prefix, the final actual scalar/marked comparison forces the fifth clock equal to the fourth. All requisite proper distinct exterior labels exist here. Therefore the full rank-four silent literal mask is impossible. Only \(f_5=3,f_4=2\) remains in the silent cases, as stated in the census.

## 5. A unified rational profile with one local exception

We now consider just the three four-axis cases with (2). The actual exterior has sixteen physical rows. Its fifteen dirty numerical labels are singleton except for the single repeated pair in the \(k=4,m=0\) case. The exceptional physical part consists of one of:
- the literal first ghost at \(\sigma=0\) outside \(K_0\);
- the unique weighted clean at \(\sigma\) outside \(K\);
- the actual repeated dirty pair at \(\sigma\).

With \(V\) the hull of the fifteen dirty numerical labels, \(\mu_\xi=1/V'(\xi)\), their barycentric moments vanish through degree thirteen and give the leading coefficient at degree fourteen. Since \(d\) annihilates scalar powers through eleven and \(d\odot h\) through six (using \(h,Ch\in F_6\)), there are polynomials
\[
        [d]_\xi=\mu_\xi D(\xi),\quad[d\odot h]_\xi=\mu_\xi H(\xi),
                            \qquad\deg D\le2,\ \deg H\le7 .
\tag{3}
\]
On singleton dirties \(D(\xi)\ne0,h_\xi=H(\xi)/D(\xi)\). The nonzero head \(H\) cannot vanish identically: in the two singleton cases it would kill the entire head because the exceptional row has head zero, and in the repeated case it would leave only one clock supporting \(h\), contradictory to rank two. Thus at least seven singleton dirty labels are head-live. The actual local contrast
\[
                        u\coloneqq H(\mathbf c)-hD(C)-k_*
\tag{4}
\]
with \(k_*\in K_*\) correcting mask values is in \(E_7\) with scalar profile \(H\), and is supported only on the indicated exception. In the two individual-row cases, its value there \(H(\sigma)\) must be nonzero: otherwise \(H(\mathbf c)\in F_7\) by (2), contrary to directness. In the pair case the same unequal-head argument as in the [sixteen-live repeated profile](../dirk14-width-twenty-nonterminal-c2-sixteen-live-noninvariant-pair-profile/README.md) gives two nonzero actual values \(u_i,u_j\) with \(d_i u_i+d_j u_j=0\); if the pooled \(D(\sigma)=0\), the unequal heads ensure \(H(\sigma)\ne0\). Thus \(u\ne0\) all cases.

Reduce \(H/D=H_0/D_0\) by its polynomial gcd and put \(r=\max(\deg H_0,5+\deg D_0)\le7\). If \(r\le6\), multiply the reduced profile relation by \(X-\sigma\): it holds on the singleton labels by division, and on the exceptional row(s) because both sides zero there. After correcting literal masks it makes the nonzero scalar \((X-\sigma)H_0(\mathbf c)\) of degree at most seven belong to \(F_7\) because \(\deg((X-\sigma)D_0)\le2\). This contradicts directness. Therefore \(r=7\).

For \(j=7,\ldots,11\), the actual exterior \(E_j\) contains \(\mathcal P_j+h\mathcal P_{j-5}\). A relation \(p+hq=0\) gives \(D_0p+H_0q=0\) as a polynomial of degree at most \(j+2\le13\), by its at least fourteen singleton dirty roots. Hence \(p=H_0L,q=-D_0L,\deg L\le j-7\). At the individual exceptional row, head zero and \(H_0(\sigma)\ne0\) force \(L(\sigma)=0\). At a repeated pair subtract the two actual values, using unequal heads, to get \(p(\sigma)=q(\sigma)=0\), again equivalent to \(L(\sigma)=0\). Conversely the extra root suffices. Thus the relation dimension is \(j-7\), and the exterior span rank \(j+4\), exactly \(e_j-4\). The polynomial sum without the extra root is all of \(\mathcal P_{j+2}\), with intersection \(D_0H_0\mathcal P_{j-7}\). Writing \(D=BD_0,H=BH_0\), the true \(d\)-annihilation of this entire \(E_{11}\) says
\[
              \sum_\xi\mu_\xi B(\xi)(D_0p+H_0q)(\xi)=0
                              \quad(\deg p\le11,\ \deg q\le6).
\]
The polynomial in parentheses ranges over \(\mathcal P_{13}\). If \(B\) is nonconstant, choose the multiplier \(X^{14-\deg B}\) to detect its nonzero leading coefficient. Contradiction. Thus \(\gcd(D,H)=1\) and \(\max(\deg H,5+\deg D)=7\).

As in the earlier repeated-profile proof, \(u\notin E_6\): otherwise directness forces \(\deg H\le6\), and \(hD(C)\in E_6\cap F_7=F_6\) would force \(\deg D\le1\) by the at least seven nonzero singleton heads and (2), contradicting the maximum seven. The ordinary product of \(h,Ch\in F_6\) with \(b\) gives \(b\odot h=dQ(C)\), \(\deg Q\le3\), by genuine comparison on all fifteen dirty labels.

The ordinary pairing of \(u\in E_7\) with scalar polynomials through degree six gives its profile explicitly:
\[
                \int_0^1 H(x)p(x)\,dx=B_u p(\sigma),\qquad
                       B_u=b^{\mathsf T}u,\quad\deg p\le6 .
\tag{5}
\]
For the literal first-ghost exception, \(B_u=0\), so \(H\) is a nonzero multiple of shifted \(L_7\), with nonzero value at zero. For a nonorigin clean or repeated exception, \(H(0)=0\) by the first physical pure zero, and \(B_u\ne0\) (otherwise \(H\propto L_7\) gives contradiction). Thus
\[
                          H(X)=B_u X K_6^{[x]}(X,\sigma)
\tag{6}
\]
with the degree-six reproducing kernel for \(x\,dx\), by the same positive Gram as in the earlier noninvariant-pair proof. In the origin-clean case, \(B_u=b_1H(0)\) and (5) gives the corresponding origin profile, not (6). In the origin-pair case, the later peer has weight zero by \(b\odot h=dQ\): the earlier literal first has \(h_1=0,d_1\ne0\), hence \(Q(0)=0\), and its later peer has nonzero head. Again \(B_u=b_1H(0)\) and (5) is the exact origin profile.

Finally, for the moving \(k=4,m=0\) pair, the genuine grade-five head is proportional to \(h\) on the exterior. Its square and clock multiple are annihilated by \(d\) at grades ten and eleven. The pooled vector \([d\odot h^{\odot2}]_\xi\) thus equals \(\mu_\xi G(\xi)\) with \(\deg G\le12\). On fourteen singleton roots \(G=H^2/D\), giving \(H^2-DG=\kappa W\) for their monic degree-fourteen hull \(W\). At the actual pair, the exact variance identity gives
\[
              \kappa W(\sigma)
                 =-\frac{d_i d_j(h_i-h_j)^2}{\mu_\sigma^2}\ne0 .
\tag{7}
\]
Thus the coefficient is nonzero even on the zero-pool branch. This is the analogue of the earlier sixteen-live moving profile with the genuine one-head affine band. No identity (7) is claimed for the silent fifth space.

The remaining four cases require further exclusion; the fixed numerator and the local profile are intended to reduce the actual causal arithmetic, not to assert closure from a dimension count.

## Replay

Shared input verification pins the prior exact reflected-origin and anchored mesh norm gates and the full-rank-four array obstruction. Small exact checks validate the census, the polynomial degree budgets and the pooled rank count. The causal and scalar/pure arguments are mathematical, not a newly compiled native Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
