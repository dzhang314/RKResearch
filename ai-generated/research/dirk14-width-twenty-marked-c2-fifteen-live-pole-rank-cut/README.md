# The marked fifteen-row equality with a moving fourth-grade direction has three compulsory later ranks

**Rank necessity.** Consider an actual real ordinary 20-stage order-14 lower triangular tableau with \((e_6,e_7,e_{11})=(12,14,20)\) and \(\mathbf e_s\in E_7\). Suppose the actual terminal-zero signed space \(M_7^0\) is live on exactly fifteen physical rows, and \(F_4\) has a moving direction modulo its two unweighted clean axes \(U\). Then
\[
                               e_8\ge16,\qquad e_9\ge17,\qquad e_{10}\ge18.
\]
The [no-pole proof](../dirk14-width-twenty-marked-c2-fifteen-square-pairing/README.md) pays \(e_8\ge16\) for every invariant rank there. We cover **every actual live-pole case**, including repeats, and then obtain the two strict later increases uniformly. Neither the equality case without a moving fourth-grade direction nor the full width-twenty question is closed.

## 1. A genuine localized profile must contribute to the earlier weighted clean row

Write \(R\) for the fifteen actual live rows. The earned relation \(wL=-P\) there has an affine \(L\) with a live root \(\rho\) at one of the five interior Lobatto clocks other than \(a\). Set \(W=-P/L\), a degree-four polynomial with \(W(\rho)\ne0\), and put \(\alpha_i=w_i-W(\rho)\) on the pole fibre and zero on the other live rows. On \(R\), \(w=W(c)+\alpha\). Moreover
\[
                            E_6|_R=\mathcal P_6(c)+\mathbb R\alpha .
\]
Indeed the genuine pure trace \(w\mathcal P_2(c)\) reduces to scalar polynomials and \(\alpha\), because its factor on that local vector evaluates at \(\rho\); conversely \(w-W(c)\) actually supplies the local trace. The trace rank is eight, so \(\alpha\ne0\).

Lift \(\alpha\) to the genuine \(E_6\) and subtract the four actual nonterminal clean lifts to cancel those coordinates. Denote this vector by \(v\); its only possible support is the live pole and the terminal. Put \(m=\sum_{c_i=\rho,\ i\in R} b_i\alpha_i\). The true weighted Gram pairings against \(b(1-c)\mathcal P_6(c)\) set its scalar profile equal to \((m/\omega_\rho)H_\rho\), where \(\omega_\rho>0\) is the fixed Lobatto weight and \(H_\rho=xD/((x-\rho)\rho D'(\rho))\) is the fixed cardinal. In fact the physical functional is \(m(1-\rho)q(\rho)\) and the Lobatto rule realizes the same relation for \(H_\rho\) with \(m=\omega_\rho\). If \(m=0\), the profile would vanish, so the terminal-zero pure vector \(v\) would be a nonzero invariant direction independent of \(U\), contrary to the rank-two invariant pure cap. Therefore \(m\ne0\).

At the weighted proper clean row \(a\), the actual primitive of \(v\) has no pure correction through \(F_7\). The scalar primitive has value \((m/\omega_\rho)JH_\rho(a)\ne0\) by the [fixed ordered-pair primitive gate](../dirk14-width-twenty-marked-c2-lobatto-clean-axis-support/README.md). The terminal column is zero, and the triangular matrix cannot tap later rows. Thus at least one \(\alpha_i\ne0\) pole row strictly precedes \(a\) and contributes nontrivially. Moreover any pole row preceding \(a\) must have \(w_i\ne0\) by the [opposite clean-column gate](../dirk14-width-twenty-marked-c2-fifteen-clean-physical-chronology/README.md). These are actual triangular taps, not only constraints on pooled clocks.

## 2. Two local pole geometries are ruled out by chronology

Let \(U_r\) be the actual invariant signed core in \(M_6=\operatorname{Ann}E_7\). Outside the pole it is precisely the direct sum of supported sum-zero subspaces at the equal-clock groups. At the pole its local piece is the annihilator of \(1,w\), since these are the full local \(E_7\) profile on \(R\). In particular its pole members kill \(1,\alpha\). The one-exit head \(\eta\) is taken orthogonal to \(U_r\). The true ordinary multiplication satisfies \(bw\equiv\eta T(c)\pmod{U_r}\), \(\deg T\le3-k\).

If all pole \(w\) values are equal, \(\alpha\ne0\) is a nonzero constant there. The head \(\eta\in M_7^0\) kills the local \(\alpha\) trace, hence its pole pool is zero. Sum the original \(bw\) coupling over that pole; the result is \(w_\rho\sum b_i=0\). From \(m=\alpha_\rho\sum b_i\ne0\), it follows that \(w_\rho=0\) on the entire pole. This contradicts the actual earlier contributing nonzero-head pole row from §1.

Suppose next that the pole has exactly two distinct \(w\) values, one of them \(W(\rho)\). The class with \(\alpha\ne0\) has zero \(\eta\) pool, since \(\eta\) kills the local \(\alpha\) trace. The invariant signed core kills the sum on each of the two classes separately, because it kills both \(1\) and \(w\). Pool the original \(bw\) coupling on the \(\alpha\ne0\) class only. This gives \(w_*\sum_{\rm class} b_i=0\), while \(m=\alpha_*\sum_{\rm class}b_i\ne0\). Again \(w_*=0\), contradicting the earlier pole row from §1, which must have both \(\alpha_i\ne0\) and \(w_i\ne0\).

Thus the surviving pole is varying and has either at least three distinct \(w\) values, or exactly two with **both** \(\alpha\) values nonzero.

## 3. A nonzero quadratic condition removes a full adjoint dimension

For the varying pole the local profile rank is two. Let \(n_o\) be the number of different off-pole live clocks, and \(k=\dim U_r\). Counting the literal local core gives \(k=15-(n_o+2)\). Thus there are \(14-k\) distinct live clocks including the pole. Pair the genuine moving band \(\eta\mathcal P_{6-k}(c)\) of \(M_7^0\) with scalar \(\mathcal P_6(c)\) in \(E_6\). The pooled signed head has zero moments through \(12-k\), so it is a nonzero common scale times the barycentric vector on the \(14-k\) clocks. To see that the scale is nonzero, if every pool were zero then the head would vanish off pole by orthogonality to local sum-zero differences. At the pole it would kill both \(1\) and \(\alpha\), so belong to the local invariant core and vanish by the same orthogonal choice. In particular the pole mass \(m_\eta\) is nonzero.

Take a genuine \(g\in F_4\) with trace \(w\) on \(R\); it exists by the moving hypothesis. A member \(d\) of \(M_5\) has the form \(d=u+\eta Q(c)\), with \(u\in U_r\) and \(\deg Q\le4-k\), by advancing clock powers through \(M_6\). It kills the genuine grade-eight \(g^{\odot2}\). It also kills \(W(c)^2\) on \(R\): its core contribution is zero at each clock, and after pooling \(\eta\) the remaining scalar polynomial has degree \(\le8+4-k=12-k\). Subtracting these equalities and using \(d\cdot\alpha=0\) (since \(d\in M_7^0\)) gives the exact additional constraint
\[
                         \sum_{\rho} d_i\alpha_i^2=0 .
\]
It is nonzero as a functional on the five-dimensional space \(U_r+\eta\mathcal P_{4-k}(c)\). With at least three different \(\alpha\) values, the quadratic vector is not in the span of \(1,\alpha\), so it is nonzero on the actual local invariant core. With exactly two distinct nonzero values \(r,t\), the relation \(\alpha^2=(r+t)\alpha-rt\) holds on the whole pole. The functional there evaluates on \(\eta\) as \(-rt m_\eta\ne0\). Hence \(\dim M_5\le4\), or \(e_8\ge16\), covering the entire live-pole branch.

For completeness, in the two-value case the same constraint applied to \(bw\) gives \(T(\rho)=0\): the true pure cubic moment gives \(bw\cdot g^{\odot2}=0\), the pooled \(W^2T\) degree is at most \(11-k\), and \(bw\in M_6\) kills \(\alpha\). Thus each of the two classes has zero pooled \(bw\). Since \(m\ne0\), exactly one class has \(w=0\) and nonzero ordinary pool. Its ordinary pool is the fixed \(\omega_\rho\), by comparing \(\sum_R bW(c)\) with \(\sum_R bw=0\) exactly as in the cyclic packet. All its rows follow \(a\), and some row of the other class precedes \(a\) with nonzero aggregate tap. For \(k=0\) both classes are singleton rows, giving strict chronological separation of the individual zero-weight and positive-weight pole partners. For repeats this is only a statement about class pools and existence of an earlier physical tap.

Finally the original \(D_1,D_2\) vanish and the genuine \(D_3\in M_3\) is retained. As in the [marked ingress](../dirk14-width-twenty-marked-c2-core-coupling-lobatto/README.md), no equality of consecutive \(M_3,M_4,M_5\) is possible: equality makes the shared space invariant under the reflected lower triangular operator and clock. The legitimate causal quotient kills the cubic discrepancy, yet the reflected scalar \(Yb\) survives since the removed subspace has zero summation and \(\sum Yb=1/2\). The first proper quotient read would require the same diagonal to equal \(y/2\) and \(y/3\) at nonzero \(y\). Thus \(\dim M_4\le3,\dim M_3\le2\), both for the live-pole argument here and for the no-pole precursor, which proves the stated ranks.

## Replay

Both exact modes check the literal local-rank count, pooled degree budgets, and the nonzero quadratic tests for the two remaining pole geometries. The real invariant Gram and actual triangular chronology are argued above. No path assumes nonnegative individual ordinary weights, a prescribed numerical clock ordering, or invertible stage diagonals.
