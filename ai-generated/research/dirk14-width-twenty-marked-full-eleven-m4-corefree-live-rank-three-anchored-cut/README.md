# M4-double live rank three: the anchored scalar bank and the missing invariant cut

**Scoped theorem.** In the original real ordinary width-twenty order-fourteen chart
\[
                 (e_6,e_7,e_8,e_9,e_{10},e_{11})
                    =(13,15,16,17,19,20)
\]
with zero reverse invariant core, \(C(2)\), live numerical \(q\)-pools and forward invariant rank three, the true earliest-pivot invariant projection cannot have quadratic primitive discrepancy for every anchored scalar input of degree at most five. Thus in a surviving chart at least one genuinely missing invariant input at a nonzero numerical clock must contribute a cubic projected primitive discrepancy. In particular, when there is at most one nonterminal ordinary weighted clean, the only remaining possibility has invariant \(F_4\) of rank two, \(f_5=4,\ F_5\cap U=F_4\), and a single nontrivial scalar evaluation cut at a nonzero clock. The same conclusion on the cut holds with two cleans whenever \(F_4\subset U\) is invariant of rank two. The nontrivial cut is not excluded here.

## 1. A numerical moving mark needs no whole grade-five refund

Use the [M4 common flag](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md), including the actual invariant core \(U\subset F_6\) of rank three, its true bands
\[
        F_6=U+h\mathcal P_2,\qquad F_7=U+h\mathcal P_3,
\]
and lower caps \(F_4\subset U+h\mathcal P_0,\ F_5\subset U+h\mathcal P_1\). Here \(h\mathcal P_j\) means evaluation of head times the indicated scalar polynomials on the actual clocks. Project along \(U\) with the actual earliest local pivots, writing \(\pi\) for the quotient map, \(E\) for zero reinsertion into the retained coordinates, \(Q=I-E\pi\) for the omitted component, and
\[
           T=\pi AE,\qquad \beta=\pi\mathbf1,\qquad g=\pi h .
\]
All nonzero bases are normalized to one; the projection commutes with \(C\), and the retained matrix is lower triangular. All these constructions are on the original tableau; no order of a smaller tableau is asserted. Since the clock-polynomial head band \(g\mathcal P_3\) has rank four, its polynomial coefficients are unique.

For \(u\in U\), the coefficient of \(x^3\) in the projected head multiplier of \(\pi Au\in g\mathcal P_3\) defines a linear functional \(\lambda\) on \(U\). It vanishes on \(F_5\cap U\). For any scalar polynomial \(p\), the true primitive error decomposes as
\[
        T(\beta p)-\beta Jp
          =\pi(Ap(\mathbf c)-(Jp)(\mathbf c))-\pi A Q p(\mathbf c),
          \qquad (Jp)(x)=\int_0^x p(t)\,dt .
\]
For \(\deg p\le5\) the first term is in \(g\mathcal P_2\); for \(\deg p\le6\) both terms are in \(g\mathcal P_3\). Consequently the coefficient of \(x^3\) in the degree-five discrepancy is exactly \(-\lambda(Qp(\mathbf c))\).

Suppose that \(\lambda(Qp(\mathbf c))=0\) whenever \(p(0)=0,\ \deg p\le5\). The actual array then has the laws
\[
\begin{aligned}
T(\beta p)-\beta Jp&\in g\mathcal P_2
                  &&(p(0)=0,\ \deg p\le5),\\
T(\beta p)-\beta Jp&\in g\mathcal P_3&&(\deg p\le6),\\
T(g\mathcal P_2)&\subset g\mathcal P_3 .
\end{aligned}
\tag{1}
\]
The last law follows from \(E\pi(hR)=hR-Q(hR)\in F_6\) for every \(\deg R\le2\). On the two-dimensional space \(g\mathcal P_1\), the cubic coefficient of its actual image under \(T\) is a single linear functional. Its kernel contains a nonzero \(w=gR(C)\), \(\deg R\le1\), with \(Tw\in g\mathcal P_2\). This is a **numerical projected mark**, not a claim that its zero reinsertion lies in \(F_5\). It pays the complete lower-array property required in the chronological calculations.

In particular for any anchored \(p\) of degree at most five and any real multiple of this \(w\), the commutator \(CT-TC-T^2\) on \(\beta p+a w\) belongs to \(g\mathcal P_3\). Indeed \(Jp\) is anchored of degree at most six, \(xp\) has degree at most six, \(Cw\in g\mathcal P_2\), and the first projected error is quadratic; expand using (1) and \(xJp-J(xp)=J^2p\).

## 2. At most one original zero-base residual, even for missing refunds

The local characterization of \(U\) in the common flag is independent of the fifth refund: it is the direct sum of the literal joint-zero axes \(K\) and the full local \(q\)-kernels on ordinary-zero dirty physical coordinates. Here \(k=\dim K\ge1\), since the genuine nonzero cubic pure space \(F_3\) lies in \(K\). The full-refund case \(U\subset F_5\) is already excluded by the [rank-three completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-full-refund-complete/README.md); assume henceforth that it fails.

The actual retained local trace is spanned by \(\beta,g\): the original \(E_7\)-trace is full at each label, as its localized annihilator in \(q\mathcal P_4\) would vanish at at least twelve other dirties. Thus at most two retained coordinates occur per label, every zero base has nonzero head, and every pair of base-live peers has unequal normalized heads. At least thirteen nonzero numerical \(q\)-pools each have a retained base-live dirty coordinate, by the localized \(qE\)-pairing with \(\pi\mathbf1\). In particular there are at least twelve distinct nonzero dirty base-live labels. The terminal is untouched, last and clean; among the sixteen retained nonterminal coordinates, at most three are extras beyond the first base-live witness of their respective labels.

If there are two nonterminal weighted cleans, fourteen retained nonclean coordinates contain the at least thirteen required base-live dirty coordinates. This gives at most one zero-base residual. With at most one clean, the invisible quartic contrast instead gives \(F_4\subset U\), with \(F_4\) supported on \(K\) and at most one actual root fibre of \(L\) for \(d=qL(C)\), \(\deg L\le1\), \(L\ne0\).

Suppose in this latter case there are two genuine zero-base residuals. They have distinct labels by local rank. Each comes from a local ordinary-zero dirty block with zero \(q\)-sum, contributing at least one nonliteral invariant direction. Since \(\dim U=3,\ k\ge1\), necessarily \(k=1\) and each block consists of precisely two ordinary-zero dirty rows with opposite nonzero \(q\)-entries. Thus \(U=K+\mathbb Ru_v+\mathbb Ru_{v'}\), the two nonliteral directions being the indicators of these pairs. The bound on \(F_4\)'s support and its rank at least two imply that its rank is two and that it is exactly \(K+\mathbb Ru_v\), where \(v\) is the sole root of \(L\), after interchanging labels if needed. In particular \(F_4\) is invariant. The true outgoing two-detector gives \(f_5\ge4\). The [genuine pure generator identity](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-four-mask-high-labels/README.md#2-the-highest-live-label-ledger)
\[
           F_5=F_4+CF_4+AF_4+\mathbb R(Ac^{\odot4}-c^{\odot5}/5)
\]
and \(AF_3\subset F_4\), \(\dim F_3=1\), give \(f_5\le4\). Thus \(f_5=4\). As \(U\not\subset F_5\), the intersection \(F_5\cap U\) equals \(F_4\); the moving projection is the whole two-dimensional \(g\mathcal P_1\). In particular there is a genuine \(f\in F_5\) of the form \(h+u,\ u\in U\). The head has unequal values on the two physical rows supporting \(u_v\), because their projected zero-base head is nonzero. The local \(q\)-pairing \(\sum_i q_i (u_v)_i h_i\) is therefore nonzero. Every \(U\)-component has zero such pairing on this indicator pair. Consequently \(q\cdot(u_v\odot f)\ne0\), contrary to the true grade-nine product \(u_v\odot f\in E_9\). This is a contradiction. Thus at most one zero-base residual occurs, independently of the missing fifth refund.

A second local fact is unchanged: any base-live peer of a genuine zero-base residual is dead-head. Indeed the local projection eliminates the full ordinary-zero dirty \(q\)-kernel, leaving a zero-base coordinate precisely when the \(q\)-sum on that block is zero. Any other peer is an untouched ordinary-weighted coordinate. The true \(b\odot h\in q\mathcal P_4\) vanishes at a physical supporting ordinary-zero dirty, so its multiplier vanishes at that common label, forcing the unchanged weighted peer to have zero head. This does not use \(U\subset F_5\).

## 3. Exact transfer of the anchored array chronology

The remaining fixed data are also independent of the fifth refund. The terminal card is \(gR_3=\beta xD\) on dirties, \(D=L_7'/56,\ \deg R_3\le3\), with \(L_j\) the shifted Legendre polynomial normalized by \(L_j(1)=1\). For an actual proper weighted clean \(r\), its head is zero, its clock a proper root of \(D\), and its physical diagonal is nonzero; its retained column is the scalar primitive of a normalized \(xD/(x-r)\) plus a cubic head multiplier. The [rank-four complete proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-four-complete/README.md) verifies the nonzero ordered primitive values at every proper root of \(D\), including \(r\) itself.

For the true degree-eight strip, the argument in §2 of the [rank-three projected-refund proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-projected-visible-refund/README.md) uses only \(F_6,F_7\), the actual terminal card, and \(E_8=E_7+CE_7\). Multiplication of the terminal card by \(C-I\) gives \(E_8=\mathcal P_7(\mathbf c)+U+h\mathcal P_4\). The latter two summands are genuinely in \(F_8\) by \(C^2F_6\subset F_8\). The remaining scalar part of a pure vector is zero at origin and orthogonal to \(\mathcal P_5\) by ordinary order through fourteen. Hence
\[
                      F_8\subset U+h\mathcal P_4+
                                        \mathbb R(L_6+L_7)(\mathbf c).
\tag{2}
\]
All scalar degree-seven and marked inputs needed below have their omitted corrections in \(AU\subset F_7\). At every retained proper same-clock pair, the fixed card or the clean role gives a proper root of \(D\); at such a root \(L_6+L_7=2xL_7\ne0\). Thus the exact grade-eight comparison is paid even without any grade-five refund.

We now apply the original rank-three chronological calculations with (1), the numerical \(w\), these fixed cards and (2). To check that the weaker input law suffices, the relevant probes and roles are as follows.

* In the [generic uninterrupted-six proof](../dirk14-three-head-generic-uninterrupted-six-stop/README.md) the live-head and explicit-fifth probes are positive powers and \(xV_4\), where \(V_j\) is the hull of the first \(j\) proper debuts. The donor moment recurrences test positive powers and the exact sixth equations use \(xV_4,xV_5\) and the origin-anchored head interpolants \(W,xW\). Thus all required scalar polynomials of degree at most five are anchored.
* The [zero-base chronology](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-zero-base-chronology/README.md) uses the degree-six detector \(xV_3\mathcal P_2\), the anchored \(xV_3,xV_4\) commutators, and the matched inputs with scalar parts in \(x\mathcal P_5\). Its sole early residual proof uses \(x^jV_3,\ j=1,2,3\), plus the effective-head interpolant \(W_4(0)=0\) of the [origin endpoint](../dirk14-sixteen-live-noninvariant-origin-complete/README.md). Its later residual and swaps use \(xV_4,xV_5,W,xW\) and the interpolant of the numerical mark \(w\) with origin value zero. Their commutator and indicated marked images are all paid by (1). The elementary repair of a zero-base later peer is a clock-commuting lower triangular similarity, preserving these numerical laws. In particular it does not require the mark's preimage to belong to a true grade-five space.
* The [silent residual closure](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-silent-residual-closure/README.md) uses the same anchored donor hulls and remainders and compensated scalar parts in \(x\mathcal P_4\); if the mark is silent at a gap, its interpolated scalar is anchored. Its §3 proper-clean chronology follows from the first-three live, fourth live or explicit, and explicit fifth conclusions and the actual nonzero clean-card primitives above. Its physical §4 description of the sole visible future-fifth mixed pair is not imported: the following [sole-residual complete proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-sole-residual-complete/README.md) uses only the dead-head weighted peer, actual explicit fifth and residual, first four uninterrupted live donors, and absence of another extra before sixth. It keeps the actual residual tap and uses the exact \(x\,dx\) quadrature through degree five, \(xV_4,x^2V_4\), and anchored scalar/mark interpolants. These are all (1). No projected indicator is required to be a genuine grade-five vector.
* In the [multiple-chronology proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-multiple-chronology/README.md), replace only the at-most-one original zero-base proof by §2 above. Its universal two-extra prefix uses the grade-six inputs \(p\in x\mathcal P_5\) compensated by a head times the two-root hull, the anchored \(xV_4\) primitive and then \(xH_3,x^2H_3\) for an actual early extra or the anchored interpolant of \(w\) for a late visible extra. The second-extra stop after an uninterrupted fifth uses the genuine degree-eight strip (2); its degree-five scalar comparisons remain anchored. The same applies to the [three-pair endpoint](../dirk14-fourteen-live-three-mask-zero-clean-complete/README.md), [proper-repeat endpoint](../dirk14-sixteen-live-noninvariant-proper-repeat-complete/README.md) and [two-pair endpoint](../dirk14-fifteen-live-noninvariant-two-pair-complete/README.md): use their numerical comparisons, not their old signed-pool or mask premises. Their positive-power quadratures and scalar head interpolants are anchored; in the final silent own-fifth alternative the scalar remainder is modulo \(xV_5\) and remains anchored. The adjacent zero-tap swaps in the multiple-chronology proof preserve (1)–(2). Its final same-clock similarity used to produce a two-extra contradiction invokes the universal two-extra gate, which does not require the original zero-base count.
* Finally the [full rank-three refund completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-full-refund-complete/README.md) excludes the remaining silent-gap/own-fifth coupling. Its compensated grade-six kernel has scalar part in \(x\mathcal P_5\); the degree-five interpolant \(P\) of the mark explicitly satisfies \(P(0)=0\). Its last quartic pencil and fixed-terminal determinant are unchanged. The nonzero same-clock tap is the actual numerical tap, not an original hidden-stage condition.

Thus none of these numerical contradictions requires improved primitive error for \(p=1\). Every degree-five commutator and marked comparison is available from (1), and every degree-eight comparison from (2). The original local count, dead-peer property and actual weighted clean cards were paid independently. They exclude the assumed anchored quadratic bank.

## 4. Consequences for the surviving missing directions

Since \(Q\) commutes with the clock, the scalar functional \(\lambda(Qp(\mathbf c))\) is a sum of scalar evaluations at the at most three numerical labels of \(U\). If there is no nonzero coefficient at any nonzero label, it vanishes on all anchored polynomials. The result above shows that such a coefficient is necessary; conversely any such coefficient is detected by positive powers of degree at most three, by Vandermonde at these distinct nonzero labels.

For at most one nonterminal weighted clean, the invisible quartic contrast gives \(F_4\subset U\). If \(f_4\ge3\) then \(F_4=U\subset F_5\), already impossible. If \(f_4=2\) but \(F_4\) is not invariant then \(F_4+CF_4=U\subset F_5\), also impossible. Thus \(F_4\) is invariant of rank two. The outgoing two-detector and generator identity above give \(f_5=4\). As the full refund is impossible, \(F_5\cap U=F_4\) and the moving projection is the whole \(g\mathcal P_1\). The same conclusion follows with two cleans when \(F_4\subset U\) is invariant of rank two.

The quotient \(U/F_4\) is now an actual one-dimensional clock-invariant space, with a numerical clock \(\sigma\). The omitted scalar component on this quotient is \(p(\sigma)[Q\mathbf 1]\). Since \(\lambda\) kills \(F_4\),
\[
                        \lambda(Qp(\mathbf c))
                                  =p(\sigma)\lambda(Q\mathbf1).
\]
By the anchored obstruction both \(\sigma\ne0\) and \(\lambda(Q\mathbf1)\ne0\) are necessary. The scalar degree-five quadratic law holds exactly on the evaluation cut \(p(\sigma)=0\). If the remaining local invariant direction can be represented by an original vector supported strictly after four distinct retained live-head rows, then \(\pi Au\) vanishes at those rows by lower triangularity of \(A,\pi\); its cubic multiplier is zero, contradicting this nonzero \(\lambda\). Thus even this late representative is impossible. No other chronological placement of the nonzero missing cut is excluded here. In particular neither the general rank-three visible quartic case with two cleans nor the lower invariant ranks are closed.

## Replay

This is a mathematical scope reduction using manifest-pinned exact endpoints, with no new arithmetic eliminant. The shared verifier checks the original receipts. No whole-tableau Lean certificate or unrestricted lower-bound increase is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
