# Pure balanced offsite twin with a second old/raw contact

Unlike [the disjoint pure-twin chart](../erk12-f12-single-raw-twin-pure-second-all-placements/), exactly **one additional nonterminal raw singleton** now shares an old evaluation clock \(y\). The nonunit off-old repeated raw clock \(r\) is distinct from \(y\). Ordinary weights at the old and the raw \(y\) are individually retained; the ordinary scalar weight of the offsite twin may pool to zero. Assume the same true F12 decoder, two independent lower primitives \(L_\alpha=XB_\alpha\) of degree at most five, independent grade-eight high onset, pure-moment, and graded/marked-unary identities as in the previous chart. The canonical first covariance and a nonzero pure balanced second deviation are assumed; the other four nonterminal scalar raw labels differ from the old evaluations. The conclusion is that a real order-twelve method of this form must be stage-reducible or fail one of the stated chart hypotheses. The obstruction does not require the contact to have a truthful primitive; the literal old-site decoder identities are sufficient.

## First transport at five nonterminal scalar labels

As before, the later twin is raw slot 5; slot 6 is the terminal. Agreement on \(F_{10}\) at the two copies allows one to represent their common outputs by the earlier copy. The five scalar labels \(s_i=c_i,\ i=0,\ldots,4\), are pairwise distinct. Exactly one of them is the old contact \(y\), so the monic old nodal polynomial \(K=XU_5\) vanishes there and not at the other four. The nonzero pure row is supported at the twin slots \(k,5\) with opposite entries. Its first transport \(\gamma=\eta N\) lives on slots \(0,\ldots,4\) and kills \(F_9\). If \(\gamma=0\), the actual twin rows are identical (the receiving rows, clocks and three primitive payouts coincide).

Otherwise the three marks give, exactly as in the disjoint case,
\[
 \gamma_i K(s_i) S_5'(s_i)=p(s_i),\qquad
 \gamma_i W_\alpha(s_i) S_5'(s_i)=h_\alpha(s_i),\qquad
 S_5(X)=\prod_{i=0}^4(X-s_i),                                     \tag{1}
\]
where \(p,h_x,h_y\) are affine. Now \(p(y)=0\), and \(p\equiv0\) is possible despite \(\gamma\ne0\).

First suppose \(p\not\equiv0\); after scaling \(p=X-y\). If \(\gamma_y\ne0\), define \(D_i=K(s_i)/p(s_i)\) away from \(y\), and define \(D_y\) by \(\gamma_yD_yS_5'(y)\) equal to the common nonzero scaling constant on the other four sites. Then \(D_i\ne0\) everywhere, \(K=Dp,\ W_\alpha=Dh_\alpha\) even **at the contact**, and \(\gamma D\) is the leading cardinal row. Thus an independent numerator gives exactly the [five-site obstruction](../erk12-f12-balanced-adjacent-twin-five-site-collision/) without division by \(K(y)\); zero pooled ordinary weight is allowed as explained in the [placement extension](../erk12-f12-single-raw-twin-pure-second-all-placements/). If both numerators are proportional to \(p\), all \(W_\alpha\) are proportional to \(K\) on the complete nonterminal block (including \(y\)). The original pure moments force both \(B_\alpha\) proportional to \(U_5-J_5\), contradicting their independence.

If \(\gamma_y=0\), (1) gives \(h_\alpha(y)=0\) for both, so both numerators are proportional to \(p\). Away from \(y\) the same proportional evaluations now hold. If they also hold at \(y\), there is the same lower-plane contradiction. Otherwise the grade-seven space contains a vector supported only at the raw contact singleton \(y\), whose raw weight is nonzero even if a scalar pool with the old site cancels. Equation (1) restricted to the other four sites gives \(\gamma_iK_i\) equal, up to scale, to their leading cardinal row. This is exactly the [four-site-plus-one-exception argument](../erk12-f12-balanced-adjacent-twin-exceptional-closure/): that proof only needs \(K\ne0\) on the **four other** labels. The contact is an ordinary earlier projected donor, not a new implicit tap. This rules out \(p\not\equiv0\).

## If the first transport is concentrated at the contact, compress a second time

For \(p\equiv0\), (1) and the four nonzero offsite \(K_i\)'s give \(\gamma=g\,\mathbf e_y^\mathsf T,\ g\ne0\). Every \(F_9\) vector is consequently zero at the raw \(y\). In particular all three genuine actuator vectors and \(K\) are zero there. The true unary identity then gives
\[
        \delta\coloneqq\gamma N=g N_{y,*},\qquad \delta F_8=0 .  \tag{2}
\]
Here \(N_{y,*}\) is a literal earlier raw receiving row, not a quadrature weight. It vanishes at raw \(y\), the later twin, and the terminal by strictness. If this raw row is zero then the raw \(y\) row is identical to the old \(y\) row. Indeed the raw decoder-row formula at \(y\) reduces to
\(\int_0^y D_{\rm old}-\sum_\alpha L_\alpha(y)q_\alpha\), which is the [literal old-site primitive identity](../erk12-f12-bad-x-regular-moving-high-head/). This covers both truthful and nontruthful old primitives, and the duplicate can be merged exactly.

For \(\delta\ne0\), let \(J\) be the other four nonterminal scalar slots. Their individually nonzero ordinary weights, except for the possibly vanishing twin pool, are \(\mu_i\); all \(K(s_i)\ne0\). The true \(F_8\) reads of \(K,W_\alpha\) and their first clock marks give
\[
 \delta_i K(s_i) =\frac{p_2(s_i)}{S_4'(s_i)},\qquad
 \delta_i W_\alpha(s_i)=\frac{h_{\alpha,2}(s_i)}{S_4'(s_i)},\qquad
 S_4(X)=\prod_{i\in J}(X-s_i),                                   \tag{3}
\]
with affine \(p_2,h_{\alpha,2}\) and \(p_2\not\equiv0\). This is the degree-one numerator on four sites with two vanishing moments, not the five-site formula with three moments. The principal submatrix on the four retained earlier-copy rows is strict. It computes the actual outputs on these coordinates for inputs through grade eight because the removed contact input vanishes there; for these same tests the removed contact **output** also vanishes (grade at most nine after the paid unary terms), the two twin outputs agree, and \(T^j\) kills the terminal. Thus the original moment identities \(\sum\mu_iT_i^j(Nf)_i=\sum\mu_iT_i^{j+1}f_i/(j+1)\) restrict to these four sites for \(f\in F_7,\ j\le4\), and \(f\in F_8,\ j\le3\). No restriction to four scalar labels is made for an unsupported grade.

**An independent affine numerator.** One independent \(h_{\alpha,2}\) implies \(p_2\ne0\) at all four sites. Define \(D_i=K(s_i)/p_2(s_i)\); then \(F_7|_J\) contains \(D\mathbb P_1\) and \(F_8|_J\subset D\mathbb P_2\) by (3). As a result the strictly lower retained matrix, conjugated by \(D\), maps \(1,t\) to quadratics \(Q_0,Q_1\) at the four values \(t=T/T_{\rm first}\). With \(w_i=\mu_i D_i\), the original \(d_jF_7\) give (2) in the [five-site lemma](../erk12-f12-balanced-adjacent-twin-five-site-collision/) for \(l=0,1,\ 1\le j\le4\). The first part of that proof, **before any use of \(Q_2\)**, forces \(m_1=\cdots=m_4=0\) (or four consecutive zero moments in the \(k=0\) branch). On at most four distinct nonzero supported sites this already contradicts Vandermonde. A \(d_4\) condition on a grade-eight input is not needed.

**Only proportional numerators.** As before a genuine exception is possible at most at one zero \(z\) of \(p_2\). At the deleted contact \(y\) all three payouts and \(K\) are zero. Therefore if the ordinary mass at \(z\) is zero or no actual grade-seven exception occurs, \(W_\alpha-d_\alpha K\) adds nothing to the original pure moments except at the terminal. Both lower polynomials again collapse. Otherwise there is a true coordinate source at \(z\in J\) of nonzero pooled ordinary mass, and a true source equal to \(K\) on the remaining three labels and zero at \(z\). Equation (3) restricted to these three gives \(\delta_iK_i\) proportional to their leading cardinal row; hence \(F_8\) there is contained in \(K\mathbb P_1\). In the [exceptional-donor proof](../erk12-f12-balanced-adjacent-twin-exceptional-closure/), the two grade-seven outputs are therefore affine on these three sites after dividing by \(K\). The one grade-eight output needed in the first chronology is automatically a quadratic on three distinct sites. All moment budgets in that proof are exactly the four grade-seven and three grade-eight rows justified above. Its first/second/later donor cases now apply verbatim; four consecutive zero moments are impossible already on these three sites with at least two nonzero weights. This excludes the last case.

The method's **unrestricted** minimum-stage problem is unchanged. This proof isolates the nested physical transfer \(\eta\mapsto\gamma\mapsto\delta\) and explains why the two scalar contacts do not supply enough independent chronological donors. It does not cover a raw repeat at the old contact itself, two different old contacts, or a nonpure deviation.

## Replay

    set -euo pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B projection.py | cmp - projection.log

The finite rational replay checks the support/projection identities at all twenty positions, including the different coincident scalar-mass cases. The general contradictions are the exact five- and four-site arguments linked above, not empirical conclusions from the replay.
