# The pure adjacent offsite twin has a first-clock resultant before any raw fit

This is a different 12+7 architecture from the moving-earlier-contact 19/11 witness. There is **no** old/raw clock contact: instead, the last two nonterminal raw rows have the same off-old clock, and the first adjoint is supported only on them with opposite entries. Unlike a clock-polynomial first adjoint, this allows the two normalized responses at that clock to differ. The [earlier single-raw-twin exclusion](../erk12-f12-single-raw-twin-nonpure-second-cap/) expressly treats a **nonzero pooled** first-adjoint deviation. Here the pooled deviation is *zero*; the pooled **ordinary** weight may be zero or nonzero.

For clarity, we work with the actual two-lower-mode, one-higher-mode F12 attachment of the [real moving old bank](../erk12-f12-bad-x-regular-moving-high-head/), with canonical raw column sums. We take its scalar rule through degree eleven, exact lower pure moments through degree five, the genuine marks on the low and high payouts, and genuine marked/unary transfer as chart hypotheses. The argument below excludes the zero ordinary pool for every such two-independent-lower-mode old bank. For a nonzero pool it supplies an old-moment gate, excluding **every** raw mesh and signed split of this type on the pinned moving head, not every possible old bank. It uses no clock-polynomial assumption on the first adjoint and does not raise an unrestricted stage bound.

## Six raw labels on seven literal slots

Write the chronological raw labels \(c_0,c_1,c_2,c_3,r,r,1\), the first five distinct and off all old labels and the terminal, with all seven individual output weights nonzero. The six old quadrature labels are the roots of \(K=XU_5\), where \(U_5\) is monic of degree five; all old output is supported on those labels. Write \(T=1-X\). The raw matrix \(N\) is strict. The weighted row
\[
 \boldsymbol\eta\coloneqq\boldsymbol\lambda\operatorname{diag}(T)N
                 -\tfrac12\boldsymbol\lambda\operatorname{diag}(T^2)
\tag{1}
\]
is zero except for \(\eta_4=-\eta_5\ne0\). The two true degree-at-most-five lower primitives are \(L_\alpha=XB_\alpha\), with \(B_x,B_y\) linearly independent and of degree at most four. Their raw values \(W_\alpha\) have the physical pure moment identities
\[
  \sum_i\lambda_i c_i^j W_{\alpha,i}=\int_0^1 X^j L_\alpha(X)\,dX\quad(0\le j\le5).
\tag{2}
\]
Keep all six genuine scalar/primitive sites; never divide by the paired ordinary weight until it is known to be nonzero.

Here are the tree inputs used below. In the cumulative original raw discrepancy spaces \(F_n\), the bush \(K\) and two lower payout vectors \(W_x,W_y\) occur at grade seven; the third payout is earned at grade eight. Clock marks carry \(F_n\) into \(F_{n+1}\) after the paid bush corrections, and the unary recurrence adds \(N F_n\) after the earned primitive and bush terms. Order twelve gives \(\boldsymbol\eta F_{10}=0\). The direct scalar and original lower/high marks annihilate the actual primitive/bush terms, so
\[
 \boldsymbol\gamma\coloneqq\boldsymbol\eta N,\qquad
 \boldsymbol\gamma F_9=0 .
\tag{3}
\]
Also \((\boldsymbol\lambda T^jN-\boldsymbol\lambda T^{j+1}/(j+1))F_7=0\) for \(1\le j\le4\); here row times a clock power means entrywise weighting. These are original marked/unary conditions, not adjoint polynomials assumed at the repeated label. The marked-unary derivation is spelled out in [the original earlier-contact recurrence](../erk12-f12-bad-x-order11-cubic-gate/) and [the true reverse-band argument](../erk12-f12-cubic-adjoint-reverse-band-cap/). Only the stated grade inclusions are needed; in particular the latter reference's six-distinct-clock rank conclusion is not used. Every \(F_{10}\) vector has the same value at the two copies, as do the two lower and upper payouts used in the chart.

Write \(\Lambda=\lambda_4+\lambda_5\), \(v=1-r\). The last two columns of (1) give
\[
 \eta_5=-\lambda_5v^2/2,\qquad \lambda_5 N_{54}=\Lambda v/2 .
\tag{4}
\]
Both equations are on the literal matrix.

## A zero ordinary pool either repeats a row or collapses the lower plane

If \(\Lambda=0\), then \(N_{54}=0\). By (3), \(\gamma\) is supported only on the first four raw stages. If \(\gamma=0\), their two receiving rows of \(N\) are equal. The two clocks and all three primitive payouts also agree. Thus the actual twelve old columns of the two RK rows agree by the raw-row construction (integrated decoder minus earlier taps plus the three primitive corrections), so these are identical stages, not a genuine 19-stage solution. They can be merged exactly, preserving all tree weights.

If \(\gamma\ne0\), its three reads on \(X^jK,\ 0\le j\le2\), determine \(\gamma_iK(c_i)\) up to a nonzero common multiple as \(1/\prod_{k\ne i,\,k<4}(c_i-c_k)\) on the first four nodes. Its same three reads on \(W_\alpha\) force \(W_{\alpha,i}=d_\alpha K(c_i)\) there. In (2), the twin drops from the ordinary sums. The scalar quadrature similarly evaluates \(X^jK\) through \(j=5\), with no old contribution. Subtract the two identities at successive powers to eliminate the single terminal correction. For both lower primitives the result is
\[
 \langle B_\alpha-d_\alpha U_5,\mathbb P_4\rangle=0,\qquad
 \langle f,g\rangle\coloneqq\int_0^1 X(1-X) f(X)g(X)\,dX .
\tag{5}
\]
The orthogonal complement in \(\mathbb P_5\) is spanned by the monic Jacobi polynomial \(J_5\). Each \(B_\alpha\) is consequently a multiple of \(U_5-J_5\), contradicting the independence of the two lower primitives. This treats every sign of \(\lambda_4\) at zero pooled mass.

## A nonzero ordinary pool: reduce the first transported row, not the ordinary weights

Now (4) gives \(\gamma_4=\eta_5N_{54}=-\Lambda v^3/4\ne0\) and \(\gamma_5=\gamma_6=0\). Use the five active scalar sites \(s=(c_0,c_1,c_2,c_3,r)\), with \(S_5=\prod_i(X-s_i)\). On these coordinates (3) has three vanishing moments each for \(\gamma K,\gamma W_x,\gamma W_y\). The five-site interpolation formula therefore gives affine \(p,h_x,h_y\), with \(p\not\equiv0\), such that
\[
 \gamma_i K(s_i)=\frac{p(s_i)}{S_5'(s_i)},\qquad
 \gamma_iW_{\alpha,i}=\frac{h_\alpha(s_i)}{S_5'(s_i)},\qquad
 p(s_i)W_{\alpha,i}=h_\alpha(s_i)K(s_i).
\tag{6}
\]
The last relation does not divide by \(p(s_i)\). Multiplying it by the pooled scalar mass, and using (2) and genuine scalar moments with the terminal-killing factor \(1-X\), yields four old-only equations per lower mode:
\[
     \langle p B_\alpha-h_\alpha U_5,\ X^j\rangle=0
             \qquad(0\le j\le3).
\tag{7}
\]
Precisely, tests \((1-X)X^j p(X)\) on \(W_\alpha\) use degree at most five, and \((1-X)X^j h_\alpha(X) K(X)\) uses scalar degree at most eleven.

For the certified head, the first three equations for the \(x\)-mode have an invertible submatrix on \(p_0,h_0,h_1\). Hence \(p\) cannot be constant and can be normalized to \(p=X-z\). The same three equations fix \(p,h_x\) and give \(h_x(z)\ne0\) (see **verify.py**). Only these nonzero guards are needed below, not an assumed exact equality between \(z\) and an old clock. If \(p\) vanished at a raw site, (6) would give \(h_x(s_i)K(s_i)=0\), impossible. Thus define the five actual nonzero values
\[
 D_i\coloneqq K(s_i)/p(s_i).
\tag{8}
\]
The two genuine grade-seven vectors \(K=D p,\ W_x=D h_x\) span \(D\mathbb P_1\) on the nonterminal sites because \(p,h_x\) are independent. The repeated copy is included at its common value. Equations (6) now give \(\gamma_iD_i=1/S'_5(s_i)\) up to the scale used to make \(p\) monic. On five scalar sites the kernel of this row is exactly \(D\mathbb P_3\).

## The first chronological donor must be a common root

The spaces \(F_9,F_8\) have constant values on both copies by (1)–(3). Project them to the five nonterminal scalar labels. Since \(\gamma F_9=0\), \(F_9\subset D\mathbb P_3\). Because \(F_8\) and its clock mark lie in \(F_9\), \(F_8\subset D\mathbb P_2\): otherwise a cubic and its product by \(T\) would both reduce to cubics on five distinct points. Let \(\bar N\) be the strictly lower five-by-five matrix from the four earlier nodes and the **earlier** twin receiving row. The true unary operation, after the paid grade-eight primitive/bush additions are subtracted, sends both \(D\) and \(TD\) to \(F_8\); it has the same value on the two copies. Thus there are quadratic-or-lower polynomials \(Q_0,Q_1\) in the reflected clock with
\[
 \bar N D=D\,Q_0(T),\qquad \bar N(TD)=D\,Q_1(T),\qquad
            Q_0(T_0)=Q_1(T_0)=0 .
\tag{9}
\]
The required common root follows from the first raw receiving row having **no earlier raw donor**, not from a projected matrix with noncausal taps. The raw terminal never enters these equations: it is last, and all other terminal contributions to the moment rows below are multiplied by a positive power of \(T\).

Write \(\mu=(\lambda_0,\lambda_1,\lambda_2,\lambda_3,\Lambda)\) for the five ordinary masses. Put \(m_j=\sum_i\mu_iD_i T_i^j\). The genuine original \(d_jF_7\) equations yield
\[
 \sum_{k=0}^2 (Q_l)_k m_{j+k}=\frac{m_{j+l+1}}{j+1},
                   \qquad l=0,1,\quad 1\le j\le4 .                \tag{10}
\]
In (10) replacing the two twin outputs by their common value is justified by \(N(D\mathbb P_1)\subset F_8\), not by canceling the two ordinary weights. In fact all required moments are already determined by the old bank. With \(h=h_x\), scalar quadrature on \(K\) and the true pure moments for \(L_x\) give
\[
 \begin{aligned}
 k_j&\coloneqq\int_0^1 K(X)(1-X)^j\,dX,\\
 m_j&=\bigl[\int_0^1L_x(X)(1-X)^j\,dX-h'k_j\bigr]/h(z)
                                      &&(1\le j\le5),\\
 m_6&=(1-z)m_5-k_5 .
 \end{aligned}                                                      \tag{11}
\]
Indeed \(K=(X-z)D,\ W_x=hD\) on all five active sites and these tests kill the terminal; (11) does **not** use scalar degree twelve.

Using just \(j=1,2,3\) in (10) gives an invertible three-by-three moment system. Its two required quadratics on the pinned real bank have resultant \(0.00495536106476\pm3.52\cdot10^{-16}\), disjoint from zero. They cannot share **any** root, contradicting (9). This exclusion varies every off-old raw node, every ordinary split, and all causal taps on the specified fixed old bank. Neither a floating root search nor a trial raw construction is involved.

For other old banks, equations (7), (9)–(11), and the fourth row of (10) are inexpensive filters before a raw-mesh search. Once a true first clock \(T_0\) is found, the next physical clock must also be a root of \(Q_1-T_0Q_0\), since only the first raw donor can contribute there. An old rank drop, another contact, a more complex adjoint support, an interleaved/moved repeated pair, or dark ordinary weights is not excluded by this packet. No unrestricted order-twelve existence or lower bound is claimed.

## Replay

    set -euo pipefail
    sha256sum -c MANIFEST.sha256
    RK_RESEARCH_DIR=/path/to/RKResearch/ai-generated/research python3 -B verify.py | cmp - verify.log

The checker uses python-flint and the original real interval from the certified old bank, not a rounded proxy for the tableau.
