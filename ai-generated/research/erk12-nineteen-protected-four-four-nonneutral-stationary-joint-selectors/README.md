# Two localized inputs require at least four distinct successor abscissae

**Theorem.** Assume the [stationary nonneutral four/four hypotheses and adjusted score definitions](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md) on the original real nineteen-stage order-twelve explicit tableau. Let the two positive fixed failures occur at physical stages \(j_0<j\), with forward abscissae \(a_0,a\). For **every** unscored \(a\)-stage \(i\) with \(\widehat b_i=0,\rho_i\ne0\),
\[
              \min(i,j_0)\le11 .
\]
More precisely the two [localized sixth-grade vectors](../erk12-nineteen-protected-four-four-nonneutral-stationary-localized-sixth/README.md#two-different-genuine-sixth-grade-inputs), one starting at \(i\) and one at \(j_0\), have nonzero first-advance canonical quadrature weights on a **union of at least four distinct reflected abscissae**. At equality 11, of the six physical slots 12 through 17 precisely four are canonical scores at different abscissae; the other two are the later of \(i,j_0\) and \(j\). In addition the specific chronology \(j_0=13, j=14\) is impossible, with no condition on \(i\). These are not an unrestricted stage-count improvement.

## A two-dimensional space of moments survives two shared constraints

Write \(A_*=1-a\), \(B_*=1-a_0\). Select the two normalized vectors in the cited proof: first the true mixture of the unscored \(i\) and the scored \(j\), including its stage-18 correction, and second the earlier-failure vector starting at \(j_0\), also with its required correction. Denote the corresponding interval endpoints by \(D=A_*,B_*\), respectively. For each vector the first advance has degree-four quadrature for \(dy\) on \([0,D]\), with actual physical weights \(\widehat b_k(A\mathbf v)_k/(\mathbf b^\top\mathbf v)\). Write \(W_{y,D}\) for their sum **only over canonical stages of reflection \(y\)**, i.e. those with \(\omega_k\ne0\). Here \(p(y)=P(1-y)\) is nonzero on every canonical score. A different physical zero-amplitude score with that same numerical reflection is not included in this sum.

After the earlier input, all adjusted noncanonical scores can only have reflections \(0,A_*,B_*\): the only zero-amplitude origin score was physical 1. In particular the *farther source* may enter the earlier input's quadrature. If it is \(j_0\), its adjusted score is nonzero, but its reflection is \(B_*\); if it is \(i\), its adjusted score is zero. Neither is counted as a canonical slot. Thus
\[
 H(y)\coloneqq y(y-A_*)(y-B_*)
\]
removes *all* possible noncanonical contributions from both quadratures, including the farther source and all earlier scores in the same fixed fibre. For \(k=0,1\),
\[
       \sum_y y^k H(y)W_{y,D}=\int_0^D y^kH(y)\,dy .
\]
No term has been discarded merely because a canonical score shares a clock with an endpoint: multiplication by \(H\) also correctly gives zero on that term. Both identities are within the degree-four budget.

Let \(N\) be the number of different reflections supporting at least one nonzero \(W_{y,D}\), and regard the two columns \((W_{y,D})_y\) as vectors on precisely these \(N\) labels. Their images under the two displayed moment functionals are independent since
\[
 \det\biggl(\int_0^D y^k H(y)\,dy\biggr)_
    {\substack{k=0,1\\D=A_*,B_*}}
       =\frac{A_*^3B_*^3(A_*-B_*)^3}{120}\ne0 .
\]
The vectors themselves are therefore independent. The genuine grade-seven constraints on both first advances give the two common zero rows \((p(y))_y\) and \((yp(y))_y\). Since the moment image has rank two, already \(N\ge2\), and these zero rows have rank two on the \(N\) labels: a two-column minor is \(p(y)p(z)(z-y)\ne0\) for any two different labels. Thus both independent columns lie in a kernel of dimension \(N-2\), proving \(N\ge4\). It need not be the same individual stages that contribute to both columns.

Strict triangularity puts the four or more labels after \(\min(i,j_0)\). Stages 18 and 19 are not canonical, so they all need actual slots by 17. The farther source and \(j\) also lie strictly after the earlier source and by 17, and are separate noncanonical physical slots. Hence \(17-\min(i,j_0)\ge4+2\). At equality every remaining slot and every numerical label among the four are accounted for. In particular the equality case cannot have an additional adjusted zero score or a second unscored raw after physical 11 besides the two specified slots.

## Excluding the adjacent fixed failures 13,14

Suppose \(j_0=13,j=14\) and use the **earlier-failure** input, whose endpoint is \(B_*\ne A_*\). Its first advance needs three distinct nonzero canonical pools by the previous theorem. Only physical 15,16,17 remain available for them. The only noncanonical first-advance scores after 13 are at 14 and 19, of reflections \(A_*\) and 0. Let their normalized weights be \(D_A,D_0\). The degree-four first quadrature and its two canonical zero rows determine
\[
 D_A=\frac{\int_0^{B_*}yp(y)\,dy}{A_*p(A_*)},\qquad
 D_0=\frac{\int_0^{B_*}p(y)\,dy-D_Ap(A_*)}{p(0)} .
\]
The known cubic is nonzero at both fixed endpoints in these fractions. Both the old nonzero primitive and the new computation below give \(D_A\ne0\) for all 20 ordered choices here.

Let \(G\) be the monic cubic whose roots are the three canonical reflections at stages 15–17. For a polynomial \(f\) of degree at most four set
\[
       L(f)\coloneqq\int_0^{B_*} f(y)\,dy-D_A f(A_*)-D_0 f(0).
\]
The first quadrature gives \(L(G)=L(yG)=0\), and the two zero rows give \(L(p)=L(yp)=0\). No computation assumes that a canonical reflection differs from 0.

The second advance vanishes at 14 by strict triangularity (also for the stage-18 correction). Its three possible canonical scores are the same and its only noncanonical score is 19, with unknown normalized weight \(E_0\). By the previous theorem the second quadrature has degree three for \((B_*-y)dy\), and \(\boldsymbol\omega^\top A^2\mathbf v=0\). Applying it to \(p,G\), respectively, gives
\[
 \int_0^{B_*}(B_*-y)p(y)\,dy=E_0p(0),\qquad
 \int_0^{B_*}(B_*-y)G(y)\,dy=E_0G(0).
\]
For \(f=G,p\), the two first-advance identities give another expression for this same integral, \((B_*-A_*)D_A f(A_*)+B_*D_0 f(0)\). Eliminating \(E_0\), and using \((B_*-A_*)D_A\ne0\), gives \(p(0)G(A_*)-p(A_*)G(0)=0\).

Now normalize \(p\) to be monic, which does not change any identity above. The quadratic-or-lower difference \(G-p\) is killed by the following three functionals:
\[
 f\longmapsto L(f),\qquad f\longmapsto L(yf),\qquad
 f\longmapsto p(0)f(A_*)-p(A_*)f(0).
\]
The attached exact check verifies that their matrix on \(1,y,y^2\) has nonzero determinant for **every** ordered pair of distinct fixed positive roots, in the original degree-eight field. Thus \(G=p\), impossible: every canonical score has nonzero \(p\). This excludes \(j_0=13,j=14\). The factor \(B_*-A_*\) explains why the same last argument does **not** exclude an unscored later-root input at 13 when \(j=14\).

Written original-coordinate argument, exact symbolic determinant and characteristic-zero replay, not a native Lean certificate.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
