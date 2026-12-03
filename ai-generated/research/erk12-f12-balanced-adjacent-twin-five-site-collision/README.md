# Three chronological donors close the coprime adjacent-twin branch for every old bank

The preceding [pure adjacent-twin moment gate](../erk12-f12-balanced-adjacent-twin-old-moment-gate/) excluded the fixed moving old bank using its two measured quadratics. The proof here works **for every old bank**, including the singular moment case, whenever at least one of the two lower affine numerators is not a scalar multiple of the common denominator in that construction. The determinant of the old moment matrix is not required. The remaining noncoprime case must be treated separately. This is not an unrestricted ERK12 bound.

## The five-site lemma

Let \(t_0,\ldots,t_4\) be five distinct nonzero real numbers, \(w_0,\ldots,w_4\) any nonzero real weights, and
\[
                    m_j\coloneqq\sum_{i=0}^4w_i t_i^j .           \tag{1}
\]
Let \(M\) be strictly lower triangular on these five sites. Write powers of \(\mathbf t\) for the columns of powers and \(\mathbf1\) for the constant column. The following conditions cannot all hold:

1. The columns \(M\mathbf1,M\mathbf t,M\mathbf t^2\) are the evaluations at the five sites of polynomials \(Q_0,Q_1,Q_2\) of degrees at most \(2,2,3\), respectively.
2. The original moment identities are
\[
 \sum_{i=0}^4w_i t_i^j Q_l(t_i)=\frac{m_{j+l+1}}{j+1}
 \quad\begin{cases}
 l=0,1, & 1\le j\le4,\\
 l=2, & j=2,3 .
 \end{cases}                                                       \tag{2}
\]

There are no positivity, moment-rank or generic-denominator hypotheses. Only the first three *forward* donors of \(M\) are needed.

**Proof.** Rescale \(\mathbf t,M\) by dividing by \(t_0\). Then \(t_0=1\); the rescaled polynomial is \(Q_l(t_0 X)/t_0^{l+1}\) in the original scale, so this preserves (2). Write \(v=t_1\ne0,1\). The first donor gives \(Q_0(1)=Q_1(1)=0\). Since the second donor sees only the first one, \(Q_1(v)=Q_0(v)\). Thus for some real \(a,b,k\)
\[
       Q_0=(X-1)(a+bX),\qquad Q_1=Q_0+k(X-1)(X-v).               \tag{3}
\]
Put \(D_j=m_{j+1}-m_j\). The \(l=0,1\) rows of (2) and (3), with \(n=j+1\), become
\[
       m_{j+1}=n(aD_j+bD_{j+1}),\qquad
                    (nk-1)D_{j+1}=nkvD_j,\quad j=1,\dots,4.    \tag{4}
\]
If \(k=0\), the second equation gives \(D_2=\cdots=D_5=0\), and the first at \(j=2\) gives \(m_2=\cdots=m_6=0\). This contradicts the invertible five-site Vandermonde matrix applied to \(w_i t_i^2\).

Suppose \(k\ne0\). Subtract the first equation in (4) from the next, then substitute the two corresponding second equations by multiplication, without dividing by any \(nk-1\). It gives \(D_{j+1}E(j+1)=0\) for \(j=1,2,3\), where
\[
 E(n)\coloneqq
 [a(nk-1)+(1+nb-(n+1)a)kv]\,[(n+1)k-1]-(n+1)^2bk^2v^2 .       \tag{5}
\]
If \(D_2,D_3,D_4\) were all nonzero, the quadratic \(E\) would be identically zero. Evaluation at \(n=1/k-1\) gives \(b=0\). The remaining linear factor in (5) first gives \(ak(1-v)=0\) and hence \(a=0\); its constant would then equal \(kv\ne0\). Thus at least one of those three differences vanishes. By the second recurrence in (4), zeros propagate backward because \(nkv\ne0\). Therefore \(D_1=D_2=0\), and the first recurrence gives \(m_1=m_2=m_3=0\).

If \(D_3\ne0\), the \(j=2\) equations in (4) force \(k=1/3,b=0\); the \(j=3\) first equation gives \(a=1/4\). The \(j=4\) first and \(j=3\) second equations respectively give \(D_4=4D_3\) and \(D_4=4vD_3\), impossible. Thus \(D_3=0\), hence \(m_1=\cdots=m_4=0\). Five consecutive zero moments would contradict the Vandermonde matrix on \(w_i t_i\). Consequently \(D_4=m_5\ne0\). The \(j=3\) equations give \(k=1/4,b=0\); the \(j=4\) equations give
\[
           a=\tfrac15,\qquad m_6=(1+5v)m_5 .                     \tag{6}
\]

The two \(l=2\) moment equations in (2) now force the cubic coefficient of \(Q_2\) to be \(1/3\) and its quadratic coefficient to be \(-(1+5v)/12\). The first two chronological donors also give \(Q_2(1)=0\) and \(Q_2(v)=Q_0(v)\). These four data uniquely determine \(Q_2\); substitution gives
\[
  Q_2(X)-(1+v)Q_1(X)+vQ_0(X)
                       =\frac{(X-1)(X-v)^2}{3}.                  \tag{7}
\]
The *third* donor sees only the two earlier labels \(1,v\), so it must annihilate the column \((\mathbf t-1)(\mathbf t-v)\). By (7) it cannot do that at its distinct third label \(t_2\). \(\square\)

## Applying the lemma to the real 12+7 construction

Use the nonzero-ordinary-pool pure adjacent twin and all original structural and marked-root hypotheses of the [preceding packet](../erk12-f12-balanced-adjacent-twin-old-moment-gate/). Equations (6) there supply affine \(p,h_x,h_y\), with \(p\ne0\). If \(h_\alpha,p\) are independent for either lower mode, they have no common zero. Equation \(p(s_i)W_\alpha(s_i)=h_\alpha(s_i)K(s_i)\) on the five off-old nonterminal scalar sites ensures \(p(s_i)\ne0\). This argument includes constant nonzero \(p\) with nonconstant \(h_\alpha\). Set \(D_i=K(s_i)/p(s_i)\ne0\), \(w_i=\mu_iD_i\) using the **actual** four earlier ordinary weights and the nonzero paired ordinary pool. The grade-seven space contains \(D\mathbb P_1\). As before all graded vectors through ten have equal values at the twin, the transported signed difference annihilates \(F_9\), and
\[
       F_9\big|_{\mathrm{five}}\subset D\mathbb P_3,\qquad
       F_8\big|_{\mathrm{five}}\subset D\mathbb P_2 .              \tag{8}
\]
The latter follows also on a marked input: a cubic and its product by the clock cannot both have degree at most three on five distinct nodes unless the cubic term is zero.

Let \(\bar N\) be the strictly lower five-site raw matrix using the earlier twin receiver, and \(M=\operatorname{diag}(D)^{-1}\bar N\operatorname{diag}(D)\). Grade-seven unary operation modulo genuine grade-eight payouts gives \(M\mathbf1,M\mathbf t\in\mathbb P_2\). Grade-eight includes \(D\mathbf t^2\) by clock marking the grade-seven inputs, with paid bush remainders. Its unary image modulo the paid grade-nine terms therefore gives \(M\mathbf t^2\in\mathbb P_3\). This earns the first condition of the lemma from the actual stages. The original \(d_j F_7\) conditions \(1\le j\le4\) are the \(l=0,1\) identities in (2); the original \(d_2F_8,d_3F_8\) give the \(l=2\) identities. In each read the terminal is killed by \(T^j\), and the two twin *outputs* agree before substituting their pooled ordinary weight. No hypothesized degree-twelve scalar quadrature, signed-Hankel positivity, or new reverse-band condition is used. The five-site lemma now excludes every coprime case.

Consequently a surviving nonzero-pool adjacent twin must have both \(h_\alpha\) proportional to \(p\). Unless \(p\) has a zero at one of the four earlier singletons, that would make both \(W_\alpha\) proportional to \(K\) on all nonterminal sites and collapse the independent old lower primitive plane by the positive Jacobi argument of the preceding packet. A zero at the twin is impossible since \(\gamma_4K(r)\ne0\). Thus the residual architecture needs a single exceptional **earlier singleton** and a genuine grade-seven source at it. This is not the exclusion of that residual architecture or of nonadjacent repeats.

## Replay

    set -euo pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B algebra.py | cmp - algebra.log

The exact symbolic replay checks (5) by clearing only the denominators explicitly tracked in the proof, and checks the two moment/chronology interpolants entering (7). The zero-difference branches are proved without those divisions above.
