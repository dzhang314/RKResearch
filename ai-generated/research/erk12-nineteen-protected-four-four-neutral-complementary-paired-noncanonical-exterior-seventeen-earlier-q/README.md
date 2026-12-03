# An exterior raw at 17 is impossible with honest q earlier than the final pair

**Statement.** On the original real width-19 strictly explicit order-twelve protected neutral complementary four/four, genuinely nonliteral paired chart, assume no later \(q\)-peer has \(w=P(q)\). If the second adjoint is nonstationary and the final two positive interior scores are both \(P\)-scores, the sixth exterior raw \(I\) cannot be stage 17. Combined with the [exterior-17 final-\(Q\) result](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-seventeen-final-q/README.md), this rules out exterior 17 for either position of honest \(q\) on this noncanonical chart.

An exterior at 17 permits one to scale the two last adjoint weights so that **both** are known. The first-score moments then fix both the scaled \(q\)-loading and the scaled remaining \(P\)-weight. The original forward equations force the three internal stages to be raw \(q\), honest \(P\), honest \(q\), in that order. The second residual then gives a homogeneous invertible two-by-two system whose first unknown is \(1/\tau\), impossible for a true finite nonzero slope.

## 1. A fixed four-site scalar model

Use the [original paired ingress](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-nonliteral/README.md) and the [noncanonical original \(q\)-loading](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-stationary-final-q/README.md#1-actual-score-ordering-and-weighted-unit). Let \(R,H\) denote the late raw and the honest score at \(q\), and \(C,D,E\) the three \(P\)-scores in physical order. The last positive score is \(E=18\). If both raws followed the penultimate score, their \(h\)-active raw columns would each see only the one later honest score in the two ordinary reflected rows, requiring \(E_{\rm aff}(s)=x/2\) at two distinct reflected raw clocks while \(E_{\rm aff}(x)=x/3\), with \(x=s_E\ne0\). This is impossible for an affine \(E_{\rm aff}\). Thus the other honest final score is \(D=16\). Since \(a\) is the first honest score and \(R>a\), the order begins \(a=12\); stages 13–15 are \(C,R,H\). Put \(s_j=1-c_j,\ u=s_C,\ t=s_H=s_R,\ y=s_D,\ x=s_E,\ z=s_I\). The five clocks \(u,t,y,x,z\) are pairwise distinct. Write \(\beta_i\) for the ordinary honest weights.

The column identities for \(I=17\) in [§1 of the exterior-17 proof](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-seventeen-final-q/README.md#1-earn-the-actual-tail-and-its-support) depend only on the types **honest–raw–honest** at 16–18 and actual \(h\)-activity, not on whether a final score lies at \(q\). In particular
\[
 z=x-x/(2\tau),\qquad
 2\tau h_D(y-z)=\kappa_D=\beta_D y^2(2y-3x),\qquad
 2\tau h_E(x-z)=\kappa_E=-\beta_E x^3 .
\tag{1}
\]
Here \(\tau\ne0\); all normalizations have nonzero denominators in the original tableau.

Write \(K_i=A_{i,a}\) for the nonzero first-score taps at the four other honest scores; let \(M=h_H K_H+h_R A_{R,a}\), \(\mu=h_HK_H/M\), \(\lambda=1-\mu\). All three are nonzero. Set
\[
 \ell=(t-z)/[h_E(x-z)],\quad
 d_j=(s_j-z)/(t-z),\quad U=\ell M,\quad H_j=\ell d_j h_j\quad(j=C,D,E).
\]
Equation (1) gives \(H_E=1,\ H_D=\kappa_D/\kappa_E\). The three genuine first-score moments annihilate every quadratic on \(z,u,t,y,x\). Project against \((s-z)\) times the two cardinal polynomials at \(u,t\) on \(u,t\). The exterior mass drops out and one obtains
\[
 H_C=-\sum_{j=D,E}H_j K_j L_u(s_j)/K_C,\qquad
 U=-\sum_{j=D,E}H_j K_j L_t(s_j).
\tag{2}
\]
Thus \(H_C,U\) too are **fixed field constants**. This uses both final scores being \(P\)-scores.

Use \(\sigma_j=h_j\) except at \(H\), where \(\sigma_H=M/K_H=h_H/\mu\). On the honest fixed sites put \(S_j=\ell d_j\sigma_j\), so \(S_C=H_C,\ S_D=H_D,\ S_E=1,\ S_H=U/K_H\). For \(i,j\ne I\) use \(\bar A_{ij}=(d_i\sigma_i)/(d_j\sigma_j)\,A_{ij}\). The normalized \(h\)-coefficient is \(h'_H=\mu\), and \(h'_j=1\) at the other sites.

Choose the actual grade-six and grade-seven selectors with raw and honest \(q\) entries \(\lambda,\mu\) in the usual \(h\)-gauge, compensated respectively on \(I,C,D,E\) and \(I,D,E\). Their \(d_j\sigma_j\)-scaled inputs on the fixed clocks now have entries \(\lambda,1\) at \(R,H\) and negative cardinals for evaluation at \(t\) on \(u,y,x\) or \(y,x\), respectively. Indeed the \(I\)-factor \((t-z)/(s_j-z)\) in a compensator is exactly removed by \(d_j\), as in [the actual exterior-17 selector argument](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-seventeen-final-q/README.md#2-a-loading-that-removes-the-slope-from-the-forward-data). The selector membership is unchanged by this change of coordinates. The honest scalar model **divided by \(\ell\)** interpolates the scaled input values divided by \(S_j\), all fixed, on the seven honest nodes. Crucially the raw input \(\lambda\) is not a scalar-model value.

## 2. Use the two primitive comparisons to determine the three internal taps

For the scaled grade-six model \(P_6\) use \(f(\xi)=JP_6(\xi)-G(\xi)JP_6(a)/G(a)\); \(G=JF\), \(F\) the monic product over the six honest nodes other than 1. The zero advance at \(a\) fixes the pure multiple of \(G\). The actual \(d_j\sigma_j\)-scaled advance at honest \(j\) is therefore \(S_j f(c_j)\). Both \(f(c)\) and \(f(q)\) are nonzero in every fixed orientation, where \(c=c_C\). Hence neither \(C\) nor \(H\) can be the first internal stage: all actual nonzero selector inputs at other internal sites would follow that stage and \(I\) is 17. Thus \(R=13\).

For the grade-seven model \(P_7\) the pure correction is \(G\) times an affine polynomial, calibrated at \(a\) and the first of the two internal honest scores. Denote its resulting corrected value at site \(\xi\) by \(g(\xi;o,v_0)\), for calibration at first honest clock \(o\) of the *observed* value \(v_0\):
\[
 g(\xi;o,v_0)=JP_7(\xi)
 -G(\xi)\left[
 \frac{JP_7(a)}{G(a)}\frac{\xi-o}{a-o}
 +\frac{JP_7(o)-v_0}{G(o)}\frac{\xi-a}{o-a}\right].
\tag{3}
\]
If \(H\) preceded \(C\), both actual selectors would have the same \(R\)-input to \(H\), and then identical \(R,H\)-inputs to \(C\). Their advances would therefore give \(f(c)=g(c;q,f(q))\). These two fixed constants are **different** in all fifteen fixed orientations. Consequently \(R,C,H\) is the only remaining internal order.

The grade-seven selector omits \(C\), while the grade-six selector has nonzero scaled input \(Z_C\) there. The actual internal taps satisfy
\[
 \lambda\bar A_{CR}=H_C f(c),\quad
 \lambda\bar A_{HR}=S_H g(q;c,f(c)),\quad
 \bar A_{HC}=\frac{S_H f(q)-\lambda\bar A_{HR}}{Z_C}.
\tag{4}
\]
The products on the left, rather than the unscaled raw taps separately, are now fixed original data.

## 3. Two homogeneous conditions from the second residual

The [scaled exterior-17 second-residual identity, equation (8)](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-seventeen-final-q/README.md#3-the-exact-scaled-second-residual) removes the genuine suffix taps from \(\gamma YA-\gamma Y^2/4\), where \(\gamma=(bY^2+h)/2\). It applies to these same three original suffix types and uses no assumption on the order of the internal site types. It subtracts the quadratic common part with the observed value at \(I\), then divides by \(s-z\); the remaining \(h\)-part is affine. Here is the precise specialization with our different normalization at \(H\). Write
\[
 \rho=1/\tau,\quad m=\mu\rho,\quad
 \alpha=-xy(1+\rho)/2,\quad \eta=(x+y)/2+(2y-x)\rho/4,
 \qquad B_j=\beta_j/S_j,\quad B_R=0 .
\]
Define
\[
 c_j=B_j s_j^2[(\alpha-s_j^2/4)/2+\eta s_j/3],\qquad
 p_i=\frac{\kappa_E}{4}
    \begin{cases}m&i=H,\\ \rho&i\ne H,\end{cases}
    +B_i s_i(s_i^2/2-\alpha-\eta s_i).
\tag{5}
\]
Relative to the cited formula, replacing \(h_i\) by \(\sigma_i\) divides the coefficient of \(\bar A_{ij}\) by \(\sigma_i/h_i\). The ordinary term thereby uses \(B_i=\beta_i/(\ell d_i\sigma_i)\); the \(\kappa_E\rho/4\) term acquires precisely \(h_i/\sigma_i=h'_i\). At \(i=H\) this is \(\mu\). No additional correction is being dropped at the actual exterior.

At \(D,E\) there are no internal successors, so the scaled remaining values are \(c_D,c_E\). At \(C\) and the decoded later \(q\)-clock they are
\[
 r_C=c_C+p_H\bar A_{HC},\qquad
 r_q=c_H+p_H(\lambda\bar A_{HR})+p_C(\lambda\bar A_{CR}).
\tag{6}
\]
For the second formula one takes the sum of the \(H\)-read and \(\lambda\) times the \(R\)-read: this cancels \(K\) in our changed gauge and restores unit total \(h\)-coefficient because \(\mu+\lambda=1\). These must be the values at \(u,t\) of the affine interpolant of \((y,c_D),(x,c_E)\).

By (4)–(6) the two discrepancies are affine functions of \(\rho,m\) over the fixed field. Exact evaluation gives **zero constant terms and a nonzero two-by-two coefficient determinant in every orientation**. The only simultaneous solution is \(\rho=m=0\), contrary to \(\rho=1/\tau\). The replay evaluates those affine functions at \((0,0),(1,0),(0,1)\) only after constructing the exact expressions (5)–(6). It is not sampling candidate tableaux or slopes.

With python-flint 0.9.0 and Python 3:

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -

The fifteen splitting-field orientations cover all 120 ordered fixed-clock assignments. This excludes the original exterior-17 placement on the stated chart. The other possible raw at 17 has clock \(t\), not \(z\); it is not excluded by substituting \(t\) for \(z\) in this proof.
