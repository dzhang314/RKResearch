# Exactly four unscored coordinates, with two mandatory early donors in every root order

**Result.** Use the [pair normal form](../erk12-nineteen-protected-four-four-nonneutral-stationary-pair-normal-form/README.md) for the entire real stationary nonneutral protected four/four ERK12 chart at width nineteen. Write \(j_0<j\) for its two individually honest positive fixed \(Q\)-failures, at \(e,a\), respectively. Omit physical 18 **only when tabulating equal feature evaluations**, adding its ordinary weight to the earlier mate. This gives the following disjoint roster in the other eighteen physical positions:

* Ten canonical nonzero scores, one at each of ten distinct abscissae. Each has \(w=P(c)\ne0\) and vanishing invariant pure features.
* The individual scores at physical \(1,j_0,j,19\), at abscissae \(0,e,a,1\), with the four exact positive Lobatto weights (in particular \(b_{19}=1/42\)).
* Four unscored physical coordinates: the dirty stage 2; two nondirty stages at \(a\) with distinct amplitudes and nonzero accessory reads, both before \(j\); and one nondirty stage \(k\) at a second accessory clock \(\sigma\notin\{0,a\}\).

The true earlier stage \(j_0\) has a **nonzero direct tap from \(k\)**, and a **nonzero direct tap from at least one of the two \(a\)-raws**. This includes all twenty chronological choices of the two positive roots, regardless of which clock carries the literal invariant pair and whether its original two weights cancel. The earlier failure is therefore not possible using only canonical and dirty donors, or with both raw coordinates at the later fixed root still in the future. The ten canonical weights have the single explicit barycentric formula below; their clocks interlace the three fixed \(P\)-roots in the stated parity sense. This is a necessary physical structure in the pair representative, not an assertion that dropping a stage preserves ordinary order twelve.

## The entire bank after omitting a redundant feature equation

Retain the [stationary pole theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md) and [rank theorem](../erk12-nineteen-protected-four-four-nonneutral-rank/README.md). If \(J<18\) is the mate, the adjusted row \(\widehat{\mathbf b}^\top=\mathbf b^\top+\mathbf h^\top/(1-c_{18})^2\) is precisely ordinary pooling at \(J\): \(\widehat b_{18}=0,\ \widehat b_J=b_J+b_{18}\); the other ordinary weights are unchanged. Let \(\pi\) retain all indices other than 18. The evaluations of the clock-localized carrier \(\langle1,U,\mathbf w\rangle^\xi\) on the retained coordinates are the *full* fibre coordinate space: before omitting 18 the only global relation was the difference at \(J,18\). This step does not replace the matrix \(A\).

For \(\mathbf u\in U\), \(B\mathbf u\in\mathbb R\mathbf h\) vanishes off the pair, with cancelling entries on the pair. Since \(u_J=u_{18}\), \(\widehat b_i u_i=0\) at every retained site, even when \(BU\ne0\) originally. Hence where \(\widehat b_i\ne0\) the entire \(U\)-read is zero. On each of the ten canonical clocks guaranteed by the pole theorem every nonzero adjusted amplitude-weighted score has \(w=P(c)\ne0\). Two such sites on the same clock would have identical \(1,U,w\) features, impossible on the retained full fibre. This gives exactly ten such sites. There is **none at \(a\)**.

At each of the three fixed \(Q\)-roots \(\xi\), the individually honest row (the literal origin for \(\xi=0\)) is itself a normalized detector: it sends the constant to one and kills the localized \(U,\mathbf w\). There is only one such detector since these features with the constant span the full retained fibre. The formula for the detector in the pole theorem therefore makes that site the *only* nonzero adjusted zero-amplitude score there, of weight exactly the fixed \(\omega_\xi\). The true terminal is the remaining zero-amplitude score, with weight \(1/42\) by the [terminal ledger](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md). No other adjusted zero-amplitude scores are allowed by the pole theorem, including at the three \(P\)-roots. Subtraction from eighteen leaves exactly four unscored sites, not an upper bound allowing extra silent peers.

The positive later-root mismatch is on the nondirty \(a\)-block. On the retained full fibre the [original rank proof](../erk12-nineteen-protected-four-four-nonneutral-rank/README.md#if-multiplication-by-the-cubic-preserves-the-line), specifically its no-relation/duplicate paragraph, gives precisely two separate, earlier, unscored nondirty sites \(r_1,r_2\) there with \(u_{*,r_1}u_{*,r_2}\ne0\) and \(w_{r_1}\ne w_{r_2}\). The sole true local dependence was either elsewhere or was the later duplicate already removed. A dirty \(a\)-block, if \(\theta=c_2=a\), is not counted in these two. Also stage 2 has \(d_2\ne0\), so is unscored and distinct from both. Call the last remaining unscored index \(k\), with \(\sigma=c_k\).

The rank-three projected \(\pi U=\pi\langle\mathbf d,\mathbf u_*,C\mathbf u_*\rangle\) is zero on every one of the fourteen adjusted scores. Its reads on \(r_1,r_2\) are only multiples of the single vector \((u_{*,r_1},u_{*,r_2})\). Dimension therefore gives exactly the two independent coordinate axes at \(2,k\), plus this line on \(r_1,r_2\), in the *projected* core. The clock \(\sigma\ne a\): if \(\sigma=a\), \((C-aI)\mathbf u_*\) in these retained coordinates could be supported only on 2. With \(\theta\ne a\), the one-clock \(\pi\mathbf d\) would also be supported there alone; with \(\theta=a\) the difference is zero. Either contradicts the independence of the three core vectors. This argument does not require \(k\) to have been shown nondirty yet.

## Why the spare site and an \(a\)-raw both feed the earlier honest receiver

The true grade-five column
\[
 \mathbf z\coloneqq C(C-aI)(P(C)\mathbf1-\mathbf w)
          -\frac{\theta(\theta-a)P(\theta)}{d_2}\mathbf d
\]
has scalar polynomial \(D(X)=X(X-a)P(X)\), since \(\mathbf w\) is genuinely pure at grade three. It vanishes on the dirty block, because there \(c=\theta,\ w=0,\ d=d_2\); it also vanishes on the origin, at both \(a\)-raws, and at every canonical nondirty score. Before \(j_0<18\) these are all possible inputs except \(k\). Since \(j_0\) is individually honest through grade six, advancing gives
\[
                    (A\mathbf z)_{j_0}=\int_0^e x(x-a)P(x)\,dx\ne0 .
\]
The checker verifies the nonzero primitive in characteristic zero at **all twenty** ordered \(e,a\) and uses no unknown tableau coefficient. Thus \(k<j_0,\ A_{j_0k}\ne0\), \(k\) cannot be dirty, and, explicitly,
\[
     A_{j_0 k}\,\sigma(\sigma-a)(P(\sigma)-w_k)
                           =\int_0^e x(x-a)P(x)\,dx .
\]
In particular \(\sigma\ne0\) and \(w_k\ne P(\sigma)\).

The retained dirty vector is now supported exactly at stage 2. A possible equal copy at 18 is later than both fixed failures and has no effect on their actual inputs. The target \(w_{j_0}=0\) and \(\mathbf w=A\mathbf d\) therefore give \(A_{j_0,2}=0\). At the non-dirty \(k\), \(u_{*,k}\ne0\) by the actual rank-three core just proved. Since \(\mathbf u_*\) is a genuine fifth-grade pure column, \(A\mathbf u_*\) is genuinely pure at grade six. The same honest receiver yields
\[
       \sum_{r\in\{r_1,r_2\},\,r<j_0}A_{j_0 r}u_{*,r}
                      =-A_{j_0 k}u_{*,k}\ne0 .
\]
These are *actual individual coefficients of \(A\)*, not pooled labels or merely a causal path. Equivalently, in the first seven rows the [true harmonic inlet](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md) gives the following sharp bookkeeping: the unequal-amplitude stages 4,5 at \(2c_3\) must either be the two \(a\)-raws, or one is the spare raw at \(\sigma=2c_3\) and the other is canonical. Indeed neither is at zero, dirty, or an individual positive honest failure, and two canonical sites cannot share a clock.

If a single \(a\)-raw \(r\) precedes \(j_0\), there is a useful scalar filter. Put \(I_m=\int_0^e x^mP(x)\,dx\) for \(m=1,2\). The inputs \(C^m(P(C)\mathbf1-\mathbf w)\) are paid through grade five; at origin they vanish, the dirty tap is zero, and only \(r,k\) remain before \(j_0\). Thus
\[
 I_m=A_{j_0 k}\sigma^m(P(\sigma)-w_k)
                   + A_{j_0 r}a^m(P(a)-w_r),\qquad m=1,2.
\]
In particular, if \(w_r=P(a)\), then \(\sigma=I_2/I_1\) is determined entirely by the two fixed roots. The replay verifies that this ratio is defined and is neither endpoint nor any of the five fixed interior roots. This is a necessary value in that branch, not a candidate method.

## Canonical weights and abscissa interlacing

Write \(p\) for the monic normalization of \(P\), with ordered roots \(\xi_1<\xi_2<\xi_3\), \(x_1,\ldots,x_{10}\) for the ten distinct canonical abscissae, and \(D_{10}(X)=\prod_i(X-x_i)\). No \(x_i\) is a root of \(p\). The adjusted weights have the same scalar moments as \(\mathbf b\), since the pair difference kills all scalar powers. Subtract the three fixed failure scores and the terminal from the degree-eleven Lobatto quadrature. The canonical measure must reproduce the moments through eleven of the remaining three positive masses \(\omega_{\xi_\ell}\). Consequently
\[
  \sum_{i=1}^{10}\frac{\widehat b_i^{\,\mathrm{can}}}{X-x_i}
     -\sum_{\ell=1}^3\frac{\omega_{\xi_\ell}}{X-\xi_\ell}
                =\frac{\lambda}{p(X)D_{10}(X)},\qquad \lambda\ne0 .
\]
There are thirteen distinct poles and the first twelve moments vanish, so the numerator is constant; it is nonzero because the three fixed residues cannot all vanish. Any canonical clock numerically coincident with an earlier \(Q\)-root or the terminal clock was retained: those masses were subtracted, not their entire numerical fibres. Individual residues now give
\[
 \widehat b_i^{\,\mathrm{can}}
         =\frac{\lambda}{p(x_i) D_{10}'(x_i)},\qquad
 D_{10}(\xi_\ell)
         =-\frac{\lambda}{\omega_{\xi_\ell}p'(\xi_\ell)} .
\]
In particular the *individual* amplitude-weighted canonical scores are \(\lambda\,\operatorname{lc}(P)/D_{10}'(x_i)\). Each open interval between consecutive \(p\)-roots contains an odd number of canonical abscissae, since \(p'\) alternates sign there and the three masses are positive. One may equivalently parameterize \(D_{10}=p S_7+\lambda H_2\), with \(S_7\) monic and the uniquely interpolated \(H_2(\xi_\ell)=-1/(\omega_{\xi_\ell}p'(\xi_\ell))\). Neither simple real roots nor all remaining true order conditions are supplied by this parametrization.

Written proof and exact fixed field replay; no stronger unrestricted stage bound is claimed. With python-flint installed:

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
