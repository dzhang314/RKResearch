# A saturated order-sixteen midpoint needs at least eight quadratic reverse clocks

Let an original strictly explicit tableau have ordinary rooted order sixteen over a field with \(16!\ne0\). Write \(F_j,E_j\) for its actual pure and full spaces (rooted grade \(j\), size minus one), and suppose its midpoint has \(\dim E_8^\perp=6\). This includes the real 26-stage chart with \(f_8=11\), by the midpoint separation formula. Let \(\mathbf y=\mathbf1-A\mathbf1,\ Y=\operatorname{diag}(\mathbf y),\ N=A^\mathsf T\), and write the actual monomial reverse flags as \(L_j\). Use
\[
  \mathbf r_i\coloneqq(i+1)N(Y^i\mathbf b)-Y^{i+1}\mathbf b,\qquad
  \mathbf s=\mathbf r_0,\quad \mathbf d=\mathbf r_1 .
\]
Then \(\mathbf s=0\), \(\mathbf d\ne0\), and \(\mathbf d\) has at least **eight numerical labels** on its original nonzero sites. In the real width-26 chart, this leaves labels \(8,\dots,12\) or at least \(15\). The first permitted case, eight labels, has the sharp four-rank reverse condition and the pure rank restrictions below. This does not exclude 26 stages.

## 1. Original saturation and the dual rank bound

The [paid reverse flag](../../lean/RKCert/ReviewedNative/ReverseFlag.lean) puts \(L_6\) in \(E_8^\perp\) and gives strict growth by at least one dimension from each index through six. Hence \(\mathbf s=0\), \(L_6=E_8^\perp\), and both the two-seed and monomial flags have rank \(i\) and coincide through index six. In particular \(L_1=\mathbb K\mathbf d\) is nonzero. The usual [paid one-label exclusion](../erk16-paid-physical-weak-ingress/README.md#2-a-fully-paid-exclusion-of-one-quadratic-seed-site) uses the exact early flags and the two clock escapes earned by these ranks; it excludes one numerical label. At two through five labels the completed invariant seed band equals its corresponding \(L_i\), giving an outgoing Hermite gain of at least two into a measured step of one. Thus \(n\ge6\), where \(n=\lvert\{y_i:d_i\ne0\}\rvert\).

Write \(D_j=\mathbf d\mathbb K[Y]_{\le j-1}(\mathbf y)\) for the space of actual weighted marks. Then \(D_6=L_6=E_8^\perp\), and when \(n\ge6\), \(D_n\) is exactly the clock-invariant span of individual signed fibre rows. The paid inclusion \(L_5\subseteq E_9^\perp\) and \(\dim L_5=5\) give
\[
                   \dim E_9-\dim E_8\le1 .
\]
In particular the linear map from \(D_6\) to the quotient of the row space by \(D_6\), \(\mathbf d'\mapsto N\mathbf d'\bmod D_6\), has rank at most one. Indeed it records the restriction of \(N\mathbf d'\) to \(E_8\). This is the dual of the actual map \(E_8\longrightarrow (E_8+AE_8)/E_8\), which has rank at most one since \(AE_8\subset E_9\). No transpose is applied to an artificial reduced tableau.

## 2. Six or seven labels contradict the fourth outgoing rank

Let \(n\in\{6,7,8\}\) provisionally. Apply the [arbitrary-target paid ordered Hermite gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean) in the reversed physical order with
\[
      U=D_n,\qquad Z=D_n+N D_n+\mathbb K\mathbf r_7,\qquad r=4 .
\]
The invariant \(D_n\) annihilates the constant: each of its spanning marked seed rows is paid at grade zero. It therefore has at least four failed nonzero reflected clock blocks by the [native signed detector](../../lean/RKCert/ReviewedNative/ReverseClockGain.lean). It contains all primitive credits \(\mathbf r_0,\ldots,\mathbf r_6\) because they are already in \(L_6=D_6\). Thus every genuine reflected primitive discrepancy of degree at most seven belongs to \(Z\), using only the actual denominators through eight. The clock-mask invariance is the actual invariant label decomposition of \(D_n\). The paid lower bound is
\[
                            \dim Z-\dim D_n\ge4 .
\]
On the other hand \(\dim(ND_6\bmod D_n)\le1\) by Section 1 and \(D_6\subset D_n\). Adding the \(n-6\) other domain rows from \(D_n/D_6\) increases that image by at most \(n-6\), and the one new credit adds at most one. Hence
\[
                            \dim Z-\dim D_n\le n-4 .
\]
This contradicts six and seven labels. It proves the rank-six and rank-seven eliminations without a terminal-axis premise, over every paid field in this saturation chart.

Since \(n\ge8\), the usual exact next-grade band induction also applies: the complete annihilator at grade eight is \(D_6\); whenever \(E_j^\perp=D_{14-j}\) for \(8\le j\le13\), it is not clock-invariant on the at least eight distinct seed clocks. Thus \(E_j+C E_j\) adds a dimension and \(D_{13-j}\subseteq E_{j+1}^\perp\) supplies the matching cap. This gives \(E_{j+1}=E_j+C E_j\) for these indices and \(E_{14}\) equal to the full physical space, independently of the pure ranks.

## 3. First permitted count: eight labels and exact ranks

At \(n=8\) both bounds in Section 2 are equality. Consequently \(ND_6\) contributes exactly one direction modulo \(D_8\); each added domain row from \(D_7/D_6\) and \(D_8/D_7\) contributes a further independent direction; and \(\mathbf r_7\notin D_8+ND_8\). In particular
\[
  \dim(D_7+ND_6+\mathbb K\mathbf r_7)=9,\qquad
  \dim(D_8+ND_7+\mathbb K\mathbf r_7)=11 .
\]
The first space annihilates \(E_7\), the second \(E_6\), by their actual marked budgets for \(D_7,D_8\), \(AE_7\subset E_8,\ AE_6\subset E_7\), and the paid \(\mathbf r_7\) identity.

For the original real width-26 problem, the [width-25 exclusion](../erk16-real-stage-floor26/README.md) gives \(b_t\ne0\) by deleting a hypothetical zero-weight literal terminal. Then \(\mathbf s=0\) gives \(c_t=1\) and \(d_t=0\); all the spaces just displayed are terminal-zero. The paid endpoint theorem puts \(\mathbf e_t\notin E_7\) and hence outside \(E_6\). The corresponding terminal-zero annihilator caps are \(26-(f_7+8)-1=17-f_7\) and \(26-(f_6+7)-1=18-f_6\). Thus \(f_7\le8,\ f_6\le7\). With the original pure growth and \(f_5\ge5\), the remaining \((f_5,f_6,f_7)\) triples at \(n=8\) are
\[
                       (5,6,7),\quad(5,6,8),\quad
                       (5,7,8),\quad(6,7,8).
\]

For \(n\le14\) the actual scalar \(\mathbf d\)-moments through degree thirteen kill the signed pool at each numerical label by Lagrange interpolation. Each of its physical seed fibres then needs at least two distinct original sites. At real width 26 the terminal is offseed, so \(2n\le25\), giving \(n\le12\) in this range. This is the stated original label census \(8,\dots,12\) or \(n\ge15\).

One further physical consequence at \(n=8\): if there are only sixteen physical seed sites, they are eight opposite signed pairs. The two new rows \(ND_6\bmod D_8\) and \(\mathbf r_7\bmod D_8\) have independent restrictions off the seed. In fact if a linear combination were seed-supported, it would still annihilate \(E_7\). Its signed pools would therefore all be zero by the eight scalar powers through degree seven. On the paired fibres, a seed-supported row with zero pools is in \(D_8\). This contradicts their proved independence modulo \(D_8\). No analogous independence off the seed is claimed when a fibre is enlarged.
