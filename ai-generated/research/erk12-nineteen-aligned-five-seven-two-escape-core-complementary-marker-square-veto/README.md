# Two moments of the fifth-grade square constrain the ordinary marker

**Theorem.** In the real nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=0,\ \mu\ne0\), a nonzero terminal multiplier \(N_1\) is necessarily affine nonconstant, with its real root shared by the fixed polynomial \(F=X D_5\). At every one of the eight nonendpoint living sites, the actual fifth head \(w\) agrees with the degree-five polynomial \(F/N_1\), including a site at the shared root if one exists. This argument is independent of \(\lambda\), early statuses and both reverse matches. It is a scoped exact written result; the unrestricted real ERK12 interval remains **19–20**.

The [core cubic theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md) makes \(w\) a genuine pure grade-five column. Thus its coordinatewise square, and the \(C\)-mark of that square, are pure of grades ten and eleven, respectively. The original order-twelve conditions give
\[
                b^{\mathsf T}w^{\odot2}=b^{\mathsf T}Cw^{\odot2}=0.
\]
For nonzero \(N_1\), the [nonzero-marker geometry](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md#1-earn-the-eight-living-labels-before-pooling) gives eight distinct nonendpoint living labels, each with individual nonzero \(Bw=(b_iw_i)_i\), and their Cauchy transform is \(\delta/L_8\), with \(\delta\ne0\) and \(L_8\) their monic hull. Both literal endpoint reads of \(w\) are zero, and the raw ordinary weights are zero. Thus only these eight sites contribute to the two displayed pairings. Their moments of \(Bw\) through degree six vanish and the degree-seven moment equals \(\delta\), by the expansion at infinity. Their actual marker reads \(w_iN_1(c_i)=F(c_i)\).

If \(N_1\) is a nonzero constant, the marked square condition would therefore give
\[
 0=b^{\mathsf T}Cw^{\odot2}
   =N_1^{-1}\sum_i (Bw)_i\,c_iF(c_i)=132\delta/N_1 ,
\]
because \(XF(X)\) has degree seven and coefficient 132. This is impossible.

Write the remaining multiplier as \(N_1(X)=\nu(X-\eta)\) with \(\nu\ne0\). If \(F(\eta)\ne0\), no nonendpoint living site is at \(\eta\). Divide \(F=N_1 Q_5+F(\eta)\). The unmarked square would give
\[
 0=b^{\mathsf T}w^{\odot2}
   =\sum_i (Bw)_i\left(Q_5(c_i)+\frac{F(\eta)}{N_1(c_i)}\right)
   =-\frac{\delta F(\eta)}{\nu L_8(\eta)} ,
\]
since the \(Q_5\) term has degree at most five. Every division is at the eight living sites, where the denominator is nonzero. This is again impossible.

Finally \(F(\eta)=0\), so \(Q_5=F/N_1\) is polynomial. The marker gives \(w_i=Q_5(c_i)\) away from \(\eta\). There is at most one nonendpoint living site \(j\) at \(\eta\). If it exists, the unmarked square and the vanishing \(Q_5\) moment give
\[
              0=(Bw)_j(w_j-Q_5(\eta)).
\]
Its \(Bw\) read is nonzero, so \(w_j=Q_5(\eta)\) too. This holds at numerical origin as well as at an interior fixed host. Neither literal endpoint is treated as a nonendpoint living site in this argument.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
