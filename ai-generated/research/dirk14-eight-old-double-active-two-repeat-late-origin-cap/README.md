# The late origin-first branch is locally impossible

This closes the remaining branch of the
[two-independent-repeat origin ledger](../dirk14-eight-old-double-active-two-repeat-origin-ledger/README.md).
In that frame, before the origin returns first, there must
be at least five distinct proper off labels, with no
previous independent duplicate. We show that such five
labels are already impossible. No scalar Jacobi search or
signed positive-weight assumption is needed.

Thus the fixed regular eight-old, twelve live late,
two-active-overlap local-\(D_2\) architecture cannot have
ordinary order fourteen with two independent off-label
double groups and nonzero pooled diffuse \(S\).
This is not a statement about other level-fourteen
twenty-stage architectures. In particular pure vertical
pooled \(S=0\), a repeated overlap, triple groups, or
changes of the old bank or adjoint premises remain separate.

Use the notation and local contact formulas of the
[distinct two-overlap proof](../dirk14-eight-old-two-active-copies-distinct-cap/README.md).
For the first three distinct proper off contacts and the
unique origin, \(C\) is their monic degree-four hull,
\(H\in P_3\) the true height interpolant, and \(K(P_4)\subseteq
P_1\), \(K(P_5)\subseteq P_2\).
The two exact contact identities are
\[
            JH+HF=kC,\qquad JC+Hq=CR,\quad q=K(C).
\]
Here \(F,R\) are affine, \([V]R=1/5\), and \(C'(0)\ne0\).
The first three proper heights are nonzero by the actual
scalar and two-mark chronology, as in the predecessor.

## Initial k=0 cannot reach four distinct proper sites

If \(k=0\), \(H\ne0,H(0)=0\) and \(JH+HF=0\) make
\(H=\eta V^d\), \(F=-V/(d+1)\), \(1\le d\le3\),
by the lowest coefficient and then all coefficients.
The two actual target marks are calibrated by the three
true heights. Before any duplicate, a new proper row at
\(v\ne0\) must also obey this monomial: set
\(\delta=s-\eta V^d\) off the overlap axes and zero on
the axes. The true scalar and marked actions give
\(\widehat A\delta=V\delta/(d+1)\) and
\(\widehat A(V\delta)=V^2\delta/(d+2)\) there.
At a first nonzero deviation, previous off rows have
zero deviation (including the unique origin), so the
second action must be \(v\) times the first. The distinct
primitive factors make that impossible.
This argument is only used *before* the origin can
duplicate; it does not claim propagation across a
nonzero return to \(V=0\).

Write \(C=V^4+c_3 V^3+c_2 V^2+c_1 V\), \(c_1\ne0\)
and \(R=r_0+V/5\).

* If \(d=1\), compare degrees four and three in the
  true \(JC+Hq=CR\): \(c_3=20r_0,\ c_2=150r_0^2\).
  Then \(C/V=V^3+20r_0V^2+150r_0^2V+c_1\)
  is strictly increasing on the real line. Its derivative
  is \(3(V+20r_0/3)^2+(50/3)r_0^2\), with the
  \(r_0=0\) cubic also strictly increasing. There cannot
  be three distinct real proper roots.
* If \(d=3\), the degree-one coefficient forces \(r_0=0\),
  then the degree-two coefficient is \(3c_1/10\ne0\).
* If \(d=2\), degrees one and four force \(r_0=c_3=0\).
  Thus the sum of the first three proper sites is zero.
  At a fourth distinct site the calibration still gives
  \(H_*=\eta V^2\). Its degree-five hull \(C_*\) obeys
  the analogous true \(JC_*+H_*q_*=C_*R_*\).
  Now \(q_*\in P_2\), \([V]R_*=1/6\) by degree six.
  Compare degrees one and five: \(R_*(0)=0\), and the
  coefficient of \(V^4\) in \(C_*\) is zero. The sum of
  all four proper sites is therefore zero; the fourth
  site itself would have to be zero. This is a collision.

## The update cannot create k*=0 either

Assume \(k\ne0\) and there is an actual separated fourth
proper off label \(w\). The old contact calculation in the
distinct proof obtains \([V]F\ne0,1\) and \(F(w)\ne0\);
these steps use \(k\ne0\) and the true fourth contact,
not any scalar sign assumption. Even on a polar fourth,
the true interpolation update is
\[
       C_*=(V-w)C,\qquad H_*=H+\theta C,\qquad
       \theta=-k/F(w)\ne0 .
\]

If \(k_*=0\), the exact polynomial identity
\(JH_*+H_*F_*=0\) makes \(H_*\) a single monomial.
By its degree and nonzero leading coefficient it is
\(H_*=\eta V^4\) with \(\eta=\theta\).
So \(H=\eta(V^4-C)\). Compare the linear coefficient of
the *old* \(JH+HF=kC\): since the integral has no
linear term and \(C'(0)\ne0\), \(k=-\eta F(0)\).
But \(\theta=\eta=-k/F(w)\) now gives \(F(w)=F(0)\).
This contradicts the nonzero slope of \(F\) and \(w\ne0\).

Hence before any duplicate both constants are nonzero
once four distinct proper sites have been paid.
The local denominator-free transfer and next square in
the distinct proof now force the fifth proper label to
be \(0\) or \(w\). It cannot be separated. The late
origin-first branch is thus impossible even before
the necessary Jacobi support geometry of the earlier
ledger. The earlier positive proper-repeat and
order-thirteen fixtures are not altered.

## Replay

Run python3 -B replay.py with SymPy; compare with
expected.txt and verify SHA256SUMS.
