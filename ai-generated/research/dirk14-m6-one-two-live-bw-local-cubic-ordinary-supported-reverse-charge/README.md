# Original real DIRK14 M6 (1,2): in two local-cubic branches the compensated reverse charge is literally ordinary-supported

**Scope.** Original real ordinary width-19 order-14 lower
triangular \(A\), full \(E_{11}\), actual M6 double gain
\(E_7\to E_8\), actual \((k,z)=(1,2)\), nonzero numerical
pools of the actual \(q,bw\), and \(0\ne d\in U_r\).
Assume \(f_5=4\), or \(f_5=3\) with \(F_4\not\subset U_f\).
The true reverse signed one-pivot compensation then gives
an actual charge \(R_{\rm rev}\) proportional pointwise
to a retained ordinary column times a true retained profile.
In particular there is no charge on a retained raw of zero
ordinary coefficient, including under actual same-clock
cancellation. We give exact low signed equations and the
first two weighted debut comparisons. This is a necessary
local-branch reduction, not a tableau quotient or a stage
count change.

## 1. The true reverse charge after a single causal compensation

Use the [local cubic support chronology](../dirk14-m6-one-two-live-bw-local-cubic-last-support/README.md)
and [local fibre restriction](../dirk14-m6-one-two-live-bw-local-cubic-support-fibres/README.md).
Reverse the physical order, with \(N\) the reverse
of \(A^{\mathsf T}\), \(Y=1-C\), and original
ordinary column \(v\). Let \(i\) be the actual
first \(Y_iv_i\ne0\), \(s=Y_i\ne0\).
The true \(d_i=s^3v_i/6\ne0\) is also the first
raw support of \(d\), and its whole support is
at clock \(s\) in \(Y\). Use the localized
projection \(Qf=(f_i/d_i)d\), and delete its
zero coordinate in \(I-Q\) with \(\pi\), so
zero insertion \(E\) satisfies \(E\pi=I-Q\).
The lower triangular retained matrix
\(T=\pi NE/s\) and profiles \(x=Y/s\) on
retained rows and \(\beta=\pi v\) are signed
calculations, not a different RK tableau.
Put
\[
                 R_{\rm rev}=\frac{v_i}{s d_i}\,\pi Nd .
\]
This vector is nonzero by the true \(Nd\notin U_r\).
In the two current branches the earlier proof gives
\(R\propto L_r\) for the actual ordinary multiplier
and \(M_4=U_r+\mathbb R qL_r\). Thus the actual \(bw\)
and \(Nd\) have proportional nonzero classes
modulo the **actual** single line \(U_r\);
therefore \(\pi(bw)\) is a nonzero multiple of
\(R_{\rm rev}\). Here \(bw\) is written in the
same reversed physical order when used in \(\pi\).

At \(f_5=4\) the true local fibre proof makes
\(w\) constant on the entire physical support
of \(d\), so multiplication by \(w\) commutes
with \(Q\). This gives
\(\pi(bw)=\bar w\,\beta\) with \(\bar w\) the
actual retained \(w\)-profile. For escaping \(F_4\)
use \(X=w+u_X\in F_4\). Then \(X\) is constant on
the \(d\) support by the true \(4+6\le10\)
product, and \(b u_X\in U_r\) is erased.
Thus \(\pi(bw)=\pi(bX)=\bar X\,\beta\).
In both cases the charge is literally a nonzero
multiple of this product. This does not require
that \(w\) be constant on the support in the
three-carrier escaping case. In any headless
numeric block \(\pi(bw)\) is zero as well, since
the localized projection commutes with numerical
clock and the original \(w\) is zero there.

## 2. The true compensated low signed strip, without a same-clock shear

The exact reverse \(D_2,D_3\) equations applied
to \(vY,vY^2\) and the literal subtractions
\(Q(vY^k)=v_i s^k d/d_i\) give
\[
 T(\beta x)=\beta x^2/2-R_{\rm rev},\qquad
 T(\beta x^2)=\beta x^3/3-R_{\rm rev}.
\]
For scalar \(p\) of degree at most three the
actual integration-by-parts discrepancy lies in
\(M_4\), and for degree at most four it lies in
\(M_5\). Under projection the subtractive
\(N Q\) term is always a multiple of \(\pi Nd\).
Hence the true outputs satisfy
\[
 T(\beta p)-\beta I p\ \in\
 \begin{cases}
 \mathbb R R_{\rm rev}&\deg p\le3,\\
 R_{\rm rev}P_1&\deg p\le4 .
 \end{cases}
 \qquad
                         T R_{\rm rev}\in R_{\rm rev}P_1 .
\]
The degree-four assertion uses the actual
\(M_5=U_r+qL_rP_1\); the last inclusion uses
\(N M_4\subset M_5\) with the zero-insertion
difference in \(U_r\), whose advance is
already in \(M_4\). No leakage from the actual
\(E_8\) span is refunded. In particular a raw
with \(\beta=0\) has every one of these
\(T(\beta p)\) and \(TR_{\rm rev}\) outputs zero.
No claim eliminates its higher order influence.

Let \(a\) be the first nonzero numerical \(x\)
with a **physical** retained \(\beta\)-live
row, and \(b\) the next distinct nonzero one.
Such labels exist since pooling is unchanged
by the localized \(d\)-subtraction, and exact
scalar moments exclude support on at most
zero and one nonzero label (test the square
of their hull). At the first live \(a\)-raw,
subtract \(a\) times the first mate from the
second to get
\[
                 (a-1)R_{\rm rev}=\beta a^3/6 .
\]
Thus \(a\ne1\) (the one here is the original
inverse pivot scale, not a forbidden forward
unit clock) and the charge there is nonzero.
Before the first distinct \(b\)-debut the same
causal subtraction gives
\(R_{{\rm rev},k}=\beta_k a^3/[6(a-1)]\) on
every \(a\)-raw and zero elsewhere: \(\beta x^2
=a\beta x\) throughout that actual prefix.
If the charge at the first \(b\)-raw vanished,
\(TR_{\rm rev}\in R_{\rm rev}P_1\) there would
force the whole actual aggregate tap from those
prior \(a\)-entries, weighted by \(\beta\), to
be zero. The two mates at that \(b\)-row would
then give its own diagonal both \(b/2\) and
\(b/3\), impossible. Thus both true weighted
debuts carry nonzero retained charges. These
comparisons do not use a same-clock shear that
could move a nonconstant row amplitude.
An unheaded numeric block therefore cannot
supply either of these first two nonzero
weighted debuts. In a live-pool problem this
does **not** force them to be fixed Lobatto
abscissae.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The two stdlib modes pin the actual local
support/grade sources and check the exact
pointwise multiplication commuting with the
localized projection (two and three raw
carriers, with actual partial cancellation).
No Lean is run; the continuation through
later reverse contacts remains open.
