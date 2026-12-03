# A genuine clean cardinal cannot be a neutral third in the two-carrier compensated inverse bank

**Exact scope.** In an original order-14 lower triangular real
RK tableau, let \(c_s=1\), \(Ae_s=0\), where \(e_s\) is the actual
literal last-stage unit. Assume the two-carrier local cubic
compensation described below satisfies the hypotheses of
[the generic weighted third theorem](../dirk-compensated-reverse-weighted-third-zero-diagonal/README.md).
Assume a neutral third candidate is the retained representative
of an actual coordinate class \(C_t\) at clock \(t\ne1\).
The coordinate class here is either a singleton away from the
opposite \(d\) pair, or exactly that pair. Its genuine lift is
\(C_t+P_t(1)e_s\in E_6\), with scalar model \(P_t\), where \(P_t\)
is the fixed degree-six nonterminal Lobatto cardinal. The actual
forward class trace agrees on the two carriers of \(d\) through
grade seven. Under these hypotheses the third cannot be neutral.
No order or realizability of the compensated bank itself is used.

## 1. Actual support of the uncompensated forward advance

Write \(Y=1-c\) and \(N\) for the original \(A^{\mathsf T}\) in
reverse physical order. The nonzero \(d\) is an opposite pair at
one inverse clock \(s_0\ne0\). Subtract the localized projection
onto \(d\) at its first physical reverse support raw; remove that
raw and retain its partner (the **earliest forward** class
representative). The resulting actual inverse matrix is
\(T=\pi N E/s_0\), where \(E\) inserts zero at the removed raw and
\(\pi\) projects then forgets it. Its ordinary column \(\beta\) is
the original retained ordinary weights except at the partner
where it is the original class sum. Its coordinate diagonals
are the original retained diagonals divided by \(s_0\):
the subtraction can affect a diagonal only by a tap
from that retained coordinate to the removed row in the
original reverse triangle, which is zero since the removed
row is strictly earlier. This holds even if the retained
original raw weight was zero.

Set \(Z=1-t\ne0\), and let \(A_0,B_0\) be the first two
distinct nonzero actual inverse clocks of the retained
ordinary column. Under neutrality the generic theorem pays
the actual zero relative diagonal and
\[
        A_0+B_0=6Z/5,\qquad A_0B_0=3Z^2/10 .
\]
Its third refers to the earliest actual retained ordinary-live
raw of a new nonzero inverse numeric label. Its class \(C_t\)
begins in forward order at the actual retained raw, even
if the class is the original pair. On every earlier physical
forward row \(A C_t\) is zero by lower triangularity.
At this first class row its advance is just the original
diagonal, hence zero. If the class is the pair, the other
coordinate has the same \(A C_t\): the lift has grade six,
\(Ae_s=0\), and the pair agrees on grade seven.

At every later physical forward row with ordinary weight
nonzero, its inverse clock is in \(\{0,A_0,B_0,s_0\}\):
it is either at the removed raw or the sole modified retained
weight at \(s_0\), or else its retained ordinary weight is
unmodified and the row occurred before the third weighted
inverse label. Thus the actual original signed row coefficients
\(b_i(A C_t)_i\) are supported on those **four numeric values**,
allowing collisions, raw repeats and signed cancellations.
We do not delete a raw with zero retained ordinary mass from
this support count.

## 2. A degree-five quadrature test rejects every pivot clock

For every polynomial \(p(Y)\) of degree at most six, the
actual forward grade-seven lift and rooted order through
fourteen give
\[
 \begin{aligned}
 \sum_i b_i (A C_t)_i\,p(1-c_i)
    &=\int_0^1 p(1-x)\left(\int_0^x P_t(v)\,dv\right)\,dx\\
    &=\int_0^1 P_t(x)\left(\int_0^{1-x}p(y)\,dy\right)\,dx
      =\beta_t\int_0^Z p(y)\,dy .
 \end{aligned}
\]
For the last equality the product has degree at most thirteen;
use the true fixed Lobatto rule and its nonterminal cardinal.
The extra terminal contribution vanishes because the inner
interval at 1 has zero length, irrespective of \(P_t(1)\).
The intermediate Fubini identity is an exact polynomial identity.
We only need degree five.

Write \(Q(y)=y^2-6Z y/5+3Z^2/10\).
Choose \(p(y)=y^2(y-s_0)Q(y)\). It vanishes at all four
allowed support values, even if they coincide. But
\[
 \int_0^Z y^2Q(y)\,dy=0,\qquad
 \int_0^Z y^3Q(y)\,dy=Z^6/600\ne0 .
\]
Therefore the actual scalar read would be at once zero and
\(\beta_t Z^6/600\ne0\), contradiction. No inequality involving
\(s_0\), unknown clock, or raw weight is needed.

Both stdlib modes pin the actual third-debut mathematics and the
fixed normalized Lobatto source. They verify the two integral
identities and the four-point test by polynomial coefficients or
independent exact rational primitives. This is a local chronological
test under the stated grade-six cardinal lift, not a stage floor.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
