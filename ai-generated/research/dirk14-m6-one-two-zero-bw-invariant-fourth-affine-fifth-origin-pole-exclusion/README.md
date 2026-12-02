# Real DIRK14 M6 (1,2): the invariant affine fifth cannot have its lone shared pole at the origin

**Exact scope.** Original real ordinary order-14 lower triangular RK
on 19 stages, full \(E_{11}\), M6 gain \(E_7\to E_8\),
actual \((k,z)=(1,2)\), all numerical \(bw\) pools zero,
and \(F_4=U_f\). Assume the true fifth quotient has affine
multiplier proportional to \(x\):
\[
                 F_5/U_f=\mathbb R[Cw] .
\]
Let \(G=xD\) and \(S\) be the terminal coefficients and \(K\)
the actual simple eight-head hull. We exclude exactly
\(\deg J_*=3\) and \(\gcd(G,K)=x\) (monic), where
\(J_*=\gcd(G,S)\). Thus the only shared head is numeric
zero, at which the true fifth multiplier vanishes.
This does not cover a proper shared pole, lower
cancellations, or more shared heads. No fitted square of
\(w\) is assumed at the actual origin pole.

## 1. Original signed facts and the two marked primitives

Use the [zero ordinary-head join](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md)
and [true Gram fit](../dirk14-m6-one-two-live-q-gram-single-exception/README.md).
The actual \(q\) has a nonzero numerical pool,
the actual cubic \(d\) is nonlocal, and
\[
  U_r=\mathbb R\ell\text{ at clock }\theta,\qquad
  M_7^0=U_r+dP_4,\qquad N\ell\in M_7^0 .
\]
Here \(N=A^{\mathsf T}\) in actual reverse order,
\(Y=1-C\), and \(v\) is reversed \(b\).
The original numerical ordinary rule is the fixed
eight-node Lobatto rule, with positive pools \(\beta\).
The original Gram proof gives both
\(bF_5=0\) and \(bw\in U_r\) as **raw pointwise**
products. In particular \(bU_f=0\) and \(C(bw)=0\)
raw because \(Cw+u_H\in F_5\) for some \(u_H\in U_f\).
The outside-\(\theta\) local trace of
\(V=\operatorname{Ann}\ell\) is full raw space.
At each grid label there other than \(\theta\) the
ordinary form has exactly one ordinary-live raw,
which is clean; off that grid or the exceptional
clock all ordinary weights vanish.

Since the shared head is at zero, \(0\) is one of
the three distinct canceled roots of \(J_*\).
The other two are proper fixed roots, both unheaded.
At **either** of those two unheaded roots \(t\),
the true numerical \(d\) pool vanishes by the
signed barycentric formula: the reduced simple
hull is \((G/J_*)K\), and \(t\) is not a root of it.
The actual local trace at \(t\) is \(1,U_f\) and
\(d\) kills the actual localized \(U_f\).
Consequently \(d|_t=0\) literally if \(t\ne\theta\),
and \(d|_\theta\in\mathbb R\ell\) if \(t=\theta\).
These deductions do not use a square fit at zero
or at any other headed point.

Suppose the seven nonzero fixed inverse ordinary
labels are ordered by first physical weighted
debut \(a_1,\ldots,a_7\), and write \(r\) for the
actual raw of the sixth such debut. At most the
local shifts explicitly indicated below are used:
one may replace \(v\) by \(v-c\ell\) **in a
degree-six reverse scalar test only**. Both the
true primitive discrepancy and the effect of the
shift are in \(M_7^0\) by the actual \(N\ell\) flag.
There is no deletion of any physical row. Every
time a shift is used below the resulting labels
are still exactly these seven fixed labels.

The genuine input \(p_5(Y)=Y\prod_{j=1}^5(Y-a_j)\)
kills *all* ordinary weights strictly before \(r\),
including repeats and numeric inverse zero.
Thus the actual \(N(vp_5)\) is zero on that
entire prefix, and the true discrepancy there
is \(\Gamma\ell+dV_4\). The
[fixed marked primitive replay](../dirk14-m6-one-two-zero-bw-canceled-clean-reverse-debuts/README.md)
proves \(I p_5(a_j)\ne0\) at every one of its
five nonzero roots. Thus an unheaded canceled
proper label outside \(\theta\) cannot occur
among those first five.

We also use the following second marked source.
If the earlier raw \(v\) prefix at a protected
label \(a\) has zero **whole actual weighted tap**
to the sixth row \(r\), and \(d_r=\ell_r=0\),
use
\[
         p(Y)=Y(Y-Y_r)\prod_{a_j\ne a}(Y-a_j).
\]
It is still degree six, with five distinct fixed
nonzero roots. Its actual weighted advance at
\(r\) is zero: it kills the fifth-prefix weights
at every other label and the current diagonal,
and its value is constant at the protected
label whose weighted tap is zero. The true
\(M_7^0\) discrepancy on \(r\) is zero, so the
nonzero primitive \(Ip(Y_r)\) would force
\(v_r=0\), contradiction. This uses the
same fixed marked replay on the newly selected
five labels, not an elided first-debut test.

## 2. Reverse core at a different clock from the origin pole

If \(\theta\ne0\), then \(bw=0\) raw: its support
was contained in \(\theta\), but \(C(bw)=0\)
and \(\theta\ne0\). Thus all actual ordinary
rows have \(w=U_f=0\) and lie on the fixed grid
by the original terminal identity (at numeric
one only the literal terminal is possible).
The first physical forward row is the only
ordinary-live raw at numeric zero because
its full local trace is raw and it is clean.
Hence numeric zero is the **last** nonzero
inverse ordinary weighted debut.

The first five of the six proper inverse labels
must include at least one of the two canceled
proper labels. By §1 it must be \(\theta\), and
the other is the actual sixth \(r\). In particular
\(\theta\) is a proper unheaded canceled label
with \(d|_\theta\) proportional to \(\ell\).
On every earlier raw at this clock, the true
\(p_5\) discrepancy therefore gives
\(-v_j I p_5(1-\theta)=\zeta\ell_j\), with a
single constant \(\zeta\), including when \(v_j=0\).
The marked primitive is nonzero, so the whole
earlier weighted prefix on that block is a
multiple of \(\ell\). Its tap to \(r\) is the
same multiple of \((N\ell)_r=0\): \(\ell\)
is supported at \(\theta\), later sources do
not enter the causal row, and \(d_r=\ell_r=0\).
The second source of §1 now contradicts the
actual nonzero ordinary weight at \(r\).

## 3. Reverse core at the origin pole, with three actual raws

Now \(\theta=0\). The
[invariant fourth clock theorem](../dirk14-m6-invariant-fourth-two-nonzero-core-clocks/README.md)
pays that both true forward core axes have
nonzero distinct clocks, so \(U_f|_0=0\).
The actual zero-block trace is the two-dimensional
\(\operatorname{span}(1,w)\), because zero is a
head. Its annihilator has dimension one, so the
block has exactly three raw rows. The literal
first forward row is at zero with \(w_1=0\) by its
original \(F_6\) endpoint property. Since this
block is headed the three \(w\)-values are not
all the same.

If those values are distinct, the one-dimensional
annihilator \(\ell\) has all three entries nonzero
(by the two actual independent unit/head
columns on any two raws). Since \(bw\) is a
multiple of \(\ell\), its first actual entry
\(b_1w_1=0\) forces that multiple zero. Now all
ordinary zero-clock support is at the single raw
with \(w=0\), namely the literal origin. It
debuts last in inverse order, so some one of
the two unheaded canceled proper labels occurs
among the first five, impossible by §1.

Otherwise two raw profiles agree and \(\ell\)
is exactly proportional to their class
difference. There are two distinct \(w\)
values, one zero and one nonzero. The ordinary
mass on the nonzero class is zero by the true
zero numerical \(bw\) pool. There are exactly
two possibilities:

* **The zero class is a singleton.** It is the
  literal origin. The two nonzero-class weights
  are opposite, a multiple of \(\ell\) on that
  block. Shift away these two coefficients only
  for the degree-six tests as in §1. Then zero
  debuts last, and the same early proper canceled
  primitive contradicts the original \(M_7^0\)
  discrepancy. No equality with the modified
  array is claimed.

* **The zero class is doubled.** The remaining
  head raw has \(b=0\). The actual weighted
  debut of zero, in forward notation, must
  occur among the first five inverse labels:
  otherwise some unheaded canceled proper label
  would be there, forbidden by §1.
  Both unheaded canceled proper labels are
  consequently sixth and seventh, since the
  four other proper ones complete the first five.
  The earlier of the two zero copies is strictly
  before the sixth inverse actual row \(r\) and
  the second is the literal origin, last in actual
  inverse physical order. At \(r\),
  \(d_r=\ell_r=0\), so \((N\ell)_r=0\).
  The only nonzero entry of \(\ell\) in its
  causal prefix is on the actual early zero
  copy, so its incoming tap is zero, regardless
  of which signs or zeros the pair of ordinary
  weights has. This erases the whole earlier
  zero-clock weighted tap. Apply the second
  marked source of §1 with \(a=1\) (the
  reflected zero clock) to obtain the final
  contradiction. Both physical copies were kept.

This exhausts the original invariant affine origin
pole in the stated one-overlap three-cancellation
case. No degree-ten or higher \(d\)-square moment of
\(w\) was asserted, and the proper-pole case stays
separate.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify four canonical mathematical pins,
and cold-replay the marked reverse primitive gates
in their original independent exact modes.
No compiler, floating test, or unknown tableau
reduction is used.
