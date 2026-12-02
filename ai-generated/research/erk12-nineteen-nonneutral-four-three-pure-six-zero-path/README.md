# A genuine grade-five defect forces a two-tap path to a grade-six clean stage

**Result.** Retain the original real strict nineteen-stage ordinary rooted
ERK12 [escaping nonneutral four/three first-six hypotheses](../erk12-nineteen-nonneutral-four-three-first-six/README.md),
including the protected flags and \(w=Ad\notin U\) for \(d=Ac-c^2/2\).
Call a physical stage **pure-six zero** if every actual column of
\(F_6\) has zero read there (grade equals rooted size minus one).
An original pure-six-zero stage with nonzero clock cannot occur
before physical 9. If \(c_6\ne c_7\), it cannot occur before
physical 10. In the respective first possible cases, there is
an exact nonzero two-edge causal path below.
This is independent of binary/nonbinary later \(a\) and of any
numerical coincidence of a dirty clock with an accessory.
No order-preserving quotient or score sign is used.

## 1. One corrected input works even on the dirty coordinates

Use \(t=c_3\ne0,\ \theta=c_2\ne0,\ x=c/t,\ A_0=A/t,\)
\(V=w/w_3\) and the actual \(W=A_0((x-1)V)\in F_5\).
Thus \(w_3=-\theta t^2/4\ne0\), \(d_2=-\theta^2/2\), and \(d\)
has exactly its one numerical clock \(\theta\) and constant
nonzero amplitude \(d_2\) on its support.
The first-six proof gives \(V=0\) on that support,
\(A_0V=(1-x)V\), and \(F_5=\mathbb R d+\mathbb R W+VP_2(x)\).
It does **not** assert \(W=0\) on every later dirty row.
Let \(\mathcal D\) denote the actual support of \(d\).
For any integer \(j\ge1\) the aggregate actual contribution
of \(\mathcal D\) to \(A_0 x^j\) is exactly
\(x_2^{\,j-1}V_i/2\) at receiver \(i\):
\(w_i=A_{i,\mathcal D}d_2\), with
\(w_3/(td_2)=1/(2x_2)\).
This identity is on the actual full matrix, not a pruning.

Let \(M_j(i)=\sum_{r\notin\mathcal D}(A_0)_{ir}x_r^j\).
At a nondirty receiver the true first four compensated equations
are precisely the
[seventh-row calibrated primitives](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md):
\[
 M_1=(z^2-v)/2,\quad M_2=(z^3-v)/3,\quad
 M_3=(z^4+(z-2)v)/4,\quad
 M_4=(z^5-W_i+(z^2+z-3)v)/5,
\]
where \(z=x_i,v=V_i\).
These formulas are calibrated by the original first-six rows
on the global \(F_3,F_4,F_5\) coefficients; the same compensation
applies to any nondirty receiver, not only the first seven.
At a dirty receiver, comparison with actual physical2
gives \(M_1=M_2=M_3=0\) and \(M_4=-W_i/5\).
Indeed the primitive discrepancies are in
\(\langle d,V, xV,W,x^2V\rangle\) with the true degree limits;
\(x,d,V\) equal the physical2 reads, while \(W_2=0\).
For the quartic the globally calibrated \(W\)-coefficient is
exactly \(-1/5\). The dirty pooled taps vanish here since \(V_i=0\).

Put
\[
 \begin{gathered}
 H(X)=X^2(2-X),\quad
 W_0(X)=-X^3(3X^2-15X+20)/12,\quad W_1(X)=(14-3X^2-3X)/12,\\
 \mathfrak D=W-W_0(x)-W_1(x)V+\frac{W_0(x_2)}{d_2}d .
 \end{gathered}
\]
This is an actual grade-five column with scalar model \(-W_0\):
the terms \(W,W_1 V,d\) are actual pure \(F_5\), and \(W_0(x)\)
is its genuine scalar bush polynomial. The dirty correction is
essential: on a dirty row \(\mathfrak D=W\), not assumed zero.

On nondirty donors write
\((x-2)V=-x^2(x-2)^2+(x-2)(V-H(x))\).
The actual \(W-A_0V=A_0((x-2)V)\) relation, with \(V=0\)
on dirty donors, gives \(W_i-(1-x_i)V_i\) equal to
\(-M_4+4M_3-4M_2\) plus the explicit unmatched donor sum.
Substituting the four true equations just proved gives,
on **every original physical receiver**, the identity
\[
 \mathfrak D_i=
 \frac54\sum_{\substack{r<i\\d_r=0}}
 (A_0)_{ir}(x_r-2)\bigl(V_r-H(x_r)\bigr).                        \tag{1}
\]
At a dirty receiver the same calculation reads
\(W_i=W_i/5+\sum\), giving precisely (1), so no claim on
\(W|_{\mathcal D}\) or on any dirty spare accessory is needed.

## 2. Positive pure-six primitive and the first two-edge paths

At an actual pure-six-zero \(i\),
\(A_0(W-W_1(x)V+(W_0(x_2)/d_2)d)\) has zero read
since all these genuine advances lie in \(F_6\).
The actual scalar primitive \(A_0 W_0(x)\) differs from
\(I W_0(x)\) by a genuine \(F_6\)-column
(\(I\) denotes integration from zero in normalized \(x\)).
Thus exactly
\[
       (A_0\mathfrak D)_i
       =\frac{x_i^4\big((x_i-3)^2+1\big)}{24}>0
                           \quad\text{if }x_i\ne0 .               \tag{2}
\]
The positivity uses only the real ordered field; no inequality
on individual taps or weights is imposed.

In (1), all original nondirty donors through physical6 have
zero unmatched term: the origin, old3 and old6 are harmonic;
on the true same-clock 4/5 pair the factor \(x_r-2\) is zero
regardless of amplitude, and row2 is dirty.
Thus \(\mathfrak D_i=0\) for **all actual rows through 7**.
If physical6 and 7 have distinct clocks, the true seventh-row
result also makes old7 harmonic, so \(\mathfrak D_8=0\)
(including if 8 is dirty).
Consequently (2) forbids a nonzero-clock pure-six-zero row
through 8, or through 9 with distinct 6/7, by strictness.

If \(c_6=c_7\) and actual row9 is pure-six zero at \(z=x_9\ne0\),
the only possible nonzero previous \(\mathfrak D\)-read is physical8,
and there only nondirty old7 can contribute in (1).
Thus exactly
\[
 (A_0)_{98}(A_0)_{87}(x_7-2)\big(V_7-H(x_7)\big)
              =\frac{z^4((z-3)^2+1)}{30}.
\]
In particular both actual taps are nonzero.
If \(c_6\ne c_7\) and actual row10 is pure-six zero at \(z=x_{10}\ne0\),
the only possible nonzero earlier \(\mathfrak D\)-read is physical9,
and there only physical8 can contribute in (1).
Hence physical8 is nondirty and
\[
 (A_0)_{10,9}(A_0)_{98}(x_8-2)\big(V_8-H(x_8)\big)
              =\frac{z^4((z-3)^2+1)}{30}.
\]
This also makes both original taps nonzero.
The intermediate stage 8 in the first path, or stage 9
in the second, need not be nondirty unless the additional
true \(W|_{\mathcal D}=0\) is known. This point is why the
single genuine correction in \(\mathfrak D\) is retained.
There is no new unrestricted bound or native Lean claim.
