# The original reflected primitive closes all three linear cubic residuals

**Result.** Forms I, II and IV of the
[variable-cubic fit](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md)
are impossible in the protected real strict width-nineteen
aligned ordinary ERK12 full-spread \((f_5,f_6)=(5,7)\)
chart with \(\dim L_4=4,\dim L_5=5,\ r=6,\ q=5,\ Bw\ne0\).
The obstruction uses one genuine original row and no
assumption of an ordinary transposed tableau.
[DISPATCH.md](DISPATCH.md) records separately how this
closes the entire coupled head cell, and what remains
outside it.

All indices below are actual physical positions.
Keep \(C=\operatorname{diag}(c),Y=I-C,B=\operatorname{diag}(b)\),
\(W=\operatorname{Ann}(E_6)=L_5=sP_4(C),\ s=Bw\), and
\(h=2bYA-bY^2=sL(c)\), \(0\ne L\in P_1\). In the three
forms of interest \(d\in U=\mathbb R e_2\), with \(b_2=0\)
and \(w_2=0\). Every other row is either head-active
(\(w_i\ne0\), necessarily living) or honest through six
(\(w_i=0,\ i\ne2\)). The true marker has identity
\[
       F(c)=e_{19}+u_0+wQ(c),\qquad
       F=XD,\quad D=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
Write \(\Xi=Z(D)\) for its five original fixed interior
roots. Genuine honest clocks lie in \(\{0,1\}\cup\Xi\),
and every honest \(e_i\) is actual \(E_6\). The fit packet
§3 proves their **individual** ordinary weights are the
strictly positive fixed Lobatto weights, including both
endpoints; it assumes neither positive active weights nor
separation of active and honest clocks.

## 1. The same pointwise square-cleared read in all three forms

In each of I, II and IV the fit packet gives a monic
cubic divisor \(Z\mid D\), and the corrected model
\(G\) proportional to \((X-\eta)Z\), where
\(\eta\notin\{0,1\}\cup\Xi\). There is a nonzero
scalar \(\kappa\) such that the original reads satisfy
\[
                   w_i L(c_i)^2=\kappa Z(c_i)
                           \quad (w_i\ne0).                   \tag{1}
\]
Here is the check including the possible head peers
at each special label.

* **I.** By \(L\) constant, \(R\mid P\) and the fixed
  factor \(Z=P/R\) up to scale, \(w_i=P(c_i)/R(c_i)\)
  when \(R(c_i)\ne0\) is proportional to \(Z(c_i)\).
  At a possible actual root \(\eta\) of \(R\), the
  exact polynomial fit \(FR=QP\) gives \(Q\) proportional
  to \(F/Z\). Since \(F(\eta)\ne0\), the actual model
  relation yields the same \(w_i\) reading.
* **II.** Let \(\lambda\) be the sole missed nonzero
  active label, a root of both \(L\) and \(R\), with
  \(P(\lambda)\ne0\). It is in \(\Xi\). The common
  factor of \(P,R\) is proportional to \(X-\eta\);
  thus \(R\) is proportional to
  \((X-\eta)(X-\lambda)\), \(P\) is proportional to
  \((X-\eta)P_0\), and \(Z=(X-\lambda)P_0\) up to
  scale. For every active clock outside
  \(\{\eta,\lambda\}\) the regular pointwise fit gives
  \(w_i\) proportional to \(P_0(c_i)/(c_i-\lambda)\).
  At \(\eta\) the cancelled exact polynomial fit
  gives \(Q\) proportional to \(F(X)(X-\lambda)/P_0(X)\),
  nonzero there. The actual marker restores the same
  equality. At each active physical peer of \(\lambda\)
  both sides of (1) are zero, without imposing any
  value on its actual \(w_i\).
* **IV.** Here \(R=L R_1\), \(R_1\) proportional to
  \(X-\eta\), \(H\) proportional to \((X-\eta)Z\), and
  \(H(\lambda)\ne0\) at the unique root \(\lambda\) of
  \(L\). In particular \(\lambda\ne\eta\), and no
  active read can be at \(\lambda\). The actual mixed
  fit \(L(c_i)v_i=H(c_i)\) gives
  \(w_i L(c_i)^2 R_1(c_i)=H(c_i)\).
  This gives (1) except possibly at \(\eta\).
  At that label the exact fit \(F R L=QH\), cancelled
  by \(X-\eta\), gives \(Q\) proportional to \(F L^2/Z\),
  nonzero there. The marker gives the same equality
  (1) at all such active peers as well.

All cancelled polynomials differ by fixed nonzero
scales only. No pointwise division at a possible
occupied exceptional clock is used.

## 2. Original strict row evaluation and its true grade cap

For a scalar polynomial evaluated on a diagonal,
use \(Z(C)=\operatorname{diag}(Z(c_i))\).
Form this actual row on all nineteen coordinates:
\[
                   q=b Y Z(C)-\kappa^{-1}h L(C)Y .
\]
Since \(h=sL(c)=BwL(c)\), (1) makes \(q\) zero
on **every active physical row**, individually
rather than after pooling. At raw 2 both \(b_2\)
and \(h_2\) are zero. At any honest row \(i\) the
actual read is just \(q_i=b_i Y_i Z(c_i)\).
Choose the latest original index \(i\) at which
\(q_i\ne0\). Such a read exists: origin is honest
with strictly positive ordinary weight, \(Y_1=1\)
and \(Z(c_1)=Z(0)\ne0\). Equivalently one can
choose among later nonzero components, including
the actual omitted honest interior sites already
earned in the fit packet. That index is honest,
has \(b_i\ne0\), and \(Y_i Z(c_i)\ne0\).
Every strict successor has zero \(q\), whether an
active peer at a repeated clock, a raw row, an
honest zero of the cubic, the unit, or a row
without a score. Thus \((qA)_i=0\) by actual
strict causality.

The true row \(h L(C)Y A\in L_5=W\): \(h\) costs
two, the affine \(L(C)\) at most one, \(Y\) one,
and \(A\) one. Its read at every honest coordinate
is zero because that coordinate axis belongs to
\(E_6\).

Put \(\widetilde Z(X)=Z(1-X)\) and
\(M(X)=X\widetilde Z(X)\), so
\(bY Z(C)=bM(Y)\) with \(\deg M=4\).
The true row
\[
                       b M(Y)A-b (JM)(Y)
\]
belongs to \(W\). Indeed for any true \(E_6\) column with
scalar model \(p\), both ordinary reads are genuinely
paid at cost at most \(6+5=11\). For \(M(X)=X^j\) the
scalar equality is
\[
       \int_0^1(1-X)^j (Jp)(X)\,dX
          =\frac{1}{j+1}\int_0^1(1-X)^{j+1}p(X)\,dX ,
\]
where integration by parts uses \(Jp(0)=0\);
\(j\le4\), so the model on the right is exactly
that of the stated marked row. Linearity handles
\(M\). Therefore its read at the chosen actual
honest index also vanishes, giving
\[
               0=(qA)_i=b_i\, J[X\widetilde Z](Y_i).
\]

The five fixed roots are stable under reflection since
\(D(1-X)=-D(X)\). Here \(Y_i\in\Xi\cup\{1\}\) and
\(\widetilde Z(Y_i)=Z(c_i)\ne0\); \(\widetilde Z\) is
a nonzero multiple of a monic cubic divisor of \(D\).
The exact omitted-factor input is precisely
\(J[X Z(1-X)](Y_i)\), with an \(X\) factor even if
the latest honest read is the physical origin.
The fixed-factor test of the
[constant-cubic normalization](../erk12-nineteen-aligned-five-seven-six-head-constant-cubic/README.md#1-the-raw-tap-is-literally-zero-at-each-honest-nonzero-receiver)
proves this primitive nonzero, a contradiction.

For an independent restricted replay, [replay.py](replay.py)
and [ReflectedCubicGates.lean](ReflectedCubicGates.lean)
check the reflection and the 30 cases of this exact
cubic gate, scaled by 60, with product \(158\bmod479\).
All roots of \(D/132\) have distinct reductions
\(64,163,240,317,416\), avoiding 0 and 1, at a place
over 479. Reflection and the nonzero evaluation
guard survive. Thus the modular check certifies
each characteristic-zero orientation including
\(Y_i=1\), not just a numerical receiver. The actual
advance and order deductions above are written.
