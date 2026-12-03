# The corrected-silent first-clean6 inlet has no zero dirty clock

**Result.** Retain the original real strict width-nineteen ordinary
rooted ERK12 protected two/five three-layer singleton chart with
nonzero marker and no shared fixed marker root. Assume the
[corrected-silent alternative](../erk12-nineteen-protected-two-five-three-layer-first-clean/README.md)
and first actual nonzero clean at physical6, with physical3 at
a nonzero clock. Then both physical4 and physical5 have nonzero
clocks. In particular all four original preceding dirty clocks
are nonzero. Their distinctness is the original singleton
distinctness for the **dirty** locations; the compulsory
raw/clean coincidence remains. This is not an exclusion of this
no-zero configuration or of the nonsilent alternative.

Use normalized clock of first nonzero clean equal to 1; denote
the four earlier original dirty clocks by \(a,b,c,x\), in
actual physical order 2,3,4,5. Here \(a,b\ne0\),
\(a,b,c,x\) are pairwise distinct, and the first-clean cap gives
\(1\in\{a,b,c,x\}\). Their actual dirty amplitudes are
\(D=Lh\), \(h(X)=10X^2-12X+3\), with all \(D(a),D(b),D(c),D(x)\)
nonzero, and \(L=-a^2/(2h(a))\).
Let \(R_j\) stand for \(Ac^j-c^{j+1}/(j+1)\) on the original
vector (here \(c\) in that expression denotes the full clock
vector). The original \(F_3=dP_1,F_4=dP_2\) give
\(R_2=d\rho(C),\, Ad=\lambda(C-a)d,\,R_3=dB(C),\,
A(Cd)=dT(C)\), with the indicated affine or quadratic true fits.
The [nonstationary theorem](../erk12-nineteen-protected-two-five-three-layer-nonstationary-d/README.md)
gives \(\lambda\ne0\); no sign of any tap is used.

For a dirty receiver at \(X\), its actual scalar moments are
\(m_0=X,\ m_1=X^2/2+D(X),\
m_2=X^3/3+\rho(X)D(X),\
m_3=X^4/4+B(X)D(X)\).
The literal raw2,3 calibrations are
\[
 \rho(a)=2a/3,\quad \rho(b)=[a m_1(b)-b^3/3]/D(b),
 \quad \lambda=-a m_1(b)/(2(b-a)D(b)).
\]
At the actual fourth row the only earlier nonzero donor
clocks are \(a,b\). Their separate taps, at a candidate \(X\),
are
\[
 u(X)=\frac{bm_1(X)-m_2(X)}{a(b-a)},\qquad
 v(X)=\frac{m_2(X)-am_1(X)}{b(b-a)} .
\]
The true marked law is \(G(c)=0\), where
\(G(X)=u(X)D(a)+v(X)D(b)-\lambda(X-a)D(X)\).

## 1. Raw4 cannot be zero

If \(c=0\), exactly
\[
     G(0)=-\frac{3a^2(10ab-3)(4ab-a-b)}
                          {4h(a)^2h(b)},\qquad
     \lambda=-\frac{3(4ab-a-b)}{2ah(b)} .
\]
The nonstationary guard therefore gives \(b=3/(10a)\).
At raw5 the earlier nonzero scalar donors are **still** only
\(a,b\), because raw4 is an actual zero-clock dirty. Thus the
same scalar inversion \(u(X),v(X)\) gives these taps at raw5.
The quadratic \(T\) is fixed from its three genuine dirty
reads at \(a,b,0\), with values
\[
  0,\quad m_1(b)D(a)/D(b),\quad
        [u(0)aD(a)+v(0)bD(b)]/D(0).
\]
The actual raw4 zero-clock tap into raw5 does not appear
in \(A(Cd)\). Consequently the actual raw5 \(X=x\)
must make the following true read difference vanish:
\[
 u(X)aD(a)+v(X)bD(b)-D(X)T(X)
     =-\frac{X^2 a(a-X)(10aX-3)}{6h(a)} .
\]
All its roots \(0,a,b\) are already dirty, a contradiction.
This first exclusion only needs the original nonstationary
three-layer fit and the stated silent normalization, not the
location of the clean-clock repeat within the first four dirties.

## 2. Raw5 cannot be zero

Suppose \(x=0\), so \(a,b,c\) are all nonzero. Exactly one of
these three dirty clocks is 1. On every donor strictly before
each of the first four dirties, the true \(Cd\) agrees with
the scalar \(cD(c)\), including the original origin because
of the factor \(c\).
Hence the genuine primitive law in the
[early-clean proof, §1](../erk12-nineteen-protected-two-five-three-layer-first-clean/README.md#1-four-root-cap-on-the-first-nonzero-clean-row)
gives a polynomial \(J[XD]-D B_2\) that vanishes at the
actual dirties \(a,b,c,0\), for \(B_2\in P_2\).
At 0 and 1 the primitive is zero, so \(B_2\) vanishes at
both, as \(D\) does not. Write \(B_2=L k X(X-1)\).
Since
\[
       J[XD]=\tfrac L2 X^2(X-1)(5X-3),
\]
the other two nonzero dirty clocks \(e,f\), distinct from 1
and from each other, satisfy
\(e(5e-3)=2k h(e)\) and \(f(5f-3)=2k h(f)\).
Their exact difference after cross-multiplying is
\(-3(e-f)(10ef-5e-5f+3)\). Thus
\[
                     f=\frac{5e-3}{5(2e-1)} ,
\]
where \(e=1/2\) could not satisfy the original pair equation.

Independently, calibrate \(B\) with the **actual** raw2,3,4
values
\[
 a^2/2,\quad [a^2m_1(b)-b^4/4]/D(b),\quad
                  [u(c)a^3+v(c)b^3-c^4/4]/D(c).
\]
At raw5 only the four distinct scalar labels \(0,a,b,c\)
are available, one per original donor. Its actual origin
tap \(\alpha_0\) is the \(m_0,\ldots,m_3\) read of the
cubic scalar cardinal at 0,
\[
 \alpha_0=-\frac{m_3-(a+b+c)m_2+(ab+ac+bc)m_1}{abc},
\]
with \(m_0=0\) and the other moments evaluated at 0.
The independent true \(Ad\)-read at raw5 therefore gives
\[
              L[-12+10\rho(0)-3\alpha_0]+\lambda a=0 .
\]
The term with \(\alpha_0\) subtracts the actual origin's
scalar \(D(0)\), since its true \(d\) is zero; \(D(0)\ne0\)
was canceled throughout. This is distinct from the paid
\(Cd\)-comparison above.

The replay uses the last equation and \(G(c)=0\).
For each of \(a=1,\ b=1,\ c=1\), substitute the
already paid expression for \(f\) in terms of the other
actual dirty coordinate \(e\). In **each** orientation the
two exact rational numerators have gcd proportional to
\(h(e)=10e^2-12e+3\). All denominators before cancellation
use only actual nonzero \(a,b,c\), differences between
these dirties, their genuine nonzero \(D\)-reads, and
the just-proved \(2e-1\ne0\). Thus a real solution
would force \(D(e)=0\) on an actual dirty, impossible.

Run `python -B replay.py` with SymPy. It checks the exact
marked factor for the first case and all three rational
gcds for the second. This is not a native Lean proof or
a new general stage-count bound.
