# The silent three-layer old3-zero inlet cannot have first clean6

**Result.** In the original real strict width-nineteen ordinary rooted
ERK12 protected two/five **three-layer singleton** chart with no shared
fixed marker root, suppose the genuine
[corrected second \(d\)-mark is silent at the first nonzero clean](../erk12-nineteen-protected-two-five-three-layer-first-clean/README.md)
and the actual physical third stage has numerical clock zero. Then the
first actual nonzero clean cannot be physical 6. Its three possible
coincidences with earlier nonzero dirty clocks are all retained and
excluded. Combined with the separate first-clean5 result, this leaves
only \(c_3\ne0\) in this corrected-silent chart. No nonsilent case is
used or excluded here.

## 1. Two paid primitive laws on the literal fifth row

Normalize the first nonzero clean to clock 1 by scaling \(A\) with
its nonzero clock and \(d=Ac-c^2/2\) with its square. The four
intervening rows 2, 3, 4, 5 are actual dirties at four distinct
clocks \(a,0,b,x\). In particular \(a,b,x\ne0\), and the first
nonzero clean arrival at physical 6 requires \(1\in\{a,b,x\}\).
All three dirty values at \(a,0,b\) are nonzero.

The corrected-silent fit is
\[
 D(X)=L(10X^2-12X+3),\qquad L\ne0.
\]
At actual raw2, \(D(a)=-a^2/2\). Write
\(R_k=Ac^k-c^{k+1}/(k+1)\) for the original pure primitive
discrepancy. The genuine \(R_2\in dP_1\) law calibrated at the
actual raw2 and raw3 positions is
\[
 R_2=(a-C/3)d.
\]
Indeed \(A_{32}a=D(0)\), so its ratio at raw3 is \(a\),
and the true raw2 ratio is \(2a/3\).
At raw4 the only earlier nonzero scalar clock is \(a\); its
actual \(Ac^2=aAc\) comparing this \(R_2\) gives
\[
 D(b)=b^2-\tfrac32ab,\qquad
 L=-\frac{a^2}{2(10a^2-12a+3)}.
\]
The denominator here is nonzero from \(D(a)\ne0\).

The two genuine \(dP_2\) fits \(R_3=d\,B(C)\) and
\(A(Cd)=d\,T(C)\) are determined on the **actual** first three
dirty rows. Their exact calibrations are
\[
 \begin{array}{c|ccc}
 X&0&a&b\\ \hline
 B(X)&a^2&a^2/2&
       \big(a^2(D(b)+b^2/2)-b^4/4\big)/D(b)\\
 T(X)&-a^2/2&0&-\tfrac12a^2(D(b)+b^2/2)/D(b).
 \end{array}
\]
For the raw4 readings only the original tap to actual raw2 can
carry a nonzero clock; raw3 remains an actual dirty donor but its
\(c\) and \(Cd\) reads are zero. Interpolation uses \(a,b,a-b\)
and \(D(b)\) as nonzero denominators.

At a prospective raw5 clock \(X\), its genuine first three scalar
moments are therefore
\[
 m_1=D(X)+X^2/2,\quad
 m_2=X^3/3+(a-X/3)D(X),\quad
 m_3=X^4/4+B(X)D(X).
\]
There are only two earlier nonzero scalar donor clocks \(a,b\)
at this receiver, so
\[
       S(X)\coloneqq m_3-(a+b)m_2+abm_1=0.
\]
The first two moments also solve separately the **actual** taps
\(U,V\) to physical 2 and 4:
\[
 U=\frac{bm_1-m_2}{a(b-a)},\qquad
 V=\frac{m_2-am_1}{b(b-a)}.
\]
No zero-clock tap appears in \(Cd\). The independently paid
original mark at raw5 is consequently
\[
       M(X)\coloneqq UaD(a)+VbD(b)-T(X)D(X)=0.
\]
Both equations hold at \(X=x\), with no grade-five head or
division by an unknown raw5 tap.

## 2. All physical clock coincidences are impossible

If \(a=1\), the raw4 equation gives \(b=1/4\), using
\(b\ne a\). Then \(L=-1/2\) and the exact scalar residual is
\(X(X-1)(4X-1)(5X-2)/20\). Since \(x\) is distinct from
\(0,a,b\), \(x=2/5\). At that point \(M(x)=-81/2500\),
a contradiction.

If \(b=1\), the raw4 equation reduces, with an existing nonzero
denominator, to
\(3(a-1)(2a-1)(5a-2)/2=0\).
Here \(a\ne1\). For \(a=2/5\) the scalar residual is
\(-X(X-1)^2(5X-2)/4\), giving no new dirty clock.
For \(a=1/2\) it is
\(-X(X-1)(2X-1)(4X-3)/8\), so \(x=3/4\).
But \(M(3/4)=-9/512\), a contradiction.

Finally, take \(x=1\) with \(a,b\ne1\). The raw4 equation,
after division by the already nonzero \(a-b\), gives
\[
                 b=\frac{a}{10a^2-8a+2}.
\]
Its quadratic denominator is positive on the reals (negative
discriminant and positive leading coefficient), and also would
be a unit at any solution since \(a\ne0\).
Substitute this formula and the already calibrated \(L\) in
\(S(1),M(1)\). Their exact rational numerators have gcd proportional to
\[
                  (a-1)(2a-1)(5a-2)^2 .
\]
The replay derives it directly from the exact paid formulas,
including all factors. Simplifying the rational numerators
does not lose a solution: each original denominator is an
explicit product of the interpolation guards, the true
\(D(b)\ne0\), and the substitution guards above.
The only candidates remaining after \(a\ne1\) are \(a=1/2\)
or \(a=2/5\), which both give \(b=1\), contradicting this
literal dirty ordering.

Run `python -B replay.py` with SymPy. The script derives the
exact two physical residuals and all three coincidence tests
over the rationals, without reduction or numerical root
isolation. This is not a native Lean or new unrestricted
stage-count result.
