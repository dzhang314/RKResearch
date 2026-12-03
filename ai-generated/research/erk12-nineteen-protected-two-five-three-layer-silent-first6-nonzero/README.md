# Exclude all four nonzero-clock repeats at corrected-silent clean6

**Result.** In the real strict width-nineteen ordinary
rooted ERK12 protected two/five three-layer singleton
chart with nonzero marker and no shared fixed marker
root, retain the
[corrected-silent alternative](../erk12-nineteen-protected-two-five-three-layer-first-clean/README.md)
and first actual nonzero clean at physical6. If its four
earlier original dirty clocks are all nonzero, every
possible compulsory repeat at this clean is impossible.
This is the all-nonzero clock leaf, not an assertion about
the nonsilent alternative or other width-nineteen strata.

Normalize by the first nonzero clean clock, so it is 1,
and denote actual dirty clocks at 2,3,4,5, respectively,
by \(a,b,c,x\). They are pairwise distinct, all nonzero,
and actual clean6 requires \(1\in\{a,b,c,x\}\).
Let \(D=Lh,\ h(X)=10X^2-12X+3,\ L=-a^2/(2h(a))\).
The \(D\)-read at each actual dirty is nonzero.
Use true grade equal to rooted size minus one. Use the
original marked laws and definitions of \(\rho,\lambda,
B,T\) and \(m_j\) from the
[adjacent zero-clock analysis](../erk12-nineteen-protected-two-five-three-layer-silent-first6-no-early-zero/README.md).
The formulas for these fits and the actual raw4 taps
\(u(X),v(X)\) apply without any zero-clock hypothesis.
Original [nonstationarity](../erk12-nineteen-protected-two-five-three-layer-nonstationary-d/README.md)
gives \(\lambda\ne0\).

## 1. A paid raw4 equation with nonzero linear leader

As before, the true raw4 \(Ad\) law, checked with its
actual taps \(u(c),v(c)\) from the first two scalar
moments, gives
\[
     \mathcal G(c)=0,\qquad
     \mathcal G(X)=2G X-3(10ab-3)(4ab-a-b),
\]
where
\[
 G=340a^2b^2-240a^2b+45a^2-240ab^2+174ab-36a+
                       45b^2-36b+9 .
\]
The contextual divisions are by nonzero actual \(a,b\),
differences of dirties, and their \(D\)-reads. In particular,
\(\lambda=-3(4ab-a-b)/(2ah(b))\), so if \(G=0\),
this equation implies \(ab=3/10\). But on that relation
\(G=9h(a)^2/(20a^2)\ne0\). Thus \(2G\ne0\).
There is also the exact factorization
\[
  \mathcal G(1)=
       (14ab-6a-6b+3)(40ab-15a-15b+6).                      \tag{1}
\]

For the raw5 receiver, its earlier scalar donors are
exactly the actual origin and distinct \(a,b,c\). On
these four sites there is no raw/clean pooling.
The scalar cardinal gives its **actual** origin tap
\[
        \alpha_0=m_0-
         \frac{m_3-(a+b+c)m_2+(ab+ac+bc)m_1}{abc}.
\]
With \(B,T\) calibrated on the actual raw2,3,4 as in the
previous analysis, the two genuine raw5 marked residuals
are
\[
 \begin{aligned}
 E_A(X)&=L(10m_2-12m_1+3m_0)-D(0)\alpha_0
                                          -\lambda(X-a)D(X),\\
 E_C(X)&=L(10m_3-12m_2+3m_1)-T(X)D(X).
 \end{aligned}                                                    \tag{2}
\]
They must vanish at \(x\). The first subtracts the
actual origin contribution. The second already has
a factor of the clock in the marked input, so no
origin correction appears. Both also vanish at \(a,b,c\):
the actual earlier rows, padded by zero later taps,
have exactly the displayed scalar moments and marked
reads there. Thus divide each by the monic
\(\pi(X)=(X-a)(X-b)(X-c)\) to get degree at most one.
At \(x\) that division is valid by actual dirty distinctness.

## 2. Repeat with raw2 or raw3

If either \(a=1\) or \(b=1\), let \(u_0\) denote the
other of those two clocks, and set
\(P(u_0)=145u_0^2-102u_0+18\),
\(J(u_0)=335u_0^2-246u_0+45\).
The raw4 equation solves
\[
 c=\frac{90u_0^2-57u_0+9}{2P(u_0)},\qquad
 h(c)=\frac{3h(u_0)J(u_0)}{2P(u_0)^2}.
\]
Here \(P\) is positive on the reals by its discriminant
\(-36\); \(J(u_0)\ne0\) by the actual \(h(c)\ne0\).
The two factors \(3u_0-1,10u_0-3\) are also nonzero
because their product is the numerator of \(c\) up to
a nonzero constant and \(c\ne0\).

In both orientations the exact two residuals (2) after
division by \(\pi\) are nonzero scalar multiples of
\[
 \begin{aligned}
 E_A^{\rm lin}(X)
   &=(5800u_0^4-18000u_0^3+14862u_0^2-4788u_0+540)X\\
   &\quad+200u_0^4+4365u_0^3-4881u_0^2+1782u_0-216,\\
 E_C^{\rm lin}(X)&=(80u_0-30)X-55u_0+21 .
 \end{aligned}
\]
Their padded affine determinant is
\(-4(25u_0-9)h(u_0)J(u_0)\) in the indicated
orientation; no affine coefficient assumed nonzero.
The exact scalar multiples are recorded and verified
in the replay, using only the guards just proved.
Thus \(u_0=9/25\), which gives \(c=1\), prohibited
because one of the earlier raw2,3 already has clock 1.

## 3. Repeat with raw4

If \(c=1\), use the two factors in (1).
From the first, \(b=(6a-3)/(14a-6)\);
the denominator cannot vanish because at \(a=3/7\)
the residual independent of \(b\) is nonzero.
Then the exact genuine \(E_C/\pi\) in (2) is
\(3a^2(7a-3)/(4h(a)^2)\ne0\).
From the second, \(b=(15a-6)/(40a-15)\);
at \(a=3/8\) the residual independent of \(b\) is nonzero,
so that denominator is again nonzero. This time the
exact genuine \(E_C/\pi\) is
\(-15a^2(8a-3)(X-1)/(4h(a)^2)\).
Its only possible root is \(x=1=c\), also forbidden.

## 4. Repeat with raw5

Finally suppose \(x=1\), so \(a,b,c\ne1\).
The true \(A(Cd)\) primitive comparison at each of
the four earlier dirty rows is the same original
one from the early-clean proof: \(J[XD]-DB_2\)
vanishes at their four numerical clocks, with
\(B_2\in P_2\). Here \(J\) in this expression
denotes primitive from zero. At the actual dirty5
clock 1, \(J[XD](1)=0\) and \(D(1)\ne0\), so
\(B_2(1)=0\). On the first three dirty clocks
we can divide this comparison by \(X-1\).
Since \(J[XD](X)=L X^2(X-1)(5X-3)/2\),
it follows that the three values
\[
                    \frac{u^2(5u-3)}{2h(u)}\quad(u=a,b,c)
\]
are on one affine line. Taking the exact divided
difference gives the necessary polynomial
\[
 \mathcal P(c)=70abc-30(ab+ac+bc)+15(a+b+c)-9=0 .
\]
The nonzero divisors here are only the three actual
\(h\)-values and the three distinct clock differences.
Eliminate \(c\) with its already paid \(\mathcal G(c)=0\):
\[
       2G\mathcal P(c)-\mathcal P'(c)\mathcal G(c)
             =-3h(a)h(b)(40ab-15a-15b+6).
\]
Thus the second factor in (1) vanishes, so
\(\mathcal G(1)=0\). Since \(2G\ne0\) and
\(\mathcal G(c)=0\), \(c=1\). This contradicts
the distinct physical raw4/raw5 clocks in this orientation.

Run `python -B replay.py` with SymPy. It checks the exact
two original residuals in the first three placements,
both padded factor identities, and the all-distinct
affine interpolation gate. This uses no numerical
root isolation, original-row permutation or Lean
claim, and has no unrestricted stage-count consequence.
