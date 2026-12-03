# A live zero-pooled vertical pair cannot supply a fourth exterior row

This is an all-placement local obstruction in the
[true vertical quadratic flag](../dirk14-three-copy-forced-vertical-quadratic/README.md).
Assume all relevant individual weights are live, there
is just one proper repeated label, and the original
vertical \(G\) pair has **zero pooled scalar mass**.
The first proper label is its earlier physical copy,
normalized to \(Y=1\). Its two actual \(g\) values are
then both \(1/6\). The six scalar and three marked
original read laws of the quadratic flag are retained,
not inferred from a numerical completion.

There can be at most three distinct nonzero proper
labels other than that pair. This leaves the
[exact scalar-attached rational six](../dirk14-three-copy-vertical-zero-pool-scalar-six/README.md)
valid as stated and shows why it cannot extend to a
complete all-live one-pair fold. Nonzero pooled scalar
pairs, zero-weight physical rows, and other old ranks
are not covered.

## Initial exterior reads, with or without the return

Write \(r,u,z\) for the first three exterior proper
labels, if reached. At \(r\) the true scalar moments
and \(\widehat A g=h_r\) give the proper taps
\(6h_r,r/2-6h_r/r\) and
\[
 h_r=\frac{r^3}{36(r-1)},\qquad \lambda=3(r-1)(r-2).
\]
So \(h_r\ne0\). When the return at \(1\) has not occurred,
or if it has occurred with \(h=0\), the true \(g\) and
\(h\) inputs are numerical-clock functions on the
available donors. A sum of taps at the two copies
then gives their actual contribution to these inputs;
no collapse of rooted rows is made.

Here is why returns before the third exterior always
have \(h=0\). Compare the two literal rows at \(1\).
Their \(g\) is the same, so on any scalar polynomial
\(f\in P_5\) the difference is \(h_d\mathcal T(f)(1)\),
where \(h_d\) is the second copy's height and
\[
 \mathcal T(1)=\mathcal T(Y)=\mathcal T(Y^2)=0,\quad
 \mathcal T(Y^3)=\lambda,\quad
 \mathcal T(Y^4)=P,\quad \mathcal T(Y^5)=C.
\]
The actual \(g\) input is the interpolation of its
original values, vanishing at zero and the preceding
exterior donors and equal to \(1/6\) at \(1\).
The two original \(g\) output targets differ by
\(h_d\). If zero or one exterior donor is already
present, the interpolant has degree at most two,
so this forces \(h_d=0\). If exactly two are present,
the interpolant is
\(Y(Y-r)(Y-u)/(6(1-r)(1-u))\).
A nonzero \(h_d\) would require
\(\lambda=6(1-r)(1-u)\), or \(r=2u\).
That is impossible at the actual \(u\) row, as
shown next. Earlier returns are already decided
before using any subsequent \(u\) formulas.

For \(u\), the three proper moment equations and
the \(g\) read give
\[
     36(r-1)(2u-r)h_u=u^3(2r-u).
\]
The original equation excludes \(2u=r\) without
division. Also \(h_u=0\) is impossible: the \(g\)
test would make the numerical tap to \(1\) zero,
and the \(h\) test would make the tap to \(r\)
zero. The two pure scalar moments on the sole
remaining proper donor \(u\) require different
selves \(u/2,u/3\). The live \(h_r,h_u\) fix the
actual affine \(P,Q\) ratios. This verifies the
preceding two-exterior return guard.

At \(z\), the first four proper scalar powers and
the original \(g\) action give the linear equation
\[
 \begin{split}
 36(r-1)D(z)h_z&=-z^3(2r-u)\bigl(10ru-5(r+u)z+3z^2\bigr),\\
 D(z)&=r^2u+ru^2+(4r^2-13ru+4u^2)z .
 \end{split}
\]
If \(h_z=0\), the \(g\) test makes the tap to \(1\)
zero, and the \(h,Yh\) tests force both taps to
\(r,u\) to vanish since their heights are live
and distinct clocks. The same pure scalar
contradiction on the sole donor \(z\) follows.

When \(D(z)\ne0\), the true \(h\) comparison after
this scalar solve has residual
\[
 \frac{z^3(z-r)(z-u)
       \{ru(r+u)+(r^2-4ru+u^2)z\}^2}
      {12(r-1)(r-2u)D(z)^2}.
\]
Thus any separated \(z\) is
\(z=-ru(r+u)/(r^2-4ru+u^2)\); the latter denominator
is forced live by the original square and
\(ru\ne0\).

At \(D(z)=0\) the original scalar numerator must
vanish too. In \(s=u/r,t=z/r\), the linear and
quadratic equations have resultant
\(18s(2s-5)(5s-2)(s^2-3s+1)\).
The cases \(s=5/2,2/5\) force collisions,
and \(s=0\) was excluded. For
\(s^2-3s+1=0\), the pole forces the same clock
\(z=r+u=-ru(r+u)/(r^2-4ru+u^2)\).
The **original** \(h\) residual in this quadratic
field is a square in \(h_z\) with leading
coefficient \(-3(r-1)(s-1)/(r^2(1+s))\ne0\).
Its unique root is exactly the cancellation
of the regular \(h_z\) formula. Thus both
cases give the same true height
\[
 h_z=-\frac{r^3u^3(r+u)^2(2r-u)(5r^2-14ru+5u^2)}
             {36(r-1)(r^2-4ru+u^2)^4}.
\]
This explicitly includes the true scalar polar,
and the live-height guard implies
\(5r^2-14ru+5u^2\ne0\).
Now \(C,R\) are fixed by the actual three
exterior \(h\)-read ratios at \(r,u,z\).

## The two original mixed equations forbid a fourth exterior

Put \(F=Y(Y-r)(Y-u)(Y-z)\) and let \(p\in P_3\)
interpolate the original exterior heights at those
four labels, including zero. On those earlier
donors and the earlier copy of \(1\),
\(g=cF\) with \(c=1/(6F(1))\).
Define the polynomials
\[
 \begin{split}
 N&=-J^2F,\qquad
 W=Y\mathcal T(F)-\mathcal T(YF)-(Y-1)/c,\\
 V&=\mathcal T(Yp)-Y\mathcal T(p)
                       +6(Y-1)p(1)+YQ-R .
 \end{split}
\]
For a fresh proper label \(Y=y\) with current
height \(k\), the original scalar input \((Y-1)F\)
vanishes on all preceding donors, so its
current action is the actual self times
\((y-1)F(y)\). Subtract the original \(g\)
input from its scalar interpolant \(cF\):
the only difference is the current self
coordinate, with current \(g=0\).
Eliminating that same self by the scalar
\((Y-1)F\) test gives the undivided condition
\(N(y)=kW(y)\).

Similarly \(p\) and \(Yp\) represent the earlier
inputs \(h+6p(1)g\) and \(Yh+6p(1)g\).
Their remaining current differences are
\(k-p(y)\) and \(y(k-p(y))\). Take the
original \(Yh\) comparison minus \(y\)
times the \(h\) comparison: the self
terms cancel, giving \(kV(y)=J^2p(y)\).
Both derivations hold with the pair absent
or present with flat height zero. They
divide by neither \(k\) nor \(W(y)\).

The exact symbolic identity from the literal
six-row scalar ratios is
\[
 N V-(J^2p)W
   =-\frac{Y^2 F\{ru(r+u)+(r^2-4ru+u^2)Y\}^2}
                 {60(r-2u)(2r-u)(5r^2-14ru+5u^2)} .
\]
All denominators were guarded in the original
earlier rows. At a fresh proper receiver its
numerator can vanish only at \(Y=z\), not
a fresh receiver. This includes all poles
of the proposed seventh height.

## A delayed return itself cannot open a new height

If the second copy comes just after the
third exterior, those earlier exterior
rows were computed with the actual earlier
copy only. Suppose the second height
\(h_d\) at \(1\) were nonzero. The scalar
\((Y-1)F\) is identically zero on its
available donors and on the earlier copy's.
The two rows have the same \(g\), so their
scalar difference forces \(W(1)=0\).
The original input \((Y-1)h\) agrees with
\((Y-1)p\) on every available physical
donor of both rows: in particular it is
zero at **both** copies even with the
new \(h_d\). The difference of the actual
\(Yh-h\) comparisons at the same clock
therefore forces \(V(1)=0\). But the
factored mixed identity at \(1\) is
nonzero since \(F(1)\ne0\) and
\(\{ru(r+u)+(r^2-4ru+u^2)\}\ne0\)
by \(z\ne1\). Thus this delayed return
must also be flat.

A still later return would already need a
fourth exterior before it, which was
just excluded. This covers all physical
placements in the zero-pooled case
under the stated live normalization.
The exact attached six is valid; it
is the next true row, and hence
completion of this chart, that fails.
The nonzero-pooled vertical pair with
a different return timing remains
outside this result.

## Replay

Both symbolic executables compute actual
scalar/marked polynomials and their exact
factors. The first covers the original
sixth polar; the second the two undivided
mixed equations, using no numerical fit.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B sixth.py | diff -u expected-sixth.txt -
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B seventh.py | diff -u expected-seventh.txt -
