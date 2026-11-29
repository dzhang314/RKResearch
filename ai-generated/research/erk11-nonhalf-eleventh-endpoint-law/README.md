# An exact eleventh-row law in the all-live nonhalf ERK11 endpoint chart

**Result.** In the maximal all-live rank-two nonhalf endpoint case of a
17-stage ERK11 method with four distinct literal late carrier abscissae, the physical row 11 obeys one of the following:
- if it is a carrier, its scalar clock already occurs on one of the four
  literal late carrier rows 12, 14, 15, 16;
- if it is clean, its clock is \(c_{13}\), \(1\), or \(c_{12}\).

In particular, with ten distinct carrier clocks, row 11 is clean.
With seven distinct active clean clocks, the last early clean therefore
occupies row 11 and **its clock equals that of row 12**, a different
physical stage type. The law does not by itself rule out that collision.
Neither the linear versus quadratic carrier-profile split nor a
nonzero forward grade-five residual is needed. The post-premise
argument is over fields paying \(11!\); the unrestricted real stage
interval remains **17–18**.

We use the [two-generator endpoint tail](../ERK11-TWO-GENERATOR-ENDPOINT-TAIL.md)
and the [maximal all-live nonhalf facts](../ERK11-ALL-LIVE-ENDPOINT-REDUCTION.md).
Here grade means rooted degree minus one, \(\delta=Ac-c^2/2\), and
\(C=\operatorname{diag}(c)\). Write \(\theta=c_{13}=1-y\),
\(\zeta=c_{12}=1-ty\), and \(Y=1-X\); \(y\ne0,\ t\ne0,1\).
Every physical carrier has \(\delta_i=\epsilon Q(c_i)\), with
\(\epsilon\ne0\), for the nonconstant polynomial
\(Q=2(t-2)Y^2+3yY-ty^2\). In particular
\(Q(\theta)=y^2(t-1)\ne0\) and \(Q(1)=-ty^2\ne0\).
All \(b_i\) are nonzero.

## 1. The crossed primitive is exactly a clock multiplier

The inherited two exact grade-six weighted outputs factor on the
first eleven numerical stage coordinates. Their scalar weights,
after rescaling by nonzero factors, are
\[
 W_1(X)=Y^2(Y-y)^2,\qquad
 W_2(X)=Y(Y-y)\bigl(ty-(2t-1)Y\bigr).
\]
Let \(J_i(X)=\int_X^1 W_i\). If \(w=1-X\), then
\[
 \begin{aligned}
 J_1(X)&=w^3(6w^2-15yw+10y^2)/30,\\
 J_2(X)&=-w^2\bigl(3(2t-1)w^2-4(3t-1)yw+6ty^2\bigr)/12 .
 \end{aligned}
\]
In particular \(J_1(\theta)=y^5/30,\ J_2(\theta)=-y^4/12\).
The exact crossed factor, with its sign and scale, is
\[
 J_2(\theta)J_1(X)-J_1(\theta)J_2(X)
   =-\frac{y^4}{60}w^2(w-y)^2(w-ty)
   =\frac{y^4}{60}(X-\zeta)W_1(X).                         \tag{1}
\]

Take the **actual** grade-five lift \((V,P)\) of the eleventh
coordinate vector on the first eleven physical rows. This lift
exists because the numerical restriction of \(E_5\) to that literal
prefix has rank eleven. Nothing is assumed about \(V\)'s six
later coordinates. Its actual primitive \(AV\) is identically
zero on the first eleven, by strictness, so both grade-six reads
give
\[
 0=\int W_i\,\mathcal I P=\int P J_i,\qquad
 \mathcal I P(X)=\int_0^X P .
\]
Combining these with (1) proves
\(\int P(X)(X-\zeta)W_1(X)\,dX=0\).
Also \((C-c_{11})V\) is zero on the literal prefix and is of
grade at most six, giving \(\int P(X)(X-c_{11})W_1(X)\,dX=0\).
Subtract:
\[
              (c_{11}-\zeta)\int P(X)W_1(X)\,dX=0 .        \tag{2}
\]
The moment calculation through (2) needs only the two paid weighted
outputs and rank of the prefix, not a carrier count or virtual masses.

## 2. A slotwise representative for the grade-six weight

Let \(c_{12},c_{14},c_{15},c_{16}\) be the four **distinct actual**
late carrier clocks in the nonhalf normal form. Write their monic
hull as \(H_{\rm late}\). The late grade-six numerical mode \(u\)
is zero before row 12 and has live coordinates at all four carrier
rows: this follows from the inherited three paid pure \(\delta C^j\)
moments on \(u\) and its nonzero leading slot. Its two late clean
slots contribute nothing to the following calculation.

Choose a polynomial \(S\) of degree at most two with
\(S(c_i)=-W_1(c_i)/\delta_i\) at the **three literal carriers
12, 14, 15**. All three defects and their Vandermonde differences
are live. The full physical row
\[
          R_1(i)=b_i\bigl(W_1(c_i)+\delta_i S(c_i)\bigr)
\]
has precisely the same \(W_1\)-weighted grade-six read as the
inherited prefix output. Indeed the \(W_1\) pairing costs
\(6+4=10\), and \(\delta S(C)\) is pure of grade at most four,
so its pairing with \(E_6\) is zero. This row therefore kills
the actual \(u\), since \(u\)'s prefix is zero. At rows 13 and
17 its coefficients are zero by cleanliness and \(W_1=0\);
at rows 12, 14, 15 it is zero by construction.
Only \(R_1(16)u_{16}\) can remain, and \(u_{16}\ne0\), so
the row is **also slotwise zero at row 16**.

On every carrier the row-divided polynomial is
\(\widehat W=W_1+\epsilon Q S\), of degree at most four.
It vanishes on the four distinct late carrier clocks, whence
\(\widehat W=\gamma H_{\rm late}\).
Here \(\gamma\ne0\): otherwise the nonconstant \(Q\) divides
\(W_1=(X-1)^2(X-\theta)^2\). Its only possible irreducible
factors would be those two linear factors, but \(Q(1)\) and
\(Q(\theta)\) are nonzero. On every clean row the coefficient
remains \(b_i W_1(c_i)\).

Now \(R_1(V)=R_1(11)=\int P W_1\).
For a clean slot, \(W_1(c_{11})=0\) precisely at \(1,\theta\);
otherwise (2) gives \(c_{11}=\zeta\).
For a carrier slot, either \(H_{\rm late}(c_{11})=0\), or (2)
would give \(c_{11}=\zeta\), which is itself a root of
\(H_{\rm late}\). This gives the claimed classification.
If another endpoint chart has repeated late carrier clocks,
(1)–(2) still hold whenever their weighted-prefix premises
hold, but this interpolation is not made through a collision.
The classification using \(H_{\rm late}\) is not asserted in
such a chart.

## 3. An optional actual adjacent-edge formula

The calculation of (1) is also a row identity on the whole
literal prefix, not just its last coordinate. Let \(R_2\) be any
grade-six numerical representative of the \(W_2\) read, supported
on the first eleven; the same interpolation works for \(W_2\),
without claiming its carrier polynomial is nonzero. Then
\[
 \bigl(J_2(\theta)R_1-J_1(\theta)R_2\bigr)A_{\rm pre}
  =\frac{y^4}{60} R_1(C_{\rm pre}-\zeta I).
\]
Indeed the two sides have the same model read on \(E_5\) by (1);
prefix rank eleven makes them the same numerical row.
If row 11 is clean at \(v=\zeta\), then
\(W_2(v)=-2W_1(v)/y\), so the coefficient of the left input row
at 11 equals \(-b_{11}y^4 W_1(v)/60\). Strictness at column 10
therefore yields the actual edge
\[
          b_{11}W_1(v)A_{11,10}
              =R_1(10)(v-c_{10}).
\]
For distinct carriers and distinct active clean labels this edge
is live, whether row 10 is clean or carrier. The same calculation
retains zero clock differences or zero coefficients when applied
more broadly; no other edge is asserted live here.

## Replay

The two-weight scalar factor and cleared adjacent-edge constants
are independently checked by `python replay.py` (SymPy) and
stock Lean on four releases. The actual prefix and interpolation
proof is given above. In particular this direct law supersedes the
need for a root census to reject row-11 carriers in the distinct
ten-carrier chart.
