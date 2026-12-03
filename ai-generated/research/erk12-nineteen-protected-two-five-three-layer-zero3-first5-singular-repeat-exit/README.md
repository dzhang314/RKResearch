# Exclude the singular original repeat at \((r,s)=(3/2,2)\)

**Result.** Retain the real strict width-nineteen
ordinary rooted ERK12 protected two/five three-layer
singleton chart with nonzero marker and no shared
fixed root, original \(c_3=0\), and first actual
nonzero clean at physical5. In the
[actual clean9 repeat inlet](../erk12-nineteen-protected-two-five-three-layer-zero3-first5-clean9-repeat/README.md),
the only viable singular fifth-scalar \(W\)-coefficient
had second clean \(r=3/2\), shared raw8/clean9
clock \(s=2\), and \(w_9=1/60\).
This literal singular inlet is impossible. The nonsilent
regular-repeat charts and separate first-clean6 remain.

Use true grades equal to rooted size minus one,
and normalized \(p=1\) at the actual clean5.
The exact prior inlet fixes the original clock and
dirty layout at physical \(1,\ldots,9\):
\[
       (0,\tfrac12,0,1,1,\tfrac32,\tfrac32,2,2),
       \qquad\text{dirties }2,3,4,6,8.
\]
Use the genuine \(w=R_4\), \(w_5=1/120\);
then \(w_7/w_5=27/8\), \(w_9/w_5=2\).
All previous marks and definitions of \(g_S,g_T,g_L\)
are exactly those of the cited repeat inlet,
with \(D(X)=(-X^2+3X-3/2)/2\) here.
The solver reproduces the original previous rows;
no nominal equality is assumed between actual raw8
and actual clean9.

Let \(x=c_{10}\), \(W=w_{10}\) and \(k=A_{10,9}\).
Its distinct actual clean label gives
\(x\notin\{0,1,3/2,2\}\).
In the scalar cardinal comparison, use the pooled
tap at \(s=2\) from raw8 and clean9; the original
extra clean tap \(k\) contributes no \(d\)-mark.
Consequently the true residuals at this receiver
are \(g_S,\ g_T+k/4,\ g_L-k/4\), where the
\(1/4\) factors are exactly
\[
  D(2)H(2)=1/4,\qquad
  w_9-w_8+D(2)G(2)=1/4 .
\]
Here \(H,G\) are precisely the two earlier actual
mark-restoration polynomials. The second term
subtracts the actually paid quadratic \(G\)-read
at the raw member of the pair, not a transported
value at clean9. Thus the combination
\((g_T+g_L)/4\) is required alongside \(g_S\).
Their padded determinant in \(W\) is exactly
\[
           x^2(x-2)(x-1)^2(2x-3)(14x-27)/384 .
\]
All factors except the last are nonzero at this
actual clean10, so \(x=27/14\). At that \(x\) the
actual fifth-scalar equation is
\[
            (x-2)(120W+8x^5-32x^4+41x^3-18x^2)/48=0 .
\]
Its coefficient of \(W\) is nonzero, even though
it was zero at clean9. It fixes
\(W/w_5=282123/134456\).

Finally let \(t\ne0\) be the original first nonzero
clean clock. With \(\widehat W_X=w_X/w_5\), the actual
nonterminal clean marker gives
\[
       X D_5(tX)=\widehat W_X D_5(t)[1+\eta(X-1)],
             \qquad \eta=tQ'/Q(t).
\]
The original \(Q(t)\ne0\) follows from the no-shared-root
premise. This includes a constant \(Q\).
Eliminate the one scalar \(\eta D_5(t)\) between the
literal probes \(3/2,2,27/14\), using the nonzero
\((3/2-1)(27/8)\) coefficient. The two exact
primitive scale polynomials are
\[
 \begin{aligned}
  &6237t^5-7425t^4+3240t^3-648t^2+60t-2,\\
  &2838726t^5-3488265t^4+1574640t^3
                           -326592t^2+31320t-1070 .
 \end{aligned}
\]
Their exact gcd over the rationals is 1. This
contradicts the two genuine original marker reads.

Run `python -B replay.py` with SymPy. It is standalone
exact rational arithmetic, with the actual grade-six
row equations and determinant, not a native Lean claim
or an unrestricted stage bound.
