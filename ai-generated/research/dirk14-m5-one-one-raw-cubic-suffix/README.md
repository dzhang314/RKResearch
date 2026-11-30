# Original M5 invisible one-one suffix: an exact unprojected reflected primitive and two live taps

**Exact scope.** Continue the real width-19 ordinary order-14
\(M_5\) invisible disjoint one-one cell with its
[literal suffix](../dirk14-m5-one-one-invisible-literal-suffix/README.md).
The following identities hold on the **original physical
19 rows**, with the true \(A\) and actual ordinary weights.
We do not substitute an order-13 deflation or assert an
order property for changed ordinary weights.
The result is a necessary raw signed normalization, not
a contradiction of the original tableau.

## 1. Full original \(D_4\), not just its projected image

Use reversed physical order \(Y=\operatorname{diag}(1-c)\),
\(N\) the actual reversed transpose, and \(v\) the original
ordinary column. Let \(j=18\) in forward indexing be the later
duplicate and \(i<17\) its earlier copy. Write
\[
 u=1-c_{18},\quad a=1-c_{17},\quad b=1-c_{16},\qquad
       d=N(vY^2)-vY^3/3,\quad D_4=N(vY^3)-vY^4/4 .
\]
Then \(a,b\) are distinct proper fixed Lobatto roots,
\(u\ne0,a\), and \(d\) is the nonzero pair-difference row.
The raw first nonzero weighted clock is \(u\), with
\(d_j=v_j u^3/6\) and \(N_{jj}=u/2\).
Use the true causal class maps \(\pi,E\) from the suffix,
so \(\beta=\pi v\), \(N'=\pi N E\) and
\(\widehat v=E\beta=v-\gamma d\), where
\(\gamma=v_j/d_j=6/u^3\).
The discarded part of every literal scalar input is
\((I-E\pi)(v p)=\gamma p(u)d\).

At this \(M_5\) rank, \(M_3=U_r=\mathbb R d\) and
\(\pi M_4=\mathbb R H_r\) with \(H_r=\pi Nd\ne0\):
its actual nonzero coefficient at the stage-17 class
is the forced last tap. Thus every projected scalar
input of degree at most three has error in
\(\mathbb R H_r\). Use
\[
                    p_a=y(y-a)(y-a/2),\qquad
                      Jp_a=y^2(y-a)^2/4 .
\]
Both the input \(\beta p_a\) through its actual first
proper retained row at \(a\) and the scalar primitive
at \(a\) are zero. There \(H_r\ne0\), so its single
error coefficient vanishes identically:
\(N'(\beta p_a)=\beta Jp_a\).

We can now lift this particular equality to the **raw
original** \(N\). The vector
\(N(\widehat v p_a)-\widehat v Jp_a\) lies in \(\ker\pi
=\mathbb R d\). Its value at raw \(j\) is zero: the true
earlier raw prefix consists only of the terminal with
\(y=0\), and \(\widehat v_j=0,\ p_a(0)=0\).
Since \(d_j\ne0\) this vector actually vanishes.
Thus the literal unreduced tableau satisfies
\[
                           N(\widehat v p_a)=\widehat v Jp_a
\]
on all 19 rows. In particular the original scalar fourth
adjoint is exactly
\[
         D_4-\frac{3u}{2}d
           =\lambda\left(Nd-\frac u2 d\right),\qquad
              \lambda=\gamma p_a(u)
                      =\frac{6(u-a)(u-a/2)}{u^2}.
\]
Indeed \(N(vp_a)-vJp_a=D_4-(3a/2)d\) by the two exact
lower scalar reads. Expanding the raw equality shows
\(D_4=\lambda Nd+\nu d\), and the original value at
stage \(j\), \((D_4)_j=v_j u^4/4=3u d_j/2\), gives
\(\nu=3u/2-u\lambda/2\). Both sides of the displayed
difference vanish at raw \(j\). This formula uses no
division by \(u-a/2\): the reflected half-clock resonance
would simply make \(D_4\) a genuine local multiple of \(d\).

## 2. The second suffix direction is genuinely live

In forward class coordinates write
\(\xi=(A_{18,*}-A_{i,*})E_{\rm cl}\), where \(E_{\rm cl}\)
duplicates each class value back to its physical rows.
Under reflection \(\pi Nd=d_j\xi^\top\);
in particular the exact \(M_4\) head can be represented
in raw coordinates by
\(Nd-(u/2)d=d_j E\xi^\top\), since its raw \(j\) value
is zero. This bases the two original \(M_4\) directions
on the correct physical insertion and pair difference.

The first two proper clean coordinates \(a,b\) are
consecutive in retained reverse order, after the terminal,
and no ordinary proper row precedes \(a\).
The exact \(p_a\) read at \(b\) uses only its own weighted
input (the earlier \(0,a\) inputs vanish). Since
\(b\ne a/2\) by the fixed no-half-knot test, its actual
retained diagonal is \(b(b-a)/[4(b-a/2)]\).
Now use \(p=y(y-a)\). Its projected error is exactly
\[
 N'(\beta p)-\beta Jp=-v_j u(u-a)\xi^\top:
\]
the true unprojected scalar error is \(d\), which dies
in the quotient, and the sole insertion correction is
\(-\gamma p(u)\pi Nd\).
Compare the actual rows at \(a\) and \(b\) with the known
diagonal at \(b\). This gives the literal class coefficients
\[
 \xi_a=\frac{\beta_a a^3}{6v_j u(a-u)},\qquad
 \xi_b=\frac{\beta_b b^3(2a-b)}
                     {6v_j u(a-u)(2b-a)} .
\]
All guards are nonzero: \(u,a,a-u,v_j\) are genuine,
\(\beta_a,\beta_b>0\) are fixed positive class masses, and
neither \(2a-b\) nor \(2b-a\) vanishes on distinct proper
fixed knots. Consequently the actual affine multiplier
in \(\pi M_4=W\mathbb R B\) is nonzero at both of these
literal proper clean clocks.

For a direct physical reading, if the earlier copy is
strictly before stage 16, then stage 16 is a singleton
and this is a second true nonzero tap \(A_{18,16}=\xi_b\).
If the earlier copy is at stage 16 itself, then \(b=u\);
the formula refers to
\(A_{18,16}+A_{18,18}-A_{16,16}\ne0\), not to a raw
tap assumed independently nonzero. The stage-17 tap
is always the raw \(A_{18,17}=\xi_a\).
This distinction allows an actual earlier ordinary weight
to vanish even if its class has positive pooled mass.

## Verification

    python3 -B verify_inputs.py
    python3 -B replay.py
    lean -j1 RawCubicSuffix.lean
    sha256sum -c SHA256SUMS

The new scalar identities are cleared in the stock module.
The exact fixed-root guard and rational tap replay are
rerun separately. The raw stage chronology and cut
budgets are mathematical.
