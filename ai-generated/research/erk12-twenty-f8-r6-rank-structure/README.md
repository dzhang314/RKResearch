# True reverse rank limits in the quartic ERK12 splice

Retain the actual forward source ranks, signed physical folds, strict
scalar taps, live distinct eight-site degree-eleven quadrature with
endpoints, and literal cubic decoder assumptions of the
[quartic-source F8/R6 obstruction](../erk12-twenty-f8-r6-quartic/README.md).
Let the actual length-four excess span now be an arbitrary
\(V\subseteq B_4=Y(Y-1)\mathbb R[Y]_{\le2}\).
Keep both the primitive-prefixed endpoint property and the true
combined length-four/clock-prefixed excess span \(B_5\).

The full rank-three \(V\), rank-two \(V\) containing
\(Y^2(Y-1)^2\), and rank-one \(V\) cannot produce ordinary
order twelve within these hypotheses. For rank one, the
inherited \(B_5\) hypothesis is itself impossible. This
does not cover a chart releasing that hypothesis, or every
other genuine rank-two \(V\). The different
[truthful interior rank-two case](../erk12-twenty-f8-r6-truthful-interior/README.md)
is treated separately.

## Common paired ratio: rank three and the contained quartic

The earlier proof on actual rooted shapes gives
\({\cal E}_{B_6}(V)=0\) and \(K_h(S_i)=\kappa G_5(x_i)\) with
\(\kappa\ne0\) on the six nonendpoint sites.
For the first reverse nonendpoint scalar clock \(l\) the
true pair involving a size-five source and its unary parent
therefore gives
\[
 u_0\int_0^1\sigma
   = Q_{\!I} I_l\sigma /G_5(1-l)\qquad(\sigma\in V).
\]
The exact live quadrature guards ensure \(u_0\ne0\) and
\(G_5(1-l)\ne0\). If some \(\sigma\) has nonzero mean,
\(Q_{\!I}\ne0\), so every zero-mean member has zero
primitive at \(l\).

If \(V=B_4\), both \((Y^2(Y-1)^2)'\) and
\((Y^3(Y-1)^2)'\) are zero-mean members.
Their primitives have only common endpoint roots,
contrary to \(l\ne0,1\).

If \(\dim V=2\) and \(S(Y)=Y^2(Y-1)^2\in V\),
this nonzero-mean polynomial forces the same ratio. The
primitive of its independent zero-mean member is
\(S(Y)(aY+b)\) by the two double endpoint roots
and the degree bound. If \(a=0\), it has no
nonendpoint root. Otherwise \(b=-al\); rescale to
\((S(Y)(Y-l))'\in V\). Subtract \(S\) to obtain
\[
 S'(Y)(Y-l)=4Y(Y-1)(Y-1/2)(Y-l)\in V .
\]
This is exactly the previously excluded pair of
actual span generators with the parameter \(l\).
That finite elimination only requires this parameter
in the genuine reverse excess and as a mesh clock.
It does not use any separately designated mixed
old row at the same clock.

## Rank one cannot supply the presumed actual \(B_5\)

Write the six true old reverse clocks as \(c=L\mathbf1\)
and \(C=\operatorname{diag}c\), and let \(K=\ker D_R\)
on their six old stage values. Truth on pure clock
powers through three implies the decoder has rank four
and there are at least four distinct old clocks.
In particular \(\dim K=2\). The true low defect vectors
\[
 d=Lc-\tfrac12 c^2,\quad
 Cd,\quad e=L(c^2)-\tfrac13 c^3,\quad f=Ld
\]
all belong to \(K\), by the actual length-two and
length-three primitive and clock words. Here powers
of \(c\) denote pointwise powers.

These defects span \(K\). Indeed \(d\ne0\) at the
first nonzero old clock \(u\), since all prior clocks
are zero. If \(d,Cd\) are independent, nothing more
is needed. Otherwise \(Cd=u d\). If also \(e,f\)
were proportional to \(d\), take the first stage
at a new nonzero \(v\ne u\), which exists by the
four distinct clocks. All its predecessors have
clocks \(0,u\), and \(d=0\) on the zero clocks.
On every predecessor at \(u\), the exact relation
\(L(c^2)=u Lc\) at that row gives
\(e=u d+u^3/6\). Proportionality of \(e\) to \(d\)
there forces their \(d=-u^2/2\) all equal to the
first one. At the new \(v\), \(d(v)=0\) and thus
\[
 (Ld)(v)=-\tfrac u2(Lc)(v)=-uv^2/4\ne0,
\]
contrary to \(f\) proportional to \(d\).
So the listed genuine low vectors span \(K\)
even in the dependent \(d,Cd\) case.

Now suppose \(V\) has rank one. Its generator
can be the monic quartic \(R(Y)=Y^4-D_R(c^4)\)
from the true pure clock word. Every actual
length-four linear combination with zero nominal
polynomial then has zero decoded polynomial:
its excess is in the line \(\langle R\rangle\)
and of degree at most three, hence is zero.
Apply this to \(C^2d,Ce,Cf\), which are exactly
such true length-four combinations. It follows
that \(CK\subseteq K\).

For any actual fourth word \(W\) with nominal
\(w\), its old vector differs from evaluating
\(p=D_RW\) at the old clocks by a member of \(K\).
Multiplying by \(C\) does not change that
invisible property. On actual pure polynomials,
\(D_R\) reduces \(Yp\) by a multiple of \(R\),
because the only term of degree four is
the pure fourth power and the lower powers
are decoded exactly. Consequently the nominal
discrepancy of the clock-prefixed word \(CW\)
belongs to \(\langle R,YR\rangle\), as does
that for \((1-C)W\). The combined actual
span has dimension at most two, contradicting
the required true \(B_5\) of dimension four.
This is an exact old-word incompatibility,
not a statement that all rank-one reverse
banks are intrinsically impossible.

The argument is symbolic over the reals with
the displayed strict chronology; it uses no
numerical ranks or new upper-bound claim.
