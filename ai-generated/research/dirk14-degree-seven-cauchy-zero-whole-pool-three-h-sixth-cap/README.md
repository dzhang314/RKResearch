# No sixth physical row after an original three-live-H five-row head

The [exact three-height five-row instance](../dirk14-degree-seven-cauchy-zero-whole-pool-three-h-five/README.md)
is a positive partial construction. This is a **separate**
obstruction to a sixth under its literal three-height
topology. The proof does not use the earlier one-H
sixth-row calculation, numerical donor signs, or any
assumption about the self tap of the first pure row.

In the degree-seven \(12+8\) fold, keep eight distinct
new numerical labels and individually live new weights:
a sole off origin, three distinct proper shared labels,
and four off proper labels. Assume true \(D_0=D_1=0\),
and true \(H=D_2\) individually nonzero at all three
shared proper labels. Equivalently for an extension of
the cited already-built head, the initial origin and
three marked shares pay \(D_0,D_1=0\) and all three H
values are nonzero. No sign conditions on the actual
shared whole scalar masses are used here.

## Actual vanishing at each proper off receiver

The \(BP_6\) tests first put \(D_0,D_1\) on the three
shared axes, so in applying to the actual built head
their zero values on those three rows force global
vanishing. Similarly \(BP_5\) puts \(H\) on those
same three axes. Since all new weights are live,
the true first reverse row is origin with zero self.
Its coordinate mask is invariant under the actual
lower \(M\) and the diagonal clock.

On this mask the original \(BP_3\) separates the
four proper off coordinates. Thus \(W_9\) vectors
with zero origin coordinate have zero at every
proper off row. In particular the actual \(D_3,D_4\)
vanish there, as do \(MH\in W_{10}\) and
\(M(XH)\in W_9\). The latter uses the true clock pad
\(XH\in W_{10}\) and the genuine unary shift.
All mentioned vectors vanish at origin by its
literal row. The genuine normalized reverse row
at any proper off receiver is therefore scalar
through degree four and its two marked inputs
\(h=H/w\) and \(Xh\) both give zero.

Before the first proper off row all three shared
rows must occur. Otherwise its two actual marked
equations at at most two earlier live H donors
would kill all those taps. Origin and self alone
cannot integrate \(P_2\) at a nonzero output clock.
Thus, with nonzero \(x\) the clock of the first
proper off, the first five rows are the actual
\(0,r,s,t,x\), and a sixth must be another separated
proper off clock \(y\).

## Two column primitives cannot both be proportional

Normalize clocks and row entries by \(x\), and write
\(Y=y/x\). The literal three shared tap vectors at
the first and second pure rows must be proportional:
their common two marked equations are orthogonality
to \(h|_{\{r,s,t\}}\) and \(Xh|_{\{r,s,t\}}\), independent
since all three heights are nonzero and their clock
labels distinct. The first pure row's shared tap
vector is nonzero; otherwise its actual scalar \(P_2\)
would fail on origin and self only.

Now use the two actual scalar input polynomials
\[
           P(T)=T(T-1)(T-Y),\qquad T P(T).
\]
They vanish at every nonshared donor of either
row, including the respective new self taps.
Thus the proportional tap vectors require the
two pairs of primitives at output \(1\) and
output \(Y\) to be proportional:
\[
 \det\begin{pmatrix}
   \int_0^1 P & \int_0^Y P\\
   \int_0^1 TP & \int_0^Y TP
 \end{pmatrix}=0 .
\]
This is an undivided necessary condition from
the actual \(P_3,P_4\) scalar inputs. Direct
integration gives the determinant
\(-Y^3(Y-1)^3/120\), nonzero at a separated
proper sixth. No division by one of its entries,
by a proposed self, or by any late marked height
is needed. Consequently no sixth physical row
with the earned grades can be attached in
this three-live-H chart; the positive five-row
instance stands independently.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
