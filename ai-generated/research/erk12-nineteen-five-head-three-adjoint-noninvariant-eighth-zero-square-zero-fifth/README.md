# In the exact-square chart a zero cubic fifth read fixes the affine root

**Result.** In the protected real strict width-nineteen
ordinary ERK12 noninvariant-eighth solitary full-spread
chart of the [zero-square analysis](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-zero-square-shape/README.md),
assume the exact square relation \(FR^2=QS\) and the
actual original grade-three read \(v_5=0\), where \(v=Ad\).
Then \(R\) is genuinely affine, and its root is
\[
 \xi=\frac{S(p)(p/2)+4S(p/2)p}{S(p)+4S(p/2)},\qquad
          S(X)=D(X)/(X-p),\qquad p=c_4=c_5\in Z(D).
\]
The normalizing scale of \(S\) cancels in this formula.
The real root \(\xi\) is outside every fixed ordinary
Lobatto clock and outside every actual effective head
label. All four other positive fixed interiors have
no effective head and an actual honest first failure.
This excludes the constant-\(R\) subcase here and
reduces the affine subcase to five original clock
pairs; it is not a full zero-square exclusion or a
new unrestricted stage endpoint.

Use true rooted grade equal to size minus one,
\(v=a_0u+wR(c)\), \(v^2=a_2u+wS(c)\), with the
same pure lines, scalar multipliers and explicit
model as in the [mixed-residue theorem](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-mixed-residue/README.md).
That proof and the zero-square analysis give the
actual nonzero \(S(p)\), and \(S\) is a quartic fixed
divisor normalized as stated. In the
[true repeated first-five inlet](../erk12-nineteen-aligned-five-seven-five-head-solitary-repeat/README.md),
physical 3 is at \(t=p/2\), \(v_3\ne0\), and
\(v_4=-4v_3\ne0\). The actual \((u,w)\) reads at
4,5 are independent; \(d\) vanishes there.

First \(R(p)\ne0\): otherwise \(v=a_0 u\) on
physical 4,5 with \(a_0\ne0\) by \(v_4\ne0\).
Then \(v_5=0\) forces \(u_5=0\) and \(w_5\ne0\)
by the independent two actual reads. The true square
at 5 would give \(0=w_5S(p)\), impossible.
With \(R(p)\ne0\), change only the head gauge to
\(w'=w+(a_0/R(p))u\). This gives \(v=w'R(c)\)
globally, with the same \(S\) and a possibly different
constant \(a_2'\) in \(v^2=a_2'u+w'S(c)\).
At physical5, \(w'_5=0,u_5\ne0\) by the independent
actual pair, so \(a_2'=0\). In particular the true
square may be divided by nonzero \(w'\) at the
actual nonzero \(v_3,v_4\), which gives
\[
        S(p)/R(p)=v_4=-4v_3=-4S(t)/R(t).
\]
The root \(R(t)=0\) is not an omitted case because
\(v_3=w'_3R(t)\ne0\).

Set \(a=S(t)=-2D(t)/p,\ b=S(p)=D'(p)\) in the
stated quartic normalization. The exact fixed check
below gives
\(p(b+4a)=pD'(p)-8D(p/2)\ne0\) at all five
possible \(p\); \(p\ne0\). If \(R\) were constant,
the displayed equation would give \(b+4a=0\),
contradiction. Otherwise writing \(R\) as a nonzero
multiple of \(X-\xi\) gives exactly the claimed
rational expression for \(\xi\), with a nonzero
denominator. The same fixed check proves
\(\xi(\xi-1)D(\xi)\ne0\), so the claim excludes
both endpoints as well as the five fixed interiors.
If this real \(R\)-root were an off-\(p\) effective
head, the exact square-case analysis would make it
fixed by the true marker and derivative of the
nonzero mixed residue, contrary to this check. It
also is not \(p\), by the already-earned \(R(p)\ne0\).

Finally the exact square reads give \(Q\) a nonzero
scalar multiple of \(X(X-p)R^2\) by cancellation
of the normalized quartic \(S\). At the other four
positive fixed sites \(Q\) has no zero, so none can
carry an actual effective head. A possible independent
\(d\)-class is disjoint and its constant is independently
matched; the first fixed failure is therefore a genuine
honest row, as in the zero-square proof. These actual
clocks and the profile of the repeated 4/5 pair stay
unchanged by the scalar head gauge.

[replay.py](replay.py) uses exact arithmetic at 479 and
491, each with five distinct nonzero simple roots of
\(D\) and unit leading coefficient. For all five roots
it evaluates the displayed denominator and
\(\xi(\xi-1)D(\xi)\), with respective products \(15,301\)
modulo 479 and \(117,307\) modulo 491. By monic
integrality and the full separable split, every real
fixed root reduces to a tested root and all denominators
are units. The conclusions are exact in the original
field, with no interval approximations. No native
Lean theorem or unrestricted bound is claimed.
