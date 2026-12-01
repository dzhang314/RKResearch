# Two proper pure-vertical pairs in the double-active local-D2 fold

This completes the two-pair pure-vertical subcase of the
[one-pair vertical ledger](../dirk14-eight-old-double-active-one-repeat-vertical-cap/README.md).
Keep its regular eight-old/twelve-live-late, two-active
proper-old-overlap, true \(D_0=D_1=0\), local nonzero
\(D_2\) hypotheses. Here exactly two proper **off** labels
\(u,v\) are each doubled, the origin is unique, and
\(S=N^\top D_2\) is pooled-pure with a nonzero vertical
component on **both** pairs. This latter condition in
particular holds for two independent pairs of different
\(s=S/w\) heights. Heights within a pair may even be
equal for the proof below, provided the vertical
component is live. This result is not about other
vertical-support patterns, other old banks or arbitrary
twenty-stage tableaux.

## Actual grade-eight geometry and placement

The two physical vectors \(S,XS\) span the two vertical
axes because \(u\ne v\) and both components are live.
They lie in \(W_9\), with the two actual local axes.
If \(W_9\) had a diffuse vector, its clock pad and
itself would be independent on the grouped labels by
the true \(BP_5\) moments. This would give at least
six dimensions in \(W_8\), against its bound of five.
So \(W_9\) is purely local/vertical. In particular
\(T=N^\top(XD_2),G=N^\top S,D_3,D_4\) have
zero pooled off projections. This uses \(G\in W_9\)
but **not** \(N^\top(XS)\in W_9\); the latter is
only in \(W_8\) initially.

At any normal proper off row \(s=t=0\), so the
actual overlap taps vanish and its \(P_4\) scalar
action is exact integration. Also \(\widehat A s=0\)
there. The first normal row \(x\) must have both
proper repeated labels as available earlier donors,
and a nonzero scalar tap to each. If only one
other proper donor \(z\) could actually be read,
the degree-four polynomial \(X(X-x)(X-z)^2\)
would have zero evaluated taps and nonzero oriented
integral on \([0,x]\). This proof is valid also
at negative \(x\). Thus the first normal \(x\)
follows first appearances of both \(u,v\).

Before the second normal \(y\), no **unequal-height**
repeat can have returned. Otherwise use the hull
\(C=X(X-u)(X-v)(X-x)\). The true \(P_4\) scalar
on the first normal gives \(JC(x)=0\). At both
actual copies of, say, \(u\), all available off
donor labels belong to this hull, even if some
have not yet occurred. The overlap and scalar
defect ratios per unit \(s\) agree across the
copies: at that pair each of \(T,D_3,D_4\) is
pure vertical and \(S\) is live. Consequently
their actual \(C\) equations take the form
\(JC(u)+s_i K_u(C)=0\) with the same \(K_u(C)\).
Unequal \(s_i\) force \(JC(u)=0\).
The degree-five polynomial \(JC\) would have
three distinct double zeros \(0,u,x\), since
its derivative \(C\) vanishes there as well.
That is impossible. The proof at \(v\) is the
same. An equal-height return may have happened,
but its scalar taps and both marks can then
be grouped **for these reads** without changing
values. Thus through the first two normal rows the
only nonzero off marked labels are \(u,v\), with
their first true height values \(s_u,s_v\), both
nonzero.

## The actual second-normal tests are inconsistent

At the first normal \(x\), the genuine \(\widehat A s=0\)
cancels its two nonzero marked incoming contributions,
so its actual \(g_1=\widehat A(Xs)\) is nonzero:
it equals \((u-v)s_u\) times its pooled tap at \(u\).
Thus \(N^\top(XS)\) is the diffuse fifth \(W_8\)
direction. By dimensions the true \(D_5/w\) is a
constant multiple of \(g_1\) on all normal rows.
No extra regularity or high target has been assumed.

Normalize \(x=1\) (possible since \(x\ne0\)).
Write \(P=u+v\). The actual \(JC(1)=0\) gives
\(uv=P/2-3/10\), so
\[
            C=X(X-1)(X^2-PX+P/2-3/10).
\]
Let \(d_x,d_y\) be the actual fifth scalar defects at
the first and second normals. The original exact
\(P_4\) actions give
\[
     d_x=-J(XC)(1),\qquad d_y=-J((X-y)C)(y).
\]
For each normal one has \(\widehat A s=0\);
hence \(g_1\) is a fixed nonzero scalar multiple
of its scalar tap at \(u\), or at \(v\).
Therefore the true \(D_5\) condition cross-multiplies
to \(d_y A_{x,u}=d_x A_{y,u}\), and also with \(u,v\)
swapped. This does not divide by \(d_x\), which
can vanish.

The first actual cardinal at \(u\) is
\((2v-1)/(12 C'(u))\).
The second is
\[
       \frac{J[X(X-1)(X-v)(X-y)](y)}
            {(u-y)C'(u)} .
\]
The analogous formulas at \(v\) hold even with
equal-height physical repeats, since these are
pooled scalar taps determined by \(P_3\) at the
first normal and \(P_4\) at the second.
All node denominators are live by distinctness.
Cross-multiplying the two genuine high equations
gives one polynomial read at the two distinct roots
\(u,v\) of \(Z^2-PZ+P/2-3/10\).
The exact remainder has coefficients, up to
nonzero rational factors and common
\(y^3(y-1)^3\),
\[
             -3P+2y+2,\qquad
             -30P^2+20Py+35P-10y-9 .
\]
Both must vanish. Substituting \(P=(2y+2)/3\)
in the second gives \(1\), a contradiction. No
extra \(W_{10}\) axis, pooled scalar mass, sign,
or numerical assumption was used.

Together with the
[nonzero-pooled two-independent-repeat exclusion](../dirk14-eight-old-double-active-two-repeat-late-origin-cap/README.md),
this excludes the stated two-independent-off-pair
layout in both pooled regimes. A pure-vertical
independent origin duplicate is impossible by its
zero first actual height. An inactive vertical axis
on one of two nonindependent pairs is not included.
This is a scoped closure, not a new general stage bound.

## Replay

Run python3 -B replay.py with SymPy, compare with
expected.txt, and verify SHA256SUMS.
