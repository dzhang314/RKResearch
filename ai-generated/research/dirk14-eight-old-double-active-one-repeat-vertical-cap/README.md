# Pure-vertical S with one proper repeat cannot complete the double-active fold

Keep the physical assumptions of the
[double-active local-D2 fold](../dirk14-eight-old-two-active-copies-distinct-cap/README.md):
regular old eight-row decoder, twelve individually live
late weights, two proper active old-copy overlaps \(a,b\),
true \(D_0=D_1=0\), and \(H=D_2\) supported and nonzero
on the two actual shared rows. Take exactly one proper
off-label duplicate at \(u\), unique origin, all other
off labels distinct, and nonzero off \(S=N^\top H\)
with **pooled** \(\overline S=0\).
The two repeated heights need not be unequal.
This rejects the remaining pure-vertical branch of
the [one-proper-repeat frame](../dirk14-eight-old-two-active-copies-one-repeat-high-cap/README.md).
It does not reject a different old or adjoint layout.

Use \(W_m=(Z_m)^\perp\) from the true folded residuals.
Write \(T=N^\top(XH)\), \(G=N^\top S\), and use the
actual weighted reverse \(\widehat A\).
Physical height vectors are \(s=S/w,\ t=T/w\) in the
common scalar normalization. Denote by \(h_a,h_b\)
the corresponding nonzero local \(H/w\).
A normal row here means any proper off label different
from the repeated \(u\). On it \(s=0\).
The actual overlap taps are recovered without conjugating
any zero scalar weight:
\[
 \widehat A_{i,a}=\frac{b s_i-t_i}{(b-a)h_a},\qquad
 \widehat A_{i,b}=\frac{t_i-a s_i}{(b-a)h_b}.
\]
An absent older tap is simply zero.

## Exact level-nine rank

The predecessor's primitive contacts give \(\dim W_8\le5\).
Both local axes and vertical \(S\) lie in \(W_{10}\).
If any \(U\in W_{10}\) had a nonzero off pooled projection,
its cofactor over the nine distinct off labels would have
degree at most one (the seven \(BP_6\) moments).
It would be nonzero on at least eight of those labels.
Its three clock pads \(U, XU, X^2U\) would then be
independent after projection and give six dimensions
with the two axes and vertical \(S\), impossible.
Thus \(W_{10}\) is exactly the two axes plus vertical \(S\).
In particular on the off rows \(D_3\) is a constant
multiple of \(S\), including its literal repeated entries.

For any diffuse \(V\in W_9\), its pooled cofactor has
degree at most two and is supported on at least seven
off groups. Now \(V,XV\) and the three preceding pure
directions exhaust \(W_8\). Clock padding proves
\(W_9=\langle e_a,e_b,S,V\rangle\): any projected affine
multiple of \(V\) in \(W_9\) must have degree zero, since
its pad still lies in \(W_8\) on at least seven labels.
This is a true physical dimension statement, not an
assumption on proposed marks.

## Case 1: T is also pooled-pure

At every normal row the two overlap taps are zero.
The first proper off label must be the first copy of \(u\);
otherwise \(D_0,D_1,D_2\) would integrate degree two
on origin and self only. Let \(x\) be the first normal
row. Its exact \(P_3\) scalar actions use only distinct
off donor labels \(0,u,x\); testing their cubic hull
forces \(x=2u\). The pooled weights on these three
donors are the usual Simpson taps by the true scalar
moments, independent of signs of the physical output
weights. Any coincident overlap at \(2u\) would already
be forbidden by \(x\) normal.

If both \(u\) copies occur before the second normal row,
their \(t_i/s_i\) ratios agree because both \(S,T\)
are pooled-pure on the same pair. Their overlap tap
ratios per unit \(s\) are therefore equal.
At the two actual \(u\) rows the polynomial
\(X(X-u)(X-2u)\) has zero off taps (even if \(2u\)
has not yet happened). The true \(D_3\) ratios also
agree, so subtracting the two scalar equations
shows their heights must be identical: that primitive
at \(u\) is \(u^4/4\ne0\).
If the second copy is not yet present, only the first
height is used. The common available height \(h\ne0\)
then gives actual \(g=G/w\) on each of the first two
normal rows as \(h\) times its pooled tap to \(u\).
At the Simpson row this is nonzero, so \(G\) is diffuse.
The level-nine rank with \(V=G\) implies \(D_4/w=\gamma g\)
at all normal rows. Normalize \(u=1\); Simpson gives
\(\gamma h=1/5\).
At the second normal row \(y\), whose distinct off
donors are \(0,1,2,y\), the true \(P_3\) cardinals
determine its fourth defect and tap to \(1\).
The required residual is exactly
\[
                           \frac{y^3(y-2)^3}{20(y-1)} .
\]
This is nonzero for every separated second normal,
so the pooled-pure \(T\) chart is impossible.

## Case 2: T is genuinely diffuse

The rank statement with \(V=T\) now gives
\(\widehat A s=\beta t\) on normal rows.
Subtracting their two overlap contributions makes
their remaining repeated \(s\) tap equal to a
constant times \(t\). The true \(D_4/w\) on normal
rows is a constant times \(t\).
More generally on all off rows the scalar off action
on every \(p\in P_4\) is
\[
                     Jp(v)+s K_s(p)+t K_t(p).
\]
Both \(K_s,K_t\) are **constant** in the output clock:
this follows from the displayed linear overlap taps,
\(D_0=D_1=0\), the local support of \(D_2\),
\(D_3\) off a constant times \(S\), and \(D_4\)
off constant multiples of \(S,T\).

Let \(x,y\) be the first two normal labels in reverse
order. If by \(y\) only one \(u\) copy is available,
or both were supplied with equal \(s\), the actual
pooled tap to \(u\) on these rows is proportional
to \(t\) by the just-described marked equation.
For a row before even the first copy, the tap is zero:
if \(x\) precedes \(u\) then \(t_x\ne0\) by the
two-site scalar impossibility, so the proportionality
constant determined there is zero. Thus in all these
cases one can absorb the pooled tap to \(u\) into
the constant functional \(K_t\), leaving on these
two rows distinct off donors just \(0,x,y\).
At \(x\), \(t_x\ne0\) or the same two-site impossibility
returns. After normalizing \(x=1\), the three true
scalar tests on \(C=X(X-1), XC, X^2C\) give constants
\(1/(6t_x),1/(12t_x),1/(20t_x)\).
At \(y\), the true hull \((X-y)C\) and its \(X\)-pad
give the determinant
\[
                       \frac{y^3(y-1)^3}{120t_x},
\]
which is nonzero.

The only other possibility is that both unequal-height
copies have appeared by the second normal. The old off
donors of each of the two copies at \(u\), and of the
first normal at \(x\), are among \(0,u,x\). This is
true whichever of the three occurred first.
Test \(C=X(X-u)(X-x)\) and \(XC\) at all these rows.
The two unequal repeated \(s_i\) give an affine relation
\(t_i=\lambda s_i+\mu\) for those two values and force
\[
               (K_t(C),K_t(XC))
                    =-(JC(u),J(XC)(u))/\mu .
\]
Here \(\mu\ne0\): if zero, the two equations would
force both primitives at \(u\) to vanish, contradicting
the signed definite test \(X(X-u)(X-x)^2\).
At the first normal \(x\), \(t_x\ne0\) by the analogous
test \(X(X-x)(X-u)^2\) and \(s_x=0\).
Thus the same constant pair must be proportional to the
two primitives at \(x\). After normalizing \(u=1\),
their determinant for the normalized second label \(y\) is
\(-y^3(y-1)^3/120\), again nonzero.
No signs of stage masses, no order of the overlap rows,
and no nonzero pooled scalar mass at the pair were assumed.

If the only repeated off label is at origin, a pure
vertical nonzero off \(S\) is impossible immediately:
its first true height is zero, as is the whole pooled
height, so its second height is zero too.

## Separate two-proper-repeat diagnostic

For two independent proper pairs at different labels
\(u,v\) and pooled-pure \(S\), the true \(S,XS\) span the
two physical vertical axes. Both are in \(W_9\); any
diffuse \(W_9\) vector plus its clock pad, these axes
and the two local axes would exceed \(W_8\)'s dimension.
Thus all of \(W_9\) is pooled-pure; **no claim that
\(XS\in W_{10}\) follows**. In particular \(\widehat A s\)
is zero and true \(P_4\) scalar actions and zero
overlap taps hold at normal rows.

At the first normal row both earlier labels \(u,v\)
must be available, or the signed degree-four endpoint
square with one other site excludes integration.
Neither pair can yet have supplied its second copy:
at such a pair, testing \(X(X-u)(X-v)^2\) at its
two chronological copies would force their heights
equal, since the off ratios for \(T,D_3,D_4\) are
pooled-pure separately at each group and its primitive
is nonzero. The same reasoning holds with \(u,v\)
interchanged. Therefore the first normal sees one
copy each, with both scalar taps nonzero (a zero tap
would again omit one necessary donor). Its true
\(\widehat A s=0\) cancels their two nonzero marked
contributions, so its true \(\widehat A(Xs)\) is
nonzero because \(u\ne v\).
Thus a surviving two-pair case *requires* \(N^\top(XS)\)
diffuse at grade eight and \(XS\notin W_{10}\).
If \(W_{10}\) already has both physical vertical axes,
this is impossible. This is a conditional two-pair
pruning, not an all-placement two-pair exclusion.

## Replay

Run python3 -B replay.py with SymPy, compare with
expected.txt, and verify SHA256SUMS.
