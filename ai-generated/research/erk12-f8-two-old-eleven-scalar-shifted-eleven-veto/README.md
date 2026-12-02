# Actual sixth-word cap at the fixed shifted 20-stage order-eleven fibre

Keep the exact
[shifted rank-two real order-eleven tableau](../erk12-f8-two-old-eleven-scalar-shifted-eleven)
through its first six distinct scalar labels, with its
actual old signed rows, two literal endpoint folds,
and eleven distinct live scalar clocks.
Keep the paid actual third, fourth and fifth
cofactor profiles. Let the other three nonendpoint
labels occur in any strict chronological order
and allow any later taps consistent with those paid
profiles. Use a genuine dense-five forward source
space \(H\subset KP_3\) of dimension three, where
\(K(X)=X(X-1)\), with the two literal forward contacts.
No such extension is order twelve at this fixed geometry.
The positive ordinary order-eleven tableau remains valid.
No assertion is made for a moved scalar root or changed
early physical profile.

## Three true sixth primitive inputs

The exact positive construction already ensures
all actual fifth word errors are in \(RP_3\),
\(R_i=1/g_i\). At this fibre their true span is all
four-dimensional \(RP_3\). Specifically the literal
words
~~~text
LLLLL, LLLYL, LLYLL, LLYYL
~~~
have a nonzero actual minor of their four first
cofactor-weighted values after subtracting the true
nominal fifth monomials. The same cofactor polynomial
determines each profile at every other label.
In particular there is an actual fifth-word error
combination \(\Psi\) with profile \(R(Y-1)\).
Remove its actual \(a,p\) old differences with \(d,Yd\),
where \(d=LY-Y^2/2\). Its true \(p\) average is zero,
so these corrections make it vanish on the original
four old \(0,a,p_1,p_2\) columns without changing its
scalar profiles. The checker constructs this actual
input independently from those four literal words;
it is not a virtual fifth evaluation.

Let \(H_{\rm rev}\) be the actual normalized single
cubic mode in the real reverse rows. Its actual old
values are \(0,0,1,1\) on \(0,a,p_1,p_2\), after
removing the true \(d,Yd\) aliases. The
checker decodes this from the real primitive \(Ld\).
Three genuine fifth-degree original inputs are
\[
               Y^5,\qquad Y(Y-1)H_{\rm rev},\qquad \Psi .
\]
Their sixth primitive errors are, respectively,
\(L(Y^5)-Y^6/6,\ L[Y(Y-1)H_{\rm rev}],\ L\Psi\)
on the scalar rows. The latter two have zero
nominal contribution and the corresponding inputs
vanish on the four old columns.
They are combinations of actual word inputs, with
any lower-degree residuals already paid.

A true order-twelve method must pair each of
these errors to zero with every actual size-six
forward source in \(H\).
They occur at total grade \(6+5+1=12\).
The original one-large-child source expansion
cancels all shorter parent terms against the
already paid actual fifth and lower profiles.
This follows from the literal endpoint identities,
the degree-eleven quadrature, and the same
barycentric degree bound as in the positive
proof. No independent nominal order-twelve
source is added in this implication.

## Contact-free fixed-fibre exclusion

Let \(J,L\) be the actual final two scalar labels.
For \(h\in H\) with \(h(x_J)=h(x_L)=0\), those two receiving
rows make no contribution to any of the three original
weighted sixth-error pairings, whatever their free taps.
Every earlier row is fixed in the stated chart:
the first six are prescribed, and the seventh has
exactly five earlier unshared donors \(s,u,t,r,v\).
Their true five-feature pivot is live in the positive
proof, so its actual fourth/fifth targets uniquely
determine its five taps. Its four older true moment
coefficients are then solved on the live original
\(1,Y,Y^2,d\) frame. Thus the projected three pairings
are independent of any later free taps or which of
\(J,L\) is last.

The intersection of the true three-dimensional \(H\)
with the two-dimensional space
\[
                   K(X-x_J)(X-x_L)P_1
\]
contains a nonzero polynomial. All three original
sixth-error functionals would have to vanish on that
same nonzero polynomial. However the checker evaluates
these three actual functionals on the two displayed
polynomial generators independently from the original
reverse rows. For each of the three pairs of final
labels, an actual two-by-two minor is separated from
zero. Thus their simultaneous kernel is zero, a
contradiction. This covers both orders for each pair,
hence all six chronological tails, without imposing
a canonical forward contact parameter.
The assumed fifth profiles themselves are necessary
in the standard guarded canonical \(F_8\) family by
its actual cumulative prime-size-six/seven span \(KP_4\);
for other heads they are retained hypotheses here.

## Replay

Python 3 and python-flint. Set RK_SHIFTED_ELEVEN and,
when required, RK_SHIFTED_FIFTH to the pinned siblings.

~~~sh
set -o pipefail
python3 -B high.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
