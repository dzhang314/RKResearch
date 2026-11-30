# Completing the three-zero sharp-backward ERK12 chart with one active raw clock

**Result.** No strict real width-eighteen ordinary order-twelve
ERK tableau with exactly three physical zero output weights
has \(f_6=7\). Here the genuinely new part is \(f_5=5\) and
a nonzero raw read of the true quadratic backward row \(h\).
The [quintic rank-six theorem](../erk12-eighteen-six-pure-fixed-lobatto/README.md)
excludes \(f_5=6\), and the [silent-raw theorem](../erk12-eighteen-three-zero-h-silent-complete/README.md)
excludes \(f_5=5,h_G=0\). This does not exclude \(f_6=6\)
at three zeros or any unrestricted width.

Use grade equal to rooted size minus one, the same exact
sharp backward spaces as in the silent-raw theorem, and set
\(B=\operatorname{diag}(b),\ G=\ker B,\ G^\circ=G\cap\{x_1=0\}\),
\(H_j=F_j\cap G\), \(k=\dim H_5\). In particular
\(E_6=P_6(c)\oplus F_6,\ \dim E_6=14\), and
\[
 bA=bY,\quad Y=I-C,\quad c_{18}=1,\quad
 h=2bYA-bY^2,\qquad W=\operatorname{Ann}(E_6)=L_5=hP_3(c).
\]
By the [lagged backward exit](../erk12-eighteen-invariant-backward-lagged-exit/README.md),
\(W\) is not \(C\)-invariant and has no nonzero
clock-localized row. It has at least five distinct
active numerical labels \(N\); the count includes
any raw \(h\)-reads. Physical 17 and 18 are living by
\(bA=bY,\ (bA)_{17}\ne0\) and the width floor.
All raw coordinates, including those seen by \(h\),
remain in the original tableau.

## 1. Exactly one raw clock is read, and the head coefficients are genuine

Since \(BF_5\subset W\) vanishes on all ghosts, the
coefficient polynomials of its rows vanish at every
distinct active raw \(h\)-clock. If there are \(\ell\)
such clocks, \(\dim BF_5=5-k\le4-\ell\) when
\(\ell\le4\), and the room is zero if \(\ell\ge5\).
Here \(\ell\le3\) anyway. Since \(\ell\ge1\),
\(k\ge2\). If \(k=3\), then all three ghosts are
internal literal axes in \(F_5\), contradicting
an active raw read. Thus \(k=2,\ell=1\); write
\(\rho\) for the single raw clock read by \(h\).
In the zero-weight-origin case \(H_5\) is the
entire two-internal-axis plane, so only physical
origin may be an active ghost and \(\rho=0\).
In the all-internal case the restriction of
\(hP_3\) to the ghosts has rank one. In either
case \(K:=H_5=H_6\) is exactly the raw space
with zero physical-origin and \(h\)-reads.
Indeed \(E_6\cap G^\circ\) is genuinely pure
by the origin anchor and the grade-six ordinary
moment Gram. This \(K\) is \(C\)-invariant
because the only nonzero raw \(h\) reads are
at \(\rho\). It contains each internal ghost
axis on which \(h\) is zero, but need not
contain the other individual axes.

On living rows use \(w=h/b\) and \(u=w(c-\rho)\).
The rank-three \(BF_5\) is exactly the polynomial
space \(h(C-\rho)P_2\), since it is the full
three-dimensional ghost-zero part of \(W\).
Choose a genuine lift of \(u\) in \(F_5\).
The actual \(Cu\) differs from some true \(F_5\)
lift of its living reads by a raw-supported pure
in \(F_6\), hence by \(K=H_6\). Thus \(Cu\in F_5\).
The same argument then gives \(C^2u\in F_5\),
and \(C^3u\in F_6\) is its true next mark.
This proves (not just on living rows) the required rooms
\[
 F_5=K+uP_2(c),\quad U=K+uP_3(c),\quad
 F_6=U+\mathbb R\eta .
\]
Indeed the actual \(N-1\ge4\) regular \(u\)-labels
are distinct living labels (all active \(h\)-labels
except \(\rho\)). Thus \(\dim U=6\).
No independent clearing of all individual raw
coordinates is assumed.

Let \(d=Ac-c^2/2\) be the true quadratic pure.
Its first three clock marks belong to \(F_5\).
Successively comparing the corresponding polynomials
on the at least five \(h\)-labels shows that \(Bd\)
would have constant coefficient in \(hP_3\) if nonzero:
each comparison has degree at most four, so three
successive shifts force initial degree at most zero.
But the coefficient is divisible by \(X-\rho\).
Thus \(Bd=0\). Moreover \(h\odot d\) annihilates
\(E_6\) by the genuine grade \(2+2+6\) pairing.
As \(d\) is zero on living rows there are at least
four regular \(h\)-labels at which its polynomial in
\(hP_3\) vanishes. Hence \(h\odot d=0\).
Physical 2 is an \(h\)-silent internal ghost:
\(d_2=-c_2^2/2\ne0\), as a zero \(c_2\)
would duplicate literal origin.

## 2. Low total backward label count

Suppose \(N\le10\). The true first \(hC^j\)
moments through nine give zero pools at each
numerical clock, including the raw clock.
Each regular label thus needs at least two
living \(h\)-active coordinates. If the physical
origin is living, it is not an active regular
read since \(u_1=0\); the terminal is silent,
so there are at most thirteen regular head
slots. This gives \(N-1\le6\), so \(N\le7\).
If the physical origin is a ghost, there are
at most fourteen regular living head slots,
so \(N-1\le7\); in that case the \(h_i u_i\)
pool at \(\rho=0\) is identically zero
because the origin and all living zero-clock
peers have \(u=0\). Consequently in either
placement the nonzero \(h_i u_i\)-pools are
supported on at most seven labels.
The true \(hP_3\) tests on \(uP_3\)
give their first seven moments, hence all
these pools are zero.

Every localized \(h\) row thus annihilates
the actual rank-thirteen base \(P_6(c)\oplus U\).
Their independent span has rank \(N\le5\),
and \(N=5\) since \(W\) is noninvariant.
The \(h u\) zero pool at \(\rho\) also makes
the raw part of \(u\) lie in \(K\): all
living \(u\) at \(\rho\) are zero and
all other raw \(h\) reads are zero.
Thus gauge \(u\) to zero at **all** raw
coordinates by this actual \(K\) vector.
The four effective living \(u\)-labels
then make \(U=K+uP_3\) invariant.
This violates the
[forward invariant intermediate lemma](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
at \(f_6-f_5=2\). Thus \(N\ge11\)
and at least ten regular \(u\)-labels occur.

## 3. The late pure direction, including the raw repeated pair

If an internal \(h\)-silent ghost occurs at position
at least 13, choose the latest such \(g\).
It is in \(K\subset F_5\). If its true
\(Ae_g\in F_6\) belongs to \(U\), the degree-three
living coefficient vanishes: strictness provides
at least five preceding regular nonzero \(u\)-labels.
The remaining raw part of \(Ae_g\) is in \(K\).
There is at most one raw later, and if it exists
it is \(h\)-active (physical 2 is another silent
ghost). A \(K\) vector supported only at that
single raw slot is zero. Thus \(Ae_g=0\) and
\(b_g=0\) would give actual deletion, impossible.
So we can take \(\eta=Ae_g\), supported strictly
after \(g\).

Otherwise the actual exterior five rows 13–17
have no \(h\)-silent raw. At an \(h\)-silent living
nonendpoint the literal \(E_6\) axis yields two
nonzero paid \(bA^4,bA^5\), impossible. At any
repeated active clock other than one, use the
true \(E_6\) column \(e_i/h_i-e_j/h_j\).
If \(b_i/h_i\ne b_j/h_j\), it again gives the
two forbidden nonzero reads. If the five
exteriors are all active and distinct, the
[unnormalized five-site Newton tail](../erk12-eighteen-paid-h-tail/README.md)
rejects them, also when one or both raw
\(h\)-active actors occur there.

The remaining possibilities give a true localized
pure, as follows. For an \(h\)-silent living
row at clock one, balance its literal axis
by the terminal \(b\)-read. For an active
same-clock pair involving a living row,
the \(h\)-balanced difference is \(b\)-balanced
at nonendpoint (as unequal ratios have been
rejected), or can be balanced at the literal
terminal when the clock is one. These are
genuine grade-six pures by the usual
moment and origin separation. They have
a nonzero living component supported
at only one numerical clock, so cannot
belong to \(U\) at the at least ten regular
\(u\)-labels. Take this late vector as \(\eta\).

The only case not yet handled has two raw
\(h\)-active peers \(g_1<g_2\) among physical
13–17, at their shared clock \(\rho\).
They are the only raw besides silent stage 2.
Their pure contrast
\(s=e_{g_1}/h_{g_1}-e_{g_2}/h_{g_2}\) belongs
to actual \(K\). If \(As\notin U\), take it as
the extra pure, supported after \(g_1\).
Otherwise again strictness and the earlier
regular labels force its whole living
degree-three component zero. Its \(K\)
component can only be at \(g_2\), hence
is also zero. Thus \(As=0\).

In that last case apply the
[verified strict paid-word quotient](../erk12-eighteen-paid-h-tail/README.md#3-what-exactly-passes-to-a-late-same-clock-quotient)
by \(s\). This groups the two raw coordinates
by their pooled \(h\)-read at physical \(g_2\)
and forgets physical \(g_1\). It preserves the
exact adjoint and paid word/commutator tests,
not arbitrary rooted products in the quotient.
Its physical six-row suffix begins at **old 12**.
The retained raw exterior is still \(h\)-active
with \(b=0\), even if the original \(h\)-sum of
the pair was zero. There is no pair of raw
coordinates remaining in that suffix. The same
late case split is now exhaustive: an \(h\)-silent
nonendpoint or an unequal-ratio nonendpoint
repeat contradicts the paid penultimate test;
an all-active distinct tail contradicts the
unnormalized Newton theorem; every other
case yields a pure single-clock contrast
with a nonzero living read. Lift it from the
quotient to the old physical suffix, preserving
true \(E_6\), \(b\)-balance, and the single-clock
support, as in the paid-tail packet. It is
therefore a true extra \(\eta\) of the original
space supported at old physical positions at
least 12. No raw row was dropped in the
later forward computations.

## 4. The measured prefix and zero denominator audit

The actual \(e_{18}\in E_6\) has scalar
model \(\beta XD\), \(\beta=42b_{18}\ne0\),
where \(D\) is the usual fixed Lobatto
factor. Therefore in the full actual
space
\[
 XD(c)=T+g_0+uQ(c),\qquad
 T=(e_{18}+\alpha\eta)/\beta,\quad
 g_0\in K,\quad \deg Q\le3 .
\]
If \(Q=0\) for single-clock \(\eta\), the
living clocks belong to \(0,Z(D),1\)
and at most that one extra clock, contrary
to at least ten regular labels. If
\(\eta=As\), both raw \(g_1,g_2\) were
late, so at most three living nonterminal
slots follow \(g_1\). The earlier living
clocks are in \(0,Z(D)\), giving at most
nine regular labels. If \(\eta=Ae_g\),
the earlier living clocks through \(g\)
again lie in those six roots; after
\(g\) there are at most four living
nonterminal slots. There is an extra
loss if the sole \(h\)-active raw is
later than \(g\). If that sole active
raw is earlier, its nonzero \(h\)-read
on the genuine relation gives
\(XD(\rho)=0\), since \(T=0\) there
and \(g_0\in K\) has zero read at
the sole active raw. Thus one of the
six fixed roots is the excluded regular
label \(\rho\). There is only one
\(h\)-active raw in this \(\eta=Ae_g\)
case (physical 2 and \(g\) are silent);
for a zero-weight origin its clock is
already zero, giving the same loss.
In every case at most nine regular
labels remain. Thus \(Q\ne0\).

For \(\eta\) supported from old physical 13,
use the original prefix through physical
12. In the origin-ghost case it contains
at least nine living rows beside origin.
At clock zero any extra living row
would have \(u=0\) (because \(\rho=0\))
and match the actual origin on the
whole \(E_6\), which would put a
localized row in \(W\). At each other
clock, every measured living row gives
an effective local \(1,u\) condition:
dependence among these features would
give another localized row in \(W\)
because \(\eta\) is zero there.
For all-internal raw and at least one
late ghost, the prefix has at least ten
living rows including origin, again
giving at least nine effective nonorigin
reveals (at zero any extra living row
has a distinct \(u\) from the anchored
origin). For the \(\eta\) from the raw
pair quotient, instead use the old
prefix through 11. Only raw 2 is there,
so at least the same nine effective
nonorigin reveals are present.

Finally consider the all-internal
case with **all three actual ghosts**
in the selected prefix through 12.
There are nine living rows including
origin. In addition to their eight
nonorigin reveals, the raw quotient
by \(K\) contributes one effective
condition at \(\rho\): its read on
the two formal scalars \((f,u v)\)
is \(h_G1\cdot f(\rho)+(h_G u)v(\rho)\).
If this condition were zero or
dependent on the existing living
detectors there, subtract the
corresponding linear combination of
living row reads from the actual
nonzero raw row \(h_G\).
The resulting nonzero localized
row kills \(1,u,K\), and also
\(\eta\) on the prefix. It would
therefore kill all \(E_6\),
contradicting the nonlocal \(W\).
If \(\rho=0\), include the actual
literal origin's constant read in
this same dependency test; thus the
raw condition is still independent
after anchoring. This establishes
the ninth effective reveal, without
assuming both active raw peers can
individually be cleared.

We now have at least nine effective
reveals strictly before the true extra
\(\eta\) and marker \(T\). Apply the
[actual local-core delayed comparison](../erk12-eighteen-three-zero-h-silent-complete/README.md#4-delayed-fixed-comparison-retaining-arbitrary-local-core-masks)
with \(r=3\) and the invariant \(K\)
at the exact grades. It retains all
physical raw predecessors, including
a repeated pair, and treats a solitary
degenerate common peer with nine
prefix reads. Its contradiction closes
the last \(f_6=7\) branch at exactly
three zeros.

ThreeGhostActiveBudget.lean checks
the protected placement and numerical
budgets. No ordinary rooted-order
claim is made for the linear quotient.
