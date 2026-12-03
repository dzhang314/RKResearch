# Fifteen distinct physical seeds: seventh-fit rank at most four

In the original strict width-25 ordinary order-sixteen
tableau over a field with \(16!\ne0\), assume the
[full-eighth lower-middle chart](../erk16-width25-full-eighth-lower-middle-census/README.md)
\(f_8=10,\ f_7\le8\). Suppose the physical \(d\)-seed
has exactly fifteen rows at fifteen distinct clocks.
Here
\[
 y=1-c,\qquad d=2A^T(yb)-y^2b,\qquad
                       E_8^\perp=dK[Y]_{\le5}(y)
\]
in the original coordinates, with a live zero-seed
unit-clock terminal as earned in the census. Write
\(\mathcal H\) for the original compensated nonorigin
blind carrier, of dimension \(h\). Then
\[
                 f_7-\dim(F_7\cap\mathcal H)\le4 .
\]
In particular, \(f_7=8,\ h\le3\) is impossible with
these fifteen distinct physical seeds, and when
\(f_7=8,\ h=4\) one has \(\mathcal H\subseteq F_7\).
There is **no guard on the original origin's seed or
weight**. This does not rule out \(f_7=7\) or the
whole \(h=4\) alternative.

## 1. Exact signed fit at each original seventh column

Let \(D=\{i:d_i\ne0\}\); its fifteen reflected labels
are distinct. Every \(w\in F_7\) vanishes at every
live original zero-seed row: its product with that
literal coordinate axis in \(E_8\) pays original
size \(7+8+1=16\). Thus all of the three rows
\(dw,ybw,y^2bw\), with products coordinatewise, are
supported on \(D\). This is also true when the
physical origin is dead.

Each of these three rows annihilates the scalar
evaluation space of degree at most six. For \(dw\)
use the actual product in \(F_{13}\) against the
degree-one reverse seed \(d\), at size \(13+1+2=16\).
For the other two rows use the actual pure output
products, at sizes \(7+6+1+1=15\) and
\(7+6+2+1=16\). On \(D\) this annihilator has
dimension \(15-7=8\) by interpolation at the
fifteen distinct labels. Exactly eight independent
rows \(dY^j(y)\), \(0\le j\le7\), are in it: their
pairings with scalar powers through degree six
use the original \(d\)-annihilation through grade
thirteen. Hence this is the exact annihilator.

Consequently there are unique degree-at-most-seven
polynomials \(Q,P,P_2\) with
\[
                dw=dQ(y),\quad ybw=dP(y),\quad
                y^2bw=dP_2(y).
\]
The physical equality \(P_2=YP\) holds at all fifteen
seed labels. Its difference has degree at most eight,
so the equality holds polynomially and \(\deg P\le6\).
All fits are therefore original degree-seven/six
fits, rather than coalesced values on shared clocks.

If \(Q=0\), the column vanishes on the seed and on
all live \(d=0\) rows. Every pure vector vanishes at
the original origin and has zero original \(b\)-mass.
Its only remaining support is thus in the nonorigin
blind carrier (including permissible terminal
compensation). Conversely every column in
\(F_7\cap\mathcal H\) has zero seed values, so
\(Q=0\), and then \(P=0\). The common fit kernel is
exactly \(F_7\cap\mathcal H\); fitting only \(Q\)
already measures the full pair rank.

## 2. Common ratio and no fifth fit direction

For any two such pairs, \(Q_1P_2-Q_2P_1\) vanishes at
each original seed label, directly from the two
pointwise identities. It has degree at most thirteen,
strictly less than fifteen, so it is identically zero.
Reduce a nonzero pair to coprime \((U,W)\). All pairs
are uniquely of the form \((UH,WH)\) with a scalar
polynomial multiplier \(H\); if the second component
is identically zero use \((1,0)\).

Suppose the fit rank is at least five. In its multiplier
space let \(L\) be the largest degree. Then \(L\ge4\),
and setting the coefficients in degrees \(L,L-1,L-2,L-3\)
to zero leaves a nonzero multiplier of degree at most
\(L-4\). The two original degree bounds make the
corresponding nonzero *actual* pair have degrees at
most three and two, respectively.

This is excluded by the all-paid
[cubic two-stop gate](../erk16-paid-physical-weak-ingress/README.md),
Sections 3–4. For clarity, that reverse proof uses
the degree of the pair, not the grade where the fit
was first located: for \(R\) of degree at most two
the polynomials \(Y RQ\) and \(RP\) have degrees at
most six and four, respectively. The former is a
paid primitive reverse discrepancy in the actual
\(E_8^\perp\); the latter transfers one actual \(A\)
advance and then uses \(d\)-annihilation at grade
at most thirteen. Thus the exact reverse read holds
on every original zero-seed physical coordinate.
The contrast \(ybQ(y)-dP(y)\) vanishes on the seed
by the two pointwise fits. It has at least two
distinct numerical labels by the paid anchored
Cauchy moment test (zero or one label cannot
annihilate the nonzero cubic times its nodal factor).
Strictness at the physically last and latest
different contrast gives the original three and
two stopped tests. The two paid cubic primitive
polynomials have no common allowed root. This
derivation never uses a forward or origin fit port.

It follows that the fit rank is at most four. If
\(f_7=8\), its kernel has dimension at least four.
For \(h\le3\) this is impossible; for \(h=4\) it equals
\(\mathcal H\). In the latter case the blind coordinates
also have individually zero \(b\): the actual compensated
generator in \(F_7\) vanishes at the live terminal,
forcing its compensating coefficient to vanish.
No conclusion about the next advance of those axes
is drawn here.

In the original lower-middle chart with at least
eight numerical seed labels, the census gives at least
sixteen physical seed rows if there are at most
fourteen numerical labels. Thus the condition of
exactly fifteen physical seed rows already implies
the distinctness used above. The exactly-seven-label
case is separate, as are all larger physical seed
counts. This scoped contradiction does not change
an unconditional stage bound.
