# Five saturated contrasts in eighth-rank-nine terminal slack: a reverse-only exit

Consider an original strictly explicit 25-stage tableau of ordinary
rooted order sixteen over a field with \(16!\ne0\), with
\(f_8=9\), zero first reflected seed, \(\dim L_6=6\), and
\(e_t\notin E_8\) at the physical last stage \(t\).
Use \(y=1-A\mathbf1\), \(d=2A^{\mathsf T}(yb)-y^2b\),
\(S=\{y_i:d_i\ne0\}\), \(m=|\operatorname{supp}d|\), and
\(h\) for the compensated nonorigin blind rank.
Assume the actual fifth fit has rank two and \(m+h=19\).
Then this chart is impossible in characteristic zero and
characteristic \(103\), for either original origin type
and either polynomial partner. Over every paid field it is
also impossible if \(|S|=7\) with nonzero partner, or if the
origin is a seed and the original seed labels are all distinct.
There is no assertion for nonsaturation or for unrestricted width.

## 1. The three reverse stops do not need a literal terminal

The [positive terminal-band ingress](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md)
gives a genuine affine base pair \(Q,P\) of degrees at most
\(4,3\), whose physical contrast \(V=ybQ(y)-dP(y)\)
has at least five distinct numerical labels.
The count \(m+h+5+1=25\) makes them exactly five physically
distinct contrasts. All stages are accounted for by the seed,
blind, contrast, and terminal sets. The original origin is
either seed or contrast.

Write \(a,b\) for the latest and penultimate physical contrast
labels, respectively. The terminal-zero reverse formula from
the positive ingress applies with \(R=1,Y,Y-a\): its two degree
caps are \(6,4\), and the signed reverse correction vanishes
at the physical terminal even though \(e_t\notin E_8\).
Both unmasked reads at \(a\) and the masked read at \(b\)
therefore yield
\[
           I_{0,a}(YQ)=I_{0,a}(Y^2Q)
                           =I_{0,b}\bigl(Y(Y-a)Q\bigr)=0.     \tag{1}
\]
Here \(b\ne a\), and all labels of true contrast are nonzero.
There is no forward read or correction in this argument.

## 2. Both original origin types in characteristic zero and 103

If the origin is a contrast, its label one is the first
true contrast. Let \(Z_4\) be the monic hull of the other
four labels, all outside \(\{0,1\}\).
The original multipliers \((1-Y)Z_4Y^j\), \(0\le j\le5\),
kill the contrast and have degrees at most ten.
Thus (1) and the six original moments of
\(Y(1-Y)QZ_4\) give precisely the
[direct \(103\) scalar exclusion](../erk16-width25-five-contrast-reverse-only-103/README.md)
or its [characteristic-zero transfer](../erk16-width25-five-contrast-reverse-only-charzero/README.md).

If the origin is a seed, purity gives \(Q(1)=0\).
All five contrast labels then avoid one, even when a
physical seed mate of the origin is present.
Use their hull \(Z_5\) and the original multipliers
\(Z_5Y^j\), \(0\le j\le5\). These give the six zero
moments of \(YQZ_5\), with the same degree-ten payment.
The
[root-one scalar exit](../erk16-width25-five-contrast-root-one-reverse-only/README.md)
uses exactly these tests and (1).
Its replacement \(Q=(1-Y)L\) is **only scalar**:
there is no change to the physical \(V\) or any assertion
that a divided fit is realized at a seed mate of the origin.

If instead all original seed labels are distinct, this
seed-origin case also has an all-paid direct veto.
Both pure fits give \(Q(1)=P(1)=0\); divide the pair by
\(Y-1\). Its polynomial contrast now has degrees at most
\(3,2\), and its only possible new support is the *unique*
seed at label one, the actual earliest origin. All five
old contrast rows stay live and of distinct labels.
The possible new support enters neither of the latest two
strict reverse reads. The terminal-zero transpose formula
depends just on the input degrees, and so pays the same
three unmasked and two masked scalar reads for the divided
pair. The cubic gate of the positive ingress rules this out.
This alternative does not assume a divided pure lift
at the origin.

## 3. Seven seed labels with nonzero partner are all-paid

Now suppose \(|S|=7,\ P\ne0\). Every signed seed pool is
zero, by the paid degree-six isolator at each of those
labels. The \(Y\)-weighted Cauchy Gram forces at least
eight nonzero numerical \(yb\)-pools. At most five can
receive an off-seed contribution, since all off-seed
nonzero \(yb\) rows are the five saturated distinct
contrasts. At a remaining nonzero pool, summing the true
pointwise seed relation \(ybQ=dP\) gives \(Q=0\); an
actual nonzero seed there then gives \(P=0\).
Since \(P\ne0,\ \deg P\le3\), there are exactly three
such labels \(J\), all its roots, and precisely eight
nonzero \(yb\)-pools. Thus every contrast label is a
nonzero pool and the additional three labels are disjoint
from the contrast labels. Label one belongs to their union
because the origin is a contrast or a seed where \(P(1)=0\).

As in the
[all-paid nonzero-partner scalar packet](../erk16-width25-seven-seeds-saturated-nonzero-partner/README.md),
the monic hull of the eight nonzero pools is \((Y-1)D(Y)\),
where \(D\) is the fixed monic degree-seven beta Jacobi
polynomial: use the paid hull moments through power six
and the nonsingular \(Y(1-Y)\)-Gram. Hence \(J\) consists
of the missing internal roots of \(D\), with label one
included if it is not a contrast. The actual \(Q\) is their
degree-three hull times an affine polynomial. This is
exactly the fixed-degree factor and the two end-label
families of the
[all-paid five-label scalar rank check](../erk16-width25-codim-two-positive-fit-rank/README.md).
The three true reads are (1), and their checked rank
excludes the nonzero affine quotient. No grade-seven
terminal axis, forward stop, or numerical ordering is used.
