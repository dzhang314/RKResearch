# A necessary early release of the 17-stage ERK11 host, and a real fifth-Beta inlet

Keep the first fourteen physical rows of the
[exact real seventeen-stage order-eleven seed](../erk11-seventeen-double-real).
**No real nineteen-stage tableau retaining those fourteen rows can have
order twelve**, regardless of the other five rows and all output weights.
The same obstruction applies to keeping the first fifteen, sixteen or
seventeen rows. It is a true prefix-ancestry obstruction, not a claim
about the optimal seventeen-stage method or arbitrary width nineteen.

Keeping just the first thirteen rows does admit a genuine different
fourteenth row. The explicit release below gives a strict real 14-row
bank whose actual output is exact for the **fifth Beta functional on all
85 trees through size seven**. This is the necessary highest unary
payment for an eventual width-19 order-twelve method with this inlet.
It does not yet settle the remaining five rows or improve a stage bound.

## 1. Why nominal aliases constrain an arbitrary strict extension

Write \(F_t\) for the normalized rooted stage vector:
\(F_\bullet=\mathbf1\) and
\(F_{[t_1,\ldots,t_m]}=\prod_i |t_i| A F_{t_i}\) entrywise.
Its nominal profile is \(X^{|t|-1}\). Put
\[
 \ell_j(f)=\frac{1}{j!}\int_0^1(1-X)^j f(X)\,dX .
\]
If a full strict tableau has order \(p\), then \(b^\top A^jF_t
=\ell_j(X^{|t|-1})\) for \(|t|\le p-j\), by j actual unary extensions.
For a fixed prefix of n rows extended by j rows, \(b^\top A^j\)
has no component after n, regardless of the taps or weights.
Thus \(\ell_j\) on the nominal polynomials of trees through \(p-j\)
has to be an actual linear combination of the prefix's stage
coordinates on exactly those trees. No dense decoder or suffix
structure is needed for this necessary condition.

Here \(p=12,\ j=19-n\). In the original seed the actual \(\theta\)
in width fourteen kills every rooted profile through seven and has
last entry one. Its next two actual null rows \(\Delta_x,\Delta_y\)
in widths fifteen and sixteen do likewise through eight and nine,
respectively. These are precisely the true identities of sections
2 and 3 of the seed, not just its scalar Vandermonde identities.
In each prefix one may omit the last coordinate in its rooted
readout space in these grades. For prefix seventeen no coordinate
is omitted. The augmented column for \(\ell_j\) then has a separated
full-rank minor, as follows (the values displayed are approximations
of the rigorously enclosed determinants).

| Fixed rows | Arbitrary new rows | Original tree sizes used | Augmented minor |
|---:|---:|---:|---:|
| 14 | 5 | at most 7 | \(-5.31928\cdot10^{-20}\) |
| 15 | 4 | at most 8 | \(-1.01702\cdot10^{-15}\) |
| 16 | 3 | at most 9 | \(-9.79783\cdot10^{-12}\) |
| 17 | 2 | at most 10 | \(3.24714\cdot10^{-9}\) |

The true prefix rows are evaluated by the original strict rooted
recurrence at the authenticated real root; the augmented target uses
\(\ell_j(X^{d-1})=(d-1)!/(d+j)!\) exactly for each input size d.
The minors are selected by explicit original tree IDs under a
specified multiset enumeration. Outward arithmetic independently
checks the old null identities and separates every determinant
from zero. In particular no interval test that merely contains
zero is used to prove a rank bound.

## 2. Release row fourteen without a numerical search

On the first thirteen rows use only the eight active coordinates
of the original seed, with scalar clocks \(0,z,r,a,b,d,t,u\).
There is only the first physical copy U at u. On these coordinates
the incoming primitive of every child of size \(n\le4\) is
\(nA_iF_t=c_i^n\). For \(n=5\) it is \(c_i^5+H_i\varepsilon_{[t]}\)
with \(H_i=G(c_i)\) except \(H_U=G(u)+s\). The exact polynomial G
(degree at most five), nonzero s, and true original shape error
\(\varepsilon\) are those of the seed. Thus through size six the
ordinary input profiles on the active stages are pure except for
this one original unary mode. We keep the old physical rows,
not just their scalar evaluations.

First choose a true sixth-Beta row p on the old thirteen,
supported on the eight active sites. Set
\(p_U=-\ell_6(G)/s\) and solve scalar quadrature through degree six
on the remaining seven distinct clocks. Hence \(pH=0\), and
\(pF_t=\ell_6(X^{|t|-1})\) for every actual input through size six.

Choose a different clock \(x=2/5\), and prescribe a marked value
\(H_x=G(x)+\delta\) with \(\delta=1/3\). On the nine active sites,
the required degree-six scalar rule and the two actual mark
conditions \(qH=qCH=0\) uniquely specify q. In fact the physical
weights of the two special sites satisfy
\[
 \delta q_x=-\frac{\ell_5((X-u)G)}{x-u},\qquad
 s q_U=-\ell_5(G)-\delta q_x .
\]
Then solve degree-six cardinal quadrature on the other seven
sites, with these two additional known weights. Both weights
are rigorously nonzero at the seed, and \(q_x>1.3\cdot10^{-5}\).
There is also a direct algebraic guard for this pivot: \((X-u)G\)
is proportional to \(P_6(u)P_5(X)-P_5(u)P_6(X)\) with the seed's
monic shifted Jacobi polynomials \(P_5=XJ_4,P_6=XJ_5\) for
\(X(1-X)\). Since \(\ell_5P_6=0\), \(\ell_5P_5\ne0\) by its
positive norm, and \(u\) is not a zero of \(P_6\), the displayed
numerator cannot vanish.

Define the actual fourteenth row by
\[
                       A_{14}=\frac{p-q_{\rm old}A_{13}}{q_x}.
\]
The quantities on the right are thirteen-coordinate rows, so
this is strictly explicit. By definition \(qA_{14\times14}=p\)
with p padded, paying every original unary tree through size
seven by the nested moment identity. On an actual child t of
size \(n\le4\), evaluate this equation on its original profile:
\(n\ell_6 X^{n-1}=\ell_5 X^n\); since the old active inputs
are honest and the scalar rule is exact, \(n A_{14}F_t=x^n\).
At size five the same equality pays the scalar part, leaving
\(5A_{14}F_t=x^5+H_x\varepsilon_{[t]}\) by \(qH=0\).
This also verifies its real clock x by the first-order case.
Every nonunary of size at most seven either has all children
through four or has one size-five child and one leaf. The
former is the exact scalar payout, the latter is its single
\(CH\) correction, paid by \(qCH=0\). This proves the rooted
claim by equality. The two controls \(x,\delta\) can vary
independently in a real neighborhood of the displayed choices.

What still needs proving is the next fourth-Beta row through
size eight, including the true leaf-marked unary over each
size-six child. The current release earns the full next inlet
but does not assert that those additional transports are paid.

## Replay

Use Python 3 and python-flint. Set RK_RESEARCH_DIR to the directory
containing the pinned 17-stage seed. The replay contracts the exact
previous root box, checks the four augmented prefix determinants,
then builds the strict release from genuine scalar and mark rows.
It evaluates all 37 actual sixth-Beta reads on the thirteen old rows,
and all 85 actual fifth-Beta reads of the released fourteen-row bank:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
