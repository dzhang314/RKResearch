# The live-blind eight-seed chart needs three early silent internal providers

Use the
[normalized eight-label zero-fifth chart](../erk16-width25-zero-fifth-eight-seed-normalization/README.md)
of original strictly explicit width-25, ordinary order
sixteen, pure ranks \((5,6,8,10)\), actual zero fifth fit,
and exactly eight numerical reflected seed labels.
Assume the **nonzero common blind tap** alternative of
the
[normalized suffix proof](../erk16-width25-zero-fifth-eight-seed-suffix/README.md).
Then all eight original blind stages precede the first
nonorigin output. Over characteristic zero or \(103\),
at least three distinct internal zero-output seed
representatives also precede that first output.
Thus the first and second nonorigin outputs occur
no earlier than physical stages **13 and 17**.
The zero-blind-tap arm and all further positions
remain separate; this is not an exclusion.

## 1. All blind stages, not just the tapped ones, are early

Let \(B=\operatorname{diag}(c)\) and use the original
rank-eight literal blind carrier \(\mathcal H\).
The previous suffix proof gives the nonzero blind
row functional \(\ell\), and
\[
      F_5=\ker\ell\cap\ker(\ell B)\cap\ker(\ell B^2)
                   \quad\hbox{inside }\mathcal H .
\]
At all output-bearing rows the actual blind tap row
is \(\tau_i\ell\); in the live alternative every
nonorigin output has \(\tau_i\ne0\), so every physical
position with \(\ell(e_j)\ne0\) is before the first
nonorigin output. If a blind row followed the very
last such position, its axis would have
\(\ell(e_j)=0\), hence would lie in \(F_5\).
Its \(A\)-column is in \(F_6\subset\mathcal H\),
and by strictness uses only later blind positions.
All blind axes after the last \(\ell\)-active site
therefore span an actual invariant coordinate
space with zero output weight. These stages can
be deleted: no retained row reads their columns,
and their \(b\)-entries vanish. The
[established ring floor 25](../erk16-arbitrary-ring-floor25/README.md)
precludes a nonempty deletion. Thus all eight
blind stages precede the first nonorigin output.
This deletion step is valid over every paid field
on the normalized live alternative.

By the
[paired timing theorem](../erk16-width25-zero-fifth-eight-seed-grid-timing/README.md),
each of the seven internal pairs has an original
representative before the second nonorigin output,
and at least six of them are zero-output. Counting
those six, the eight blind stages, the origin and
the first nonorigin output gives sixteen real
physical predecessor positions, so the second
nonorigin output is at least stage 17.

## 2. Comparing the first output with its earlier seed providers

Let \(u\ne0\) be the forward clock of the first
nonorigin output and \(\tau\ne0\) its blind row
coefficient. A zero-output **internal** seed row
has zero \(F_6\) reads (since \(F_6\subset\mathcal H\)),
and hence actual monomial stage order six.
Its row on \(\mathcal H\) annihilates \(F_5\),
as \(AF_5\subset F_6\). Its blind taps
are therefore \(\ell\) times a polynomial in the
blind clock of degree at most two. By contrast
the first output has actual stage order eight
and blind row \(\tau\ell\).

Normalize clocks by \(u\), and write \(r_j\) for
the clocks divided by \(u\) of the zero-output
internal providers preceding this output,
in their physical order. At the first output
the other earlier seed rows are the origin
and possibly its same-clock zero-output mate.
They have clock zero. Thus for a polynomial
\(f\) of degree at most five with \(f(0)=0\),
the row equation at an earlier provider is,
after eliminating the common blind moments
from the first output's degree-seven row identities,
\[
 I_{0,r_j}(f)
       = I_{0,1}(P_j f)
              -\sum_i \lambda_i P_j(r_i)f(r_i)
              +\sum_{i<j}\nu_{ji} f(r_i).                     \tag{1}
\]
Here \(P_j\) is its normalized degree-at-most-two
blind polynomial (original variable scaled by
\(u\), coefficient divided by \(\tau\)),
\(\lambda_i\) is the first output's actual scalar
tap to provider \(i\), divided by \(u\), and
\(\nu_{ji}\) the earlier-provider taps into
row \(j\), also divided by \(u\).
The first output can test \(P_j f\) since its
degree is at most seven; its constant term is
zero, so no origin tap is lost. These equations
use the original physical chronology, not a
numerical sort of the plotted abscissae.

## 3. Zero or one internal provider before the first output

If no internal provider is earlier, use the
first such zero-output row after the first
output and before the second. It exists by
the paired timing theorem. Its only earlier
nonzero seed clock is then \(u\), at that
first output. The corresponding formula
in normalized variables is
\[
                   I_{0,r}(f)=I_{0,1}(Pf)+\nu f(1).
\]
Take \(f(X)=X(1-X)J_3(X)\), with \(J_3\)
the monic beta Jacobi cubic. Since \(P\) is
quadratic and \(f(1)=0\), its primitive
must vanish at \(r\). The exact primitive is
\(-X^2(X-1)^2(14X^2-14X+3)/84\).
On all 42 ratios of distinct internal
Lobatto labels it is nonzero at \(103\).
If \(r=1\), testing instead with
\(f=X(1-X)g,\ \deg g\le2\), gives
\(P=1\) by the paid beta Gram;
then \(\nu=0\).
The two rows at the same clock agree on
all blind positions, and their only other
possible difference is between the origin
and the zero-output origin mate, whose
clock is also zero. The row sums fix that
difference's total to zero. Those two
origin-pair values are identical on \(E_6\)
by the zero-fit structure. Thus the two
same-clock internal rows agree on \(E_6\)
as input functionals, and their true rooted
profiles through grade seven agree by unary
extension and products. This contradicts
the distinct physical \(w\)-reads in each
seed pair.

If just one internal provider precedes the
first output, apply (1) at that provider.
Testing all \(f=X(X-r)g,\ \deg g\le3\)
forces the degree-four determinant of the
three \(I_{0,1}(X^j f)\) rows, \(j=0,1,2\),
and the row \(I_{0,r}(f)\) to vanish.
Its exact scalar polynomial, up to the
displayed constant normalization in the replay,
is
\[
        r^3(r-1)^2(98r^4-224r^3+189r^2-70r+10).
\]
Again it is nonzero at all 42 unequal ratios.
For \(r=1\) the same beta Gram
gives \(P=1\), then \(\lambda_1=0\).
The rows of the provider and the first
output again agree as \(E_6\)-functionals
on the only available blind and zero-clock
providers; in particular that output
does not read its earlier mate. Their
through-grade-seven equality contradicts
the genuine same-pair \(w\)-difference.

## 4. Exactly two internal providers before the first output

Let the two distinct normalized clocks be \(r,s\)
in their strict physical order, and use (1)
at those two rows. With
\[
                           W(X)=X(X-r)(X-s)
\]
the three choices \(f=WX^j,\ 0\le j\le2\),
kill all correction terms. Thus both quadratic
blind polynomials \(P_r,P_s\) arise from the same
three-by-three moment Gram
\((I_{0,1}(WX^{i+j}))_{i,j=0}^2\), with respective
right sides \(I_{0,r}(WX^j)\) and \(I_{0,s}(WX^j)\).

For the additional test \(f_*=X(X-r)\) the
earlier seed source is again killed at both rows.
Put
\[
        R_t=I_{0,1}(P_t f_*)-I_{0,t}(f_*),
                                   \qquad t=r,s.
\]
Both equations identify \(R_t=\lambda_2 P_t(s) f_*(s)\)
with the same **actual** tap \(\lambda_2\) at the
later provider into the first output. Therefore
\[
                              R_r P_s(s)-R_s P_r(s)=0 .
\]
The replay checks all \(7\cdot7\cdot6=294\)
ordered root triples (first output, first
provider, second provider), including a
provider sharing the output's clock.
The signed Gram is invertible and this last
determinant is nonzero in every geometric
case at \(103\). No sign restriction on
the signed auxiliary weight \(W\) is used.

All ratio checks transfer to characteristic zero
by the fixed simple monic Lobatto root grid, as
in the paired timing proof. In the two-provider
case the reduced Gram is a unit, so the true
unique blind polynomials are integral by Cramer's
rule and the determinant reduces. This closes all
three stated small-provider counts in the two
domains. Finally three preceding internal
providers, eight blind positions and the original
origin require at least twelve physically earlier
rows, so the first nonorigin output is at least
stage thirteen.

Run the standalone exact polynomial and finite
grid replay with Python and python-flint:

    python3 replay.py
