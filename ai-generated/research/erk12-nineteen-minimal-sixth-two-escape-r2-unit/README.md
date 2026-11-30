# A compulsory quiet unit and minimum fifth adjoint in the ERK12 two-head polynomial case

**Result.** In real strict width nineteen and ordinary rooted
order twelve, assume \(f_5=5,f_6=6\), \(r=2,f_4=4\),
\(\dim(W+WC)=8\) for \(W=\operatorname{Ann}(E_6)\), and at
least seven active numerical labels of \(\ell=bA-b(I-C)\ne0\).
If the true grade-four head \(h\) has a polynomial fit
\(\ell\odot h=\ell G(c)\) with \(G\in P_4\), then its fit
is nonzero, the last quiet living physical row has
unit clock and no outgoing tap to any later \(b\)- or
\(\ell\)-active slot, and \(L_5=\ell P_4\) is the actual
fifth adjoint. The degree of \(G\) is not assumed small
in this ingress. The polynomial condition itself is
not inferred if \(\ell\odot h\) generates the accessory.
This is a scoped reduction; the real interval remains
**19–21**.

Use true grade equal to rooted size minus one and
\(Y=I-C\), the original reflected diagonal.
The [two-escape structure](../erk12-nineteen-minimal-sixth-two-escape-structure/README.md)
gives \(L_j=\ell P_{j-1}\) for \(j\le4\),
\(E_7=\operatorname{Ann}(\ell P_3)\), no localized
nonzero row of \(W\), and pointwise
\(b_i=\ell_i=0\) on all support of \(U\).
For \(r=2\),
\(F_5=U+wP_1,\ F_6=U+wP_2\) and \(\dim U=3\).
The paid \(CF_4\subset F_5\) forces the
head coefficient of \(F_4\) to be constant:
compare the degree-two marked coefficient
on at least four effective head labels.
Thus \(f_4=4\) gives \(F_4=U+\mathbb R h\),
and \(h\) is a genuine grade-four whole head.
It has \(\ell\odot h\in W\) by \(1+4+6=11\);
its membership in \(\ell P_4\), specifically,
is the polynomial fit premise here.
We do not use \(Ch\in F_4\).

## 1. The actual quiet fibre and its last living read

On every active site \(h_i=G(c_i)\).
The active sites have individually distinct
clocks, since two peers would agree on
\(1,U,h\) at a clock, giving a forbidden local
contrast in \(W\).
Thus the actual moments
\(\ell P_{10}\mathbf1=0\) require at least
twelve individually active sites.
The active projection of
\(E_7=P_7(c)+U+hP_3\) is precisely \(P_7\),
since \(\deg G+3\le7\).
Its rank is also the active count minus
four by the true annihilator, so there
are exactly twelve active sites and
seven quiet sites, \(S=\{i:\ell_i=0\}\).

Let \(g=G(c)-h\), genuine through grade four.
The actual quiet planes of \(E_7,E_6\) are
\[
                  \mathbb R^S=U+gP_3,\qquad
                 E_6\cap\mathbb R^S=U+gP_2,
\]
from the same polynomial comparison on
twelve active labels and \(\deg G\le4\).
There are exactly four effective quiet
labels, at which \(g_t\) is independent of
the local \(U_t\). Indeed the whole local
quiet plane is \(U_t+\mathbb R g_t\), so
each nonzero quotient contributes one.
The restriction of \(W\) to \(S\)
is one nonzero line, with four nonzero
fibre-amplitudes on \(g\) by the three
true moments \(gP_2\).
Denote this quiet row line by
\(\mathbb R\sigma|_S\).

If \(G=0\), all seven quiet axes are
genuine grade-seven pures and hence all
their individual \(b\) are zero.
The [paid reverse fold](../erk12-nineteen-minimal-sixth-two-escape-folded-reverse/README.md)
excludes this, with twelve distinct
active labels. Its proof applies here
even though \(Ch\) was not paid at grade four.

If \(G\ne0\), the true \(b\odot h\) kills \(E_7\)
by \(4+7=11\), so is \(\ell B_3(c)\).
Thus any quiet living site has
\(h_i=0\).
There is at most one quiet living site
per effective fibre, because \(U_t\)
vanishes pointwise at each such coordinate
and has codimension one in that fibre.
It follows that \(g_i=G(c_i)\ne0\)
on each quiet living site, that all
other quiet peers of that fibre are
literal \(U_t\) axes, and that
\(\sigma_i\ne0\).
The original \(b\odot g\) is supported
on just these quiet living slots.
Consequently their \(G\)-weighted
ordinary quadrature is exact through
degree seven (true cost \(4+7=11\)).
A real positive squared hull
gives \(\deg G+2\,\#\mathrm{lives}>7\),
in particular a last quiet living
row \(j\) exists and \(\sigma_j\ne0\).

## 2. Paid terminal paths with raw coordinates removed

For this argument remove only physical positions
where **both** \(b_i=\ell_i=0\). It is only a restriction
of genuine word states, not an ordinary RK quotient.
Each prefix of every tested right \(b\)-word of cost
at most four is a constant multiple of \(bY^d\)
plus an actual \(L_d=\ell P_{d-1}\) row, as in the
[folded-word lemma](../erk12-nineteen-minimal-sixth-two-escape-folded-reverse/README.md#1-true-word-states-and-why-all-intermediate-applications-still-transfer).
It therefore vanishes at the removed positions.
The required \((\ell Y^m)A\) for \(m=0,1,2\)
also have support only on retained positions,
by membership in \(L_{m+2}=\ell P_{m+1}\).
Restriction at each genuine intermediate
state preserves all such word identities,
and clock restriction commutes with \(Y\).
We henceforth use the restricted strict
operator for these numerical path tests;
each tested \(b\)-word read agrees with
the original. At every retained position the
entry of \((\ell Y^3)A\) agrees with its original
entry as well, since its single input
\(\ell Y^3\) was supported on retained positions.

There cannot be five or more active positions
strictly after the last quiet living row \(j\):
they would supply an actual final five distinct
active positions in this restricted strict operator.
The exact [four-cost terminal calculation](../erk12-nineteen-minimal-sixth-two-escape-folded-reverse/README.md#2-the-purely-paid-four-cost-terminal-contradiction)
uses only final **five** physical active positions
(the suffix input of its commutator is \(z_2\)
supported on exactly those five).
Choose two additional earlier active labels
distinct from those five, available among the twelve,
to initialize the seven-node barycentric construction.
All numerical \(z_2,z_3,z_4,z_5,z_6\)
then have the exact required trailing supports.
The ordinary and \(\ell\) word identities are
the original preserved ones. The proof of the
two nonzero reverse pivots uses only the initial
three active terminal positions and the genuine
global row identities, so earlier quiet living
positions do not change it.
Thus the same contradiction applies to this
restricted suffix without demanding that every
original \(b\)-live slot be active.

## 3. A four-site tail with a true quiet inlet is impossible even at a repeated clock

Suppose \((\ell Y^3)A\) has a nonzero quiet read.
It belongs to \(L_5\subset W\), hence its quiet
restriction is a nonzero multiple of \(\sigma\).
In particular its original \(j\)-read is nonzero.
All the first three marks \((\ell Y^m)A\),
\(m=0,1,2\), vanish there. By Vandermonde on
distinct active clocks, the outgoing \(j\)-column
must meet at least four later active slots.
By §2 it meets exactly four, at the final four
retained positions. These are distinct active
clocks. The nonzero column \(A e_j\) in the
restricted operator is the one-dimensional
four-site barycentric vector \(\nu\) (up to nonzero
scale), defined by its first three \(\ell\)-marks
being zero.
This scalar statement uses the actual original
\(j\)-column, not any assigned model to a guess.

On those last four slots \(A\nu\) is a scalar
times the usual Newton-marked three-site
vector, and successive advances give two
sites and one site by strictness and the
same \(\ell\) marks as in the terminal proof.
The last two pivots are nonzero by its initial
three-clock reverse argument. The first of
these three pivots, on \(\nu\), is also nonzero:
if \(A\nu=0\), the exact \(bA^2Y\nu=3bA^3\nu\)
and the nonzero two later pivots contradict
\((Y-y_{\rm front})\nu\) being the three-site
vector. This word comparison is paid since
\(\nu\) kills \(\ell P_2\).
The active literal terminal is living by the
original width-eighteen floor, with reflected
clock \(T\ne0\) from its nonzero \(\ell\).
Thus \(z_i=A^i e_j,\ i=1,2,3,4\), are a
triangular basis on the last four positions,
with \(\mu_i=b z_i\) and \(\mu_4\ne0\).

All \(b\)-word identities through cost four
are exact at \(e_j\), since its \(\ell\)-read
is zero (also \(e_j\in E_7\) genuinely).
In particular, writing \(t=Y_j\),
\[
                       \mu_i=b_jt^i/i!\quad(1\le i\le4).
\]
So \(t\ne0\).
For the actual commutator \(D=AY-YA-A^2\),
any word sandwich by \(D\) has zero
continuous model: a scalar row \(f\)
gives \(YJf-J(Yf)-J^2f=0\) for the
reflected integration operator \(J\).
The required words therefore vanish at
\(e_j\) when of total cost at most four.
For the following calculation put
\(q=\mu_3/\mu_4\) and
\(r=(\mu_3^2-\mu_2\mu_4)/\mu_4^2\).
By exact moments \(r\ne0\).

The common kernel of \(b,bA,bA^2\)
on the four-site suffix is a line
\[
                       u=z_1-q z_2+r z_3+s z_4
\]
for a uniquely determined \(s\);
this follows from the triangular
nonzero final \(\mu_4\).
It contains \(D e_j\).
If the first active successor's reflected
clock differs from \(t\), the actual first
coefficient of \(D e_j\) is nonzero,
so \(u\) is killed by the three paid
reads \(bY,bAY,bY^2\).
First \(bY u=0\) gives \(sT\mu_4=0\),
since its other terms sum to \(bA u=0\).
Then \(bAY u=0\) gives
\(r y_{\rm pen}\mu_4=0\), where
\(y_{\rm pen}\) is the actual penultimate
reflected clock: the first two terms
cancel by the exact \(2(\mu_3-q\mu_4)=0\).
Because \(r\ne0\), this clock would be 0.
But then \(bY^2 z_3=T bY z_3=T\mu_4\),
by the actual two-site support of \(z_3\).
The first two terms of \(bY^2 u\) again
cancel, leaving \(rT\mu_4\ne0\).
This contradicts the third paid read.

If the first active successor has the
same reflected clock \(t\), the leading
coefficient of \(D e_j\) is zero, so the
same one-dimensional kernel forces
\(D e_j=0\).
Thus \(Yz_1=t z_1-z_2\) and
\[
                       D z_1=(t-Y)z_2-2z_3 .
\]
Its leading coefficient on the last three
slots is nonzero, because their first
active clock differs from \(t\).
The genuine reads \(b,bA\) kill \(D z_1\)
by total costs at most four at \(e_j\).
Their exact kernel on those three slots
is \(z_2-q z_3+r z_4\).
But the further cost-four \(bY D z_1=0\)
would give \(rT\mu_4=0\) on this line,
since \(bYz_2=\mu_3,\ bYz_3=\mu_4\).
This is the same contradiction.
Thus the first-successor same-clock alternative
has not been treated as a distinct-clock premise.

## 4. The quiet unit, dead outgoing column and actual fifth rank

It follows that the genuine \((\ell Y^3)A\)
has **zero** quiet restriction.
At the last quiet living \(j\), all four marks
\((\ell Y^m)A,\ 0\le m\le3\), vanish.
There are at most four later active slots
and no later retained quiet living slot.
Their distinct clocks and nonzero \(\ell\)
force the actual outgoing \(j\)-column to
be zero on all later retained slots,
by order-four Vandermonde.
This makes \(bA e_j=0\) genuinely.
Since \(\ell_j=0\), the actual
\(bA=bY+\ell\) gives \(Y_j=0\);
the original abscissa is exactly one.
The fact does not assert a zero original
tap into an omitted slot with \(b=\ell=0\).

Also the true fifth residual
\(\ell_5=bY^4A-bY^5/5\) vanishes at \(j\):
all later \(b\)-reads of its column are zero
and \(Y_j=0\).
As \(\ell_5\in W\) and \(\sigma_j\ne0\),
its entire quiet restriction is zero.
The exact \(L_5\) generator recurrence uses
\(L_4,L_4Y,L_4A,\ell_5\).
All these rows now have zero quiet restriction,
and hence lie in \(\ell P_4\).
The true consecutive \(\ell\)-marks already
span that space. Thus \(L_5=\ell P_4\)
exactly, without assuming minimum at the
outset. In particular every genuine primitive
through the fifth adjoint can now be read
literally at a quiet site.

[QuietUnitTailBudget.lean](QuietUnitTailBudget.lean)
checks the pure word-cost arithmetic and
the actual geometric moment discrepancy.
The strict tableau and word transfer proof
is written.
