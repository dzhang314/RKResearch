# Nine-pool six contrasts: at most two physical leakage sites and chronological debits

Let an original strictly explicit 25-stage tableau have ordinary
order sixteen over a field with \(16!\ne0\).
Assume \(f_7=7,\ f_8=10\) in rooted grades (size minus one),
exactly seven numerical reflected seed labels, original
nonorigin blind rank four, six numerical true contrasts,
nine nonzero signed \(yb\)-pools, and a true contrast at the
physical origin. The actual leakage functional is supported
on at most two original blind positions, at one numerical
clock. In the singleton arm the other three blind positions
are literal pure axes and give a stronger original timing bound.
In characteristic zero or \(103\) the first two nonorigin
contrast stops cannot both have zero leakage, in either arm.
No remaining nonzero-leakage chart or unconditional width-25
theorem is asserted.

## 1. Original pure spaces and their physical support

Put \(y=1-c,\ C=\operatorname{diag}(c)\) and
\(d=2A^{\mathsf T}(yb)-y^2b\).
The [full-eighth census](../erk16-width25-full-eighth-lower-middle-census/README.md)
earns \(f_5=5,f_6=6\), the original full \(E_8\) band,
the live zero-seed terminal, and the actual base pair
\((Q,P)\) of degree bounds \((4,3)\), with \(Q\ne0\).
Its genuine contrast is \(V=ybQ(y)-dP(y)\).
The fourteen physical seed rows, four nonorigin blind
rows, six distinct physical contrasts and terminal
exhaust the twenty-five stages. The
[seventh-seven clock calculation](../erk16-width25-seven-seeds-seventh-seven-blind-outside/README.md)
gives
\[
 W=F_7+CF_7,\qquad \dim W=8,
 \qquad \operatorname{rank}(W|_{\rm seed})=\min(5,s)
\]
for \(s\) the number of seed labels where \(Q\ne0\).
Its seed kernel lies in the compensated blind carrier
\(\mathcal H\) of dimension four, so \(s\ge4\).
The six true contrast labels have nonzero \(yb\)-pools:
their unique nonseed contribution is nonzero and the
seed contribution sums to zero by the actual fit and
the zero signed seed pool. The three other nonzero
pools are seed-only at roots of \(Q\), by the latter
same relation. Hence \(s=4\), and these are exactly
the three seed labels that are roots of \(Q\).
Call the other four labels **active seed labels**.
The seed kernel in \(W\) now has dimension four, so
\(\mathcal H\subset W\).

Write \(U=F_5\cap\mathcal H=F_6\cap\mathcal H\), the
invariant rank-three kernel of the genuine single
fifth advance. The first fit space in \(F_5\) has
paired basis \((Q,P),(YQ,YP)\). At least one degree of
the base pair saturates its bound, by the original
paid cubic veto. The actual clock refunds through
\(F_4,F_3\) give paired degree bounds \((4,3),(3,2)\),
respectively. Indeed at each refund compare the paired
fit of the actual next clock mark with the original
polynomial multiplied by its clock, at degree at most
six on the seven seed labels. Thus \(F_3\subset U\),
and the \(F_4\) fit is confined to the base line.

For the rank step, the ordinary quadratic defect is
nonzero: its value at the first row where \(c\ne0\)
is \(-c^2\). Paid strict growth gives \(f_3\ge2\) and
\(f_4\le4\).
If \(f_4=3\) then \(f_3=2\). A clock-invariant \(F_3\)
would charge two ranks into \(F_4\) by the
[paid outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/README.md).
Otherwise \(F_4=F_3+CF_3=U\), and the paid incoming
gain into invariant \(F_4\) gives the same contradiction.
Thus \(f_4=4\), its fit line is present, and \(F_4=U+Kw\)
for an actual \(w\in F_4\) giving the base pair.
If \(f_3=3\), then \(F_3=U\) is invariant and the
outgoing two-rank gain would give \(f_4\ge5\).
So \(f_3=2\). We do not need to assert that \(F_3\)
or \(F_2\) is noninvariant.

The true single advances give
\(F_j=U+\operatorname{span}(w,Cw,\ldots,C^{j-4}w)\)
for \(4\le j\le7\), and the same expression with
four powers beyond \(w\) gives \(W\).
The \(F_7\) seed restriction has rank four, since
a cubic times \(Q\) is separated on the four active
seed labels; hence \(F_7\cap\mathcal H=U\).
Let \(q(X)=Q(1-X)\), and let \(L_4\) be the monic
polynomial on the four active **forward** seed clocks.
Then \(L_4(C)w\in\mathcal H\setminus U\), since it
kills the seed restriction, vanishes on the live
zero-seed coordinates, and has a nonzero fourth
clock component modulo \(U\).

## 2. The actual leakage functional has at most two sites

Let \(\ell:\mathcal H\to K\) be a nonzero functional
with kernel \(U\). Clock stability of \(\mathcal H,U\)
gives a scalar \(\lambda\) on their quotient. For each
original blind position \(j\), its compensated axis
\[
                   h_j=e_j-(b_j/b_t)e_t
\]
is a genuine clock eigenvector: if \(b_j\ne0\),
then \(y_jb_j=0\) forces \(c_j=c_t=1\).
Thus \(\ell(h_j)\ne0\) implies \(c_j=\lambda\).
Let \(w_{\mathcal H}\) be the terminal-compensated
vector with the original blind reads of \(w\).
The genuine \(L_4(C)w\) is its \(L_4\)-image in
\(\mathcal H\), since they have the same blind
reads and the carrier prescribes the compensation.
As \(L_4(C)w\notin U\), it follows that
\(L_4(\lambda)\ell(w_{\mathcal H})\ne0\);
in particular \(\lambda\) differs from all four
active seed clocks.

For every \(f\in F_3\), multiplication by \(f\)
preserves \(\mathcal H\) and \(U\).
For the carrier, \(f\odot h\) for \(h\in\mathcal H\)
has only blind support and is pure grade at most
eleven, so has zero original \(b\)-mass.
For the kernel, \(U\subset F_4\) and the product
has grade at most seven and still zero seed read;
hence it belongs to \(F_7\cap\mathcal H=U\).
The multiplier consequently acts by a scalar on
\(\mathcal H/U\). But \(f\odot w_{\mathcal H}=f\odot w\)
on the blind and terminal support, and is zero
elsewhere, since \(f\) itself has only blind support.
It belongs to \(F_7\cap\mathcal H=U\), so the
scalar is zero by \(\ell(w_{\mathcal H})\ne0\).
On a compensated axis the multiplier is exactly
\(f_j h_j\): the product's zero mass gives
\(f_jb_j=0\), so the compensation does not change it.
We have proved
\[
                  f_j\,\ell(h_j)=0
                 \qquad (f\in F_3).
\]
Since the \(F_3\) coordinate rank is two, it has
at least two nonzero physical support sites.
The support of \(\ell\) therefore has size at most
two, and every such physical site is \(F_3\)-null.

In fact physical stages two and three are always
\(F_3\)-active. The second stage has \(c_2\ne0\),
otherwise it duplicates the origin and can be
cropped by redirecting its taps and output weight to the
origin, contrary to the
[established ring floor 25](../erk16-arbitrary-ring-floor25/README.md).
Its quadratic defect \(D=2Ac-c^2\) has \(D_2=-c_2^2\ne0\).
If all \(F_3\) reads at stage three vanished, then
\((AD)_3=A_{32}D_2=0\), so \(A_{32}=0\).
Now \(D_3=0\) gives \(c_3=0\), and that row also
duplicates the origin. This is again impossible.
Thus the leaking positions are strictly later.
If there are two leaking positions, \(F_3\)
is supported exactly on stages two and three and
spans their two literal axes. In particular that
arm has clock-invariant \(F_3\) and both leaking
positions have the same clock \(\lambda\).

If the support of \(\ell\) is the singleton \(g\),
then \(U\) is spanned by the other three compensated
axes. Every element of \(U\subset F_7\) vanishes at
the live terminal, so these are literal axes
\(e_i\), with \(b_i=0\), for three original positions
\(B_0\). Here \(w_g\ne0\) since
\(\ell(w_{\mathcal H})\ne0\). No assertion about
\(b_g\) is needed. The three literal axes need not
have distinct clocks.

Define the **high set** to consist of the six true contrasts,
the six physical seed rows at the three roots of \(Q\),
and the terminal. Each member has zero \(F_7\) reads:
for the seed rows this is the genuine \(Q\)-multiple fit,
and for contrast and terminal it is the full \(E_8\) live
axis pairing. The original origin is a high member;
every other high member has nonzero forward clock
(the seed-only pool labels avoid \(0,1\) in reflected
coordinates, since \(Q(1)\ne0\)). At each high member the
genuine primitive identities therefore give
\(A(c^k)=c^{k+1}/(k+1)\) in its coordinate for \(0\le k\le6\).
In the singleton arm there are no original taps there from
any \(i\in B_0\):
\(Ae_i\in F_5\) and that read vanishes.
For a provider coordinate at an active seed or at \(g\),
each column \(Ae_i\) with \(i\in B_0\) instead has read
\(w\) there times a single affine polynomial in the forward
clock, by \(F_5=U+\operatorname{span}(w,Cw)\).

## 3. Actual chronology in the singleton arm

A **provider category** is one of the four active seed
clock classes or the singleton \(g\). Their clocks are
five distinct values and the \(w\)-read is constant and
nonzero within each category. Let \(j\) be the physically
last of the three axis positions. If two different provider
categories had some original corresponding row before \(j\),
then \(Ae_j\) would vanish at those two earlier rows.
Its affine fit would have two distinct roots, so \(Ae_j\in U\).
Strictness and maximality of \(j\) among the three axis
positions would imply \(Ae_j=0\) everywhere. Since \(b_j=0\),
one could delete that original stage without changing any
rooted condition (no retained row reads the column).
The [established ring floor 25](../erk16-arbitrary-ring-floor25/README.md)
would be contradicted. Consequently **at most one provider
category has appeared before the last axis position**.

Let \(i\) be the first nonorigin high row.
For \(k=0,1,2\) the \(i\)-sums of \(A C^k w\) vanish
by \(A C^k w\in F_7\). All axis taps are zero,
the original high origin has \(w=0\), and the other
past terms are providers. Grouping only as a linear
moment identity, the three vanishing moments say that
the nonzero provider \(w\)-weighted tap pools occupy
at least four distinct provider categories, unless
all vanish. If all vanish, the unweighted provider tap
pools also vanish since their \(w\)-reads are constant
nonzero, and \(Ac\) vanishes at \(i\): the high origin
has \(c_o=0\), no other high row precedes \(i\), and no
axis taps contribute. This would contradict
\((Ac)_i=c_i^2/2\ne0\).
Thus at least four provider categories precede \(i\).
By the previous bound the last axis position precedes
\(i\) as well. Counting the origin, three axis rows
and four distinct provider representatives before
\(i\) gives original physical position at least nine.
No repeated seed row was merged.

More generally, at **any** true contrast with
\(A_{i,g}\ne0\) the same three \(A C^k w\) moments
have a nonzero contribution from \(g\), while all
past contrasts and all seed-root/terminal high reads
of \(w\) are zero. Therefore at least three distinct
active seed categories have individually nonzero
pooled taps there. Each supplies some strictly earlier
original physical row. This is stronger than merely
counting three earlier physical seed stages.

The first nonorigin high row is at least stage eight even
in the two-position arm. Here stages two and three are the
two literal \(F_3\) axes, and a high row annihilates their
taps. More generally its \(A\)-row on \(\mathcal H\) is
\(\tau\ell\) for some scalar \(\tau\), since it vanishes on
\(U\). The earlier four active seed categories and the
possible blind \(\lambda\)-category contribute to the three
vanishing \(A C^k w\) moments, with the latter coefficient
\(\tau\ell(w_{\mathcal H})\). If all these coefficients
vanish then \(\tau=0\), and the first high row has \(Ac=0\)
as before. Thus there are at least four earlier nonzero
provider pools, each with some original provider outside
stages two and three. Counting those four rows, the two
axes and the origin gives the stated bound.

## 4. In both arms the two forward stops cannot both be clean

Put \(\theta=q(c)-w\). It is zero at all seed rows.
Let \(\theta_{\mathcal H}\) have its blind reads
with terminal compensation, and let
\(\sigma=\ell(\theta_{\mathcal H})\).
At any high receiver \(i\), the restriction of its
actual \(A\)-row to \(\mathcal H\) vanishes on \(U\):
\(AU\subset F_5\) and that read is zero.
Thus it equals \(\tau_i\ell\) for a scalar \(\tau_i\).
When the support is the singleton \(g\), one may
normalize \(\ell(h_g)=1\), giving
\(\tau_i=A_{i,g}\), \(\sigma=\theta_g\).
Let \(u\) be the first nonorigin true contrast clock,
and \(v\) the next one in physical chronology.
The three ordinary masks \(X,X^2,X(X-u)\) have degree
at most two. Their genuine primitive corrections lie
in \(F_7\), since \(w\in F_4\) and \(\deg q\le4\).
Their common factor \(X\) kills the actual origin, and
the last mask kills the first nonorigin contrast.
Since the blind quotient has clock \(\lambda\),
the remaining equalities are
\[
 \begin{split}
 I_{0,u}(Xq)&=\lambda\tau_u\sigma,\qquad
 I_{0,u}(X^2q)=\lambda^2\tau_u\sigma,\\
 I_{0,v}(X(X-u)q)&=\lambda(\lambda-u)\tau_v\sigma .
 \end{split}
\]
The row subscripts are physical rows with the
indicated clocks. None of these equations substitutes a
numerical clock for an actual tap.

If all three right sides vanish, remove the origin
from the monic nine-pool hull in forward orientation.
It is the same weight-\(X(1-X)\) beta pencil as in the
[seven-contrast scalar theorem](../erk16-width25-seven-seeds-seven-contrast-nine-pools-103/README.md)
and its
[characteristic-zero lift](../erk16-width25-seven-seeds-seven-contrast-nine-pools-charzero/README.md).
The two outer pairs and the other inner reverse row
are genuine (use the pinned full-\(E_8\) reverse port
at the two latest true contrasts).
To match the scalar roles, designate any two of
the three seed-only roots as missing and leave the
third among the two unmarked roots of that scalar
degree-eight hull. The first/last outer and two inner
marked roots are all actual distinct true contrasts.
The six distinguished scalar roots and all six
primitive equations therefore satisfy that theorem,
without adding a physical contrast or changing the
chronology. This gives a contradiction in
characteristic zero or \(103\).

Hence a surviving chart in these domains requires
\(\lambda\sigma\ne0\) and at least one of
\(\tau_u\ne0\) or \((\lambda-u)\tau_v\ne0\).
At any high receiver with \(\tau_i\ne0\), the
\(\lambda\)-pool of the blind terms in \(A_iw\)
is \(\tau_i\ell(w_{\mathcal H})\ne0\); the blind
terms at any other numerical clock vanish.
The three true \(A C^k w\) moments, \(0\le k\le2\),
therefore force nonzero pooled taps from three
different active seed clock categories. In
particular both arms require some earlier actual
leaking position and three distinct earlier active
seed providers at such a receiver. In the
two-position arm this is a statement about the
aggregate leakage functional, not both individual
taps. Nothing is claimed about the remaining
nonzero-leakage configurations beyond these
necessary conditions.
