# A seed-only eighth annihilator requires at least seventeen physical seeds

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field of characteristic
zero or \(103\). Use actual rooted grades (size minus one),
\(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\), and the original
reflected rows \(s=Nb-yb,\ d=2N(yb)-y^2b\). Assume \(f_8=9\),
\(s=0\), and at least fifteen distinct numerical labels on
physical \(d_i\ne0\) rows. Suppose all of \(E_8^\perp\) is
supported on those physical rows. Then there are at least
seventeen such physical rows. This statement needs no
reverse-rank premise and uses no zero signed \(d\)-pool
assumption at the large numerical label count.

A second conclusion with the same hypotheses is useful
at larger physical count: the actual \(F_5\) seed trace
cannot consist entirely of evaluations of polynomials
of degree at most five. In particular \(dF_5\not\subseteq
dK[Y]_{\le5}(y)\). This identifies what remains open
without asserting a complete seed-only exclusion.

## 1. Up to sixteen physical rows, the entire seed trace is polynomial

Let \(m\) be the physical seed count. By the
[backward census](../erk16-width25-eighth-nine-backward-census/README.md),
\(\dim E_8^\perp=7\) and \(b_t\ne0,\ y_t=d_t=0\).
Every original offseed coordinate axis lies in \(E_8\)
by the assumed support of its annihilator.
In particular \(e_t\in E_8\). The
[paid literal double jump](../erk-written-even-literal-all-fields/README.md)
and pure growth give \(f_5,f_6,f_7=5,6,7\), and the
[paid Hermite gains](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
give \(F_6=F_5+YF_5,\ F_7=F_6+YF_6\), with \(Y\)
the reflected pointwise clock.

The restriction of \(E_8\) to the physical seeds
has rank exactly \(m-7\): the entire \(25-m\)
dimensional offseed coordinate space is the kernel
of this restriction on the eighteen-dimensional
\(E_8\). The rank includes the nine independent
scalar powers through degree eight, because
evaluation on the at-least-fifteen distinct seed
labels is injective. Thus \(m\le15\) is impossible,
already over every paid field. If \(m=16\), that
restriction is exactly the scalar polynomial
space through degree eight, even if a numerical
fibre has two physical rows.

This exact scalar description descends through
the paid grades: \(YE_j\subseteq E_{j+1}\).
For \(v\in E_j\subseteq E_8\), represent its
seed trace by \(Q\) through degree eight.
If the seed trace of \(E_{j+1}\) is known to
have degree at most \(j+1\), multiplying \(Q\)
by \(Y\) agrees with such a polynomial at all
of the seed labels. The comparison has degree
at most nine, so it is an identity and
\(\deg Q\le j\). The actual scalar powers
through degree \(j\) are present, proving the
equality at every lower grade by induction.
In particular the fifth pure seed trace has
degree at most five.

## 2. A polynomial fifth fit gives enough original right ports at any \(m\)

Suppose now that the actual \(F_5\) seed trace
has degree at most five, either by Section 1
or as an additional premise for larger \(m\).
For \(w\in F_7\), the actual \(bw\) annihilates
\(E_8\) by the paid product at size \(7+8+1=16\).
Thus \(bw\) is seed-supported, by hypothesis;
in particular every \(F_7\) column vanishes
on \(J=\{i:d_i=0,\ y_i b_i\ne0\}\).

Let \(G\) be the original nonorigin, nonterminal
zero-\(d\), \(yb\)-zero sites, and let
\(\mathcal H\) be the compensated zero-mass
carrier on \(G\cup\{t\}\), of rank \(h=|G|\).
This entire carrier is in \(E_8\), since it is
offseed-supported. Its nonzero \(b\)-weighted
entries all have the same clock \(c=1\), and
their compensated mass is zero. Hence all its
scalar moments vanish. The actual origin is
zero on \(\mathcal H\); in the \(E_8\) scalar
and pure decomposition of a carrier vector,
the scalar part is anchored at \(c_o=0\),
and the moment tests against powers zero
through seven give the invertible anchored
Cauchy matrix for its quotient by \(X\).
Thus \(\mathcal H\subseteq F_8\).

If the fifth fit is zero, its two single
clock advances make \(F_7\) seed-null as well.
The zero \(J\)-reads, zero mass, and pure
origin give \(F_7\subseteq\mathcal H\).
Projecting off \(G,t\), the image of
\(F_8+A\mathcal H\) has dimension at most
\(9-h+(h-7)=2\), using \(AF_7\subseteq F_8\).
This contradicts the
[paid four literal receiver proof](../erk16-width25-zero-fifth-four-literal-receivers/README.md):
the retained seed labels and actual origin
supply the first four nonanchor first occurrences;
testing the anchor-and-first-three-root hull
times a cubic makes all earlier retained scalar
inputs zero. Discarded blind inputs can be
compensated at \(t\) without changing \(A\)
because \(Ae_t=0\). Thus the four primitive
values lie in the same rank-at-most-two image,
but a kernel primitive of degree at most eight
would have four distinct double roots and the
additional anchor root. No field ordering or
zero seed pool is used in that argument.

Now let \(r\) be the positive fifth trace rank.
The actual \(F_6\) trace is \(\mathcal Q+Y\mathcal Q\)
for the polynomial fifth trace \(\mathcal Q\).
Its highest mark adds one by degree-six
separation, and the pure rank allows no more.
Thus the common seed kernel in \(F_5,F_6\) has
rank \(5-r\) and is \(Y\)-invariant. Its
grade-five outgoing gain gives
\(5-r+3\le6\), so \(r\ge2\). The same single
new top-degree direction yields
\[
                  \mathcal Q=Q_0K[Y]_{\le r-1},
                        \qquad \deg Q_0\le6-r .
\]
In detail, every mark below the top degree
is already in \(\mathcal Q\), and starting
from a least-degree element gives the
consecutive basis by leading-degree subtraction.
The actual kernel is inside \(\mathcal H\),
so \(h\ge5-r\).

For actual \(F_5\) lifts \(w_j\) of \(Y^jQ_0\)
(\(0\le j<r\)), the true \(b\)-weighted rows satisfy
\(bw_j=Y^j bw_0\). At the physical seeds the
polynomial values match; outside the seeds
both rows vanish. In addition
\(Y^r bw_0=bYw_{r-1}\) comes from the actual
grade-six lift. The rows through mark \(r-1\)
annihilate \(E_{10}\), and the last annihilates
\(E_9\), by the paid products. In particular
\(bw_0\) has all scalar moments through degree
\(10+(r-1)\ge11\), not merely its unmarked
grade-five scalar budget.

Form the actual contrast
\[
                            V=Yb(Q_0(y)-w_0).
\]
At the seeds it is zero, and offseed it is
\(y_i b_i Q_0(y_i)\); in particular its support
lies in \(J\). Its global tests of degree at
most ten give \(I_{0,1}(YQ_0R)\) by the just
established scalar moments of \(bw_0\).
For \(\deg R\le2\) when \(r\ge3\), or
\(\deg R\le1\) when \(r=2\), the true row
\(YR(y)bw_0\) belongs to \(E_9^\perp\) by
the marked identities above. After applying
the true transpose it belongs to \(E_8^\perp\),
so vanishes outside the seeds. The actual
monomial primitive discrepancy of \(bYRQ_0\)
is in \(L_6\subseteq E_8^\perp\), since
\(\deg(YRQ_0)\le6\), by the
[paid reverse primitive law](../erk16-paid-physical-weak-ingress/README.md).
Thus on each original zero-seed receiver
\[
                           (N(R(y)V))_i=b_iI_{0,y_i}(YRQ_0).
\]
No assumption \(L_6=E_8^\perp\) or separate
polynomial partner for \(ybw_0\) was made.

## 3. Paid cubic and weak-four give the final physical saturation

If \(r\ge3\), \(\deg Q_0\le3\). The moment
Gram forces at least two distinct contrast
labels, and the three tests at the last
and two at the latest different numerical
label are all already paid. The
[paid cubic veto](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements)
then contradicts \(Q_0\ne0\).
Thus \(r=2\). With \(\deg Q_0\le4\), the
ordinary scalar hull tests exclude at most
three contrast labels. At four the exact
two latest right reads, and if necessary the
third right read at the latest different
clock, give the
[low-degree weak-four](../erk16-paid-low-degree-weak-ports/README.md)
or [quartic weak-four](../erk16-paid-weak-four-quartic-second-stop/README.md)
contradiction. In particular there are at
least five distinct numerical contrast labels.

Here \(h\ge3\) and the original physical seed,
blind, contrast and terminal roles are disjoint.
Thus \(m+h+5+1\le25\). Since \(m\ge16\),
equality is forced with \(m=16,\ h=3\), and
five distinct true physical contrast sites.
The original origin is seed or true contrast;
it is never in the blind or terminal set.
If seed, \(Q_0(1)=0\) by pure anchoring,
and all five contrasts avoid label 1. The three
true right stops and six hull tests pay the
[root-one scalar exit](../erk16-width25-five-contrast-root-one-reverse-only/README.md).
If the origin is itself a contrast, its label
is 1 and all other four avoid \(0,1\).
Those same exact right stops and six moments
give the [characteristic-103](../erk16-width25-five-contrast-reverse-only-103/README.md)
and [characteristic-zero](../erk16-width25-five-contrast-reverse-only-charzero/README.md)
reverse-only exits. This final saturation is
the only part restricted to these two domains.

Thus the hypothesis of a polynomial fifth trace
is impossible in the stated chart. By Section 1
it is forced for \(m=16\), which excludes that
case and gives the stated lower physical count.
At \(m\ge17\) this proof only requires a genuine
fifth activation of the extra seed-supported row;
it does not exclude such an activation.
