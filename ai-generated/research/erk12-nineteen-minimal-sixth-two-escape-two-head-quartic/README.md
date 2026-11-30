# The sparse quartic two-head case cannot have two backward clock escapes

**Result.** In strict real width nineteen, ordinary rooted order
twelve, \(f_5=5,f_6=6\), consider forward head length \(r=2\)
and \(f_4=3\). Let the actual nonzero
\(\ell=bA-b(I-C)\) have at least seven active numerical labels.
Then the rank-eight geometry \(\dim(W+WC)=8\),
\(W=\operatorname{Ann}(E_6)\), is impossible.
Together with the
[prior one-escape case](../erk12-nineteen-minimal-sixth-two-head-quartic/README.md),
this removes the entire **noncyclic many-label** \(r=2,f_4=3\)
case. The actual \(r=2,f_4=4\), smaller support and other
forward charts are separate. The unrestricted real interval
stays **19–21**.

Use true grade equal to rooted size minus one, the original clock
diagonal \(C\), and \(P_j\) the scalar degree rooms.
The [pooled-donor ingress](../erk12-nineteen-minimal-sixth-two-head-quartic/README.md#2-the-true-algebra-criterion)
independently forces exactly four effective head labels,
with actual \(U\) of rank three and
\(F_5=U+wP_1,\ F_6=U+wP_2\).
In particular
\[
                 K=U+wP_3\subset F_7,\qquad \dim K=7
\]
is genuinely clock invariant: degree three
already separates the four effective head labels
modulo the invariant \(U\).
We do not assume \(K=F_7\).
The
[two-escape classification](../erk12-nineteen-minimal-sixth-two-escape-structure/README.md#1-exact-high-flags-no-local-annihilator-and-true-raw-core)
gives \(E_7=P_7(c)+K=\operatorname{Ann}(\ell P_3)\),
no nonzero localized row in \(W\), \(U\) pointwise
zero on \(\ell\)-active sites, and minimum true
\(L_1,\ldots,L_4\).

## 1. Active singletons and pairs; exactly twelve nonzero pools

At any numerical clock the \(\ell\)-active physical
sites have zero \(U\)-reads. There are therefore at most
two of them: their local \(E_6\) reads belong to the
span of the local \(1,w\) values, and a nonzero local
relation would give a prohibited member of \(W\).
There cannot be an active pair where the head is
ineffective, since there \(w\) is locally in \(U\)
and both reads would be the same zero \(w\)-read.
Thus active pairs use at most four labels.

As \(K\) is invariant and \(\ell K=0\), every individual
projection onto a **whole original numerical fibre**
is in \(K\) and killed by \(\ell\).
At an active singleton labelled \(x\), the single
nonzero \(\ell\)-read implies all \(K\)-reads there
are zero. At each active pair \(i,j\) its \(w\)-values
are unequal (otherwise the two active \(E_6\) reads
agree). Hence the projection of \(K_x\) onto those
two active coordinates is a line, not a multiple
of the constant pair. It is killed by the actual
\((\ell_i,\ell_j)\) row, so both coordinates of
a generator are nonzero. This retains any additional
quiet physical peers at the same clock.

There are at least seven active numerical labels
and at most four active pairs, so there is a
singleton nonzero \(\ell\)-pool. The original
\(\ell P_{10}\mathbf1=0\) moments then force at least
twelve **nonzero pooled labels**: on at most eleven,
the first that-many scalar powers would independently
kill every pool. It follows that the projection
of \(P_7(c)\) onto the active coordinates has rank eight.
The real active projection of \(K\) is the direct sum
of its pair lines just established, by \(C\)-invariance.
If \(e\) counts active pairs, its dimension is \(e\);
it meets the active polynomial image trivially because
polynomials have constant reads at each pair and no
pair line is constant.
If \(n\) counts **physical active coordinates**, the
exact active \(E_7\) rank is therefore
\[
                       n-4=8+e .
\]
The left side is the exact annihilator of the four
independent \(\ell\)-marks after active restriction.
Thus \(n=12+e\), there are exactly \(n-e=12\) distinct
active labels, and **each** has nonzero pooled \(\ell\)
by the already forced twelve nonzero pools.
In particular this includes the pooled read of every
active pair; no sign assumption on the two entries is
being made.

## 2. Every quiet axis is truly pure and the equal ratios are exact

The kernel of the actual active projection of \(K\)
has dimension \(7-e\). These are columns supported
only on the quiet coordinates, whose count is
\(19-n=7-e\). Equality of dimensions forces the
**entire quiet coordinate plane** to be contained
in \(K\subset F_7\). In particular the literal
coordinate of each quiet site is represented by
a genuine pure grade-seven column, scalar model zero.
Its original ordinary evaluation is \(b_i\), which
vanishes by actual order of that pure input.
This proves that each individual quiet weight is zero,
not just a clock pool. It also shows the physical origin
cannot be quiet, since every true pure vanishes there.

For an active pair at \(x\), choose a true \(K_x\)
column giving its nonzero pair line, by clock projection
inside invariant \(K\), without paying any long mark.
It is killed by \(\ell\) and by the ordinary \(b\)
because it is genuinely pure through grade seven.
Any other physical sites of its numerical fibre are quiet
and have both \(b_i=\ell_i=0\).
Thus the two actual rows on the active pair,
\((b_i,b_j)\) and \((\ell_i,\ell_j)\), kill the same
one-dimensional nonzero pair line and are proportional.
In particular \(b_i/\ell_i=b_j/\ell_j\), including
the possibility that both ordinary weights are zero.
The singleton ratios require no comparison.

## 3. The contradiction is on genuine reverse words only

At original width nineteen the terminal weight is nonzero
by the known real eighteen-stage exclusion. Every \(b\)-live
site is \(\ell\)-active, its active ratios are constant per
clock, and each of the twelve active clocks has nonzero
pooled \(\ell\). The true \(L_j\) are minimal through grade four.
Thus the
[exact reverse-state fold and four-cost terminal proof](../erk12-nineteen-minimal-sixth-two-escape-folded-reverse/README.md)
apply. The fold retains the earliest actual reverse
representative of each fibre, and every copied entry lies
at or after it, so all shrunk taps in the reverse state
operator are strict. At each step, the previous true word
is pointwise supported on the active sites and its normalized
values agree within each fibre. Thus all previous-state
copies are exact under the folded advance, including
interleaving pairs. Neither a primal stage deletion nor
an ordinary order condition on an invented reduced tableau
is used. The terminal word contradiction excludes this case.

[TwoHeadPoolBudget.lean](TwoHeadPoolBudget.lean)
checks the finite count, physical pair budget and true
grade arithmetic on stock Lean. The actual space and
word arguments are written.
