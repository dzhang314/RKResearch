# Global first-row obstruction for the internal-13 twelve-site scalar architecture

Let \(S=\mathbb Z[1/12!]\). Fix the nine distinct scalar base
nodes
\[
 Z=\{0,1,1/9,1/6,1/4,1/2,2/3,5/6,3/2\}.
\]
Consider twelve scalar nodes in total: \(Z\) plus three movable
proper head nodes, with all nodes and all weights in \(S\) and
scalar moments exact through degree eleven. There are **exactly
three** possible unordered head triples:
\[
 \{-1/2,1/3,-1/3\},\qquad
 \{-1/2,1/3,7/18\},\qquad
 \{-1/2,1/3,3/4\}.
\]
For none of them can the first chronological reverse head
satisfy the two pointwise low weighted equations with paid taps.
The conclusion covers all heights, signs, unpaid gap primes,
terminal weights, and permutations in this fixed scalar layout.
It is not a lower bound for unrestricted DIRK12, another
remainder, a thirteen-node scalar model, or other low equations.

## Nonzero guard and the gap budget

Modulo 13 the base has eight distinct labels, the sole collision
being \(1/9\) with \(5/6\). The canonical scalar weight family
is \(w(x)=s+\rho(x)\),
\(\rho(x)=\sum_{k=1}^{12}x^k/k\) over \(\mathbb F_{13}\).
The Vandermonde moment matrix has rank twelve; the constant
vector spans its nullspace, and the finite power sums verify
this particular solution. The values of \(\rho\), ordered
from 0 through 12, are
\((0,0,7,8,0,6,4,3,4,6,0,8,7)\).
Every exact scalar support including both anchors therefore
requires at least eleven labels. The three movable heads
use distinct labels from \(\{2,4,6,9,12\}\). The only equal
omitted pair is \(2,12\), forcing head labels \(4,6,9\) and
the actual terminal score \(6\bmod13\). The three individual
head scores are then \(6,10,12\bmod13\), respectively.
Thus the terminal score and **every** head score are nonzero
over \(\mathbb Q\); no bound below is inferred from a
divisibility by a zero score numerator.

If \(P=\prod_{z\in Z}(X-z)\), its three moments are
\((132,133,134)/10264320\). For heads \(a,b,c\), the numerator
of the Lagrange weight of \(a\), before division by the gap
product, is
\[
 E(b,c)=\int_0^1 P(X)(X-b)(X-c)\,dX
       =\frac{134-133(b+c)+132bc}{10264320}.
\]
It is nonzero by the preceding guard. Write \(a=n/d\) in
lowest terms, \(d>0\), and each fixed \(z_i=b_i/a_i\) with
\(a_i>0\) and primitive integer coefficients. The integer
primitive gap forms are \(\ell_i=a_i n-b_i d\).
Since \(d\) and each \(a_i\) are products of paid primes,
the unpaid part of \(\prod_i \ell_i\) must divide the
unpaid numerator of \(E(b,c)\). If \(H\) is the maximum
absolute numerator or denominator of all three heads, that
numerator is bounded by \(532H^2\), by clearing the two paid
head denominators and using the absolute coefficient sum.

## Exact global height estimate

Choose a head with \(\max(|n|,d)=H\).
For each paid prime \(p=2,3,5,7,11\), mark the index \(j_p\)
where \(v_p(\ell_{j_p})\) is largest. Primitivity implies that
for each unmarked index \(i\),
\[
 v_p(\ell_i)\le v_p(a_i b_{j_p}-b_i a_{j_p}).
\]
Indeed the two elimination combinations of \(\ell_i,\ell_{j_p}\)
are that integer determinant times \(n,d\), and one of \(n,d\)
is a \(p\)-unit. Thus for a given exceptional pattern the paid
part of each retained \(\ell_i\) is bounded by an explicitly
known product \(P_i\) of five prime powers. At least four
indices are retained. Discard the smallest of the normalized
absolute ratios \(|\ell_i|/(HP_i)\), and multiply the others.
If the resulting lower bound on directions is \(\alpha>0\)
and there are \(k\) ratios in the product, the unpaid gap
budget is at least \(\alpha H^k\). Hence
\(H^{k-2}\le532/\alpha\).

The positive exact infimum on directions is computed using
only rational breakpoints. On each normalized line segment
\(|n|\le d\) or \(|n|\ge d\), the normalized ratios are
absolute values of affine functions of the local slope.
They can change sign or order only at an endpoint, a gap
root, or a pairwise signed crossing. Between these events
the retained product has concave logarithm, so its minimum
is reached at an endpoint. At a gap root at most one factor
is zero and is discarded. Infinity is handled by the
limiting primitive slopes \(a_i/P_i\). The replay enumerates
all such patterns, including repeated exceptional indices,
using exact rational arithmetic.

There is a sharper split on the chosen maximal head's
denominator:
- If \(d>36\), it has a factor 5, 7, or 11, or \(v_2(d)>2\)
  or \(v_3(d)>2\). At that paid prime no exceptional index
  is needed: \(v_p(\ell_i)=v_p(a_i)\) for every \(i\),
  since \(n\) is a unit and \(v_p(d)>\max_i v_p(a_i)\).
  The five exact height caps for this unavailable prime,
  in order \(2,3,5,7,11\), are
  \(45059,109920,20409,24020,63437\).
- If \(d\le36\) and \(|n|<16d\), then \(H\le576\).
- If \(d\le36\) and \(|n|\ge16d\), use all five exception
  indices. For every retained form the normalized absolute
  ratio is at least its value on the positive ray \(n/d=16\):
  on the positive ray it is nondecreasing, and on the
  negative ray it is even larger than its infinity limit.
  Taking these exact directional products gives \(H\le173028\).

Thus no paid scalar triple lies outside \(H\le173028\).
This is a mathematically derived finite region, not an
empirical coefficient cutoff.

## Exhaustive finish and actual row failure

The integer sieve uses the compulsory residue labels, the
\(532H^2\) bound, and the three exact head-score divisibilities,
including the two incident head-to-head gaps in each.
The six unpaid gap budgets (three products against the
base, three head-to-head gaps) are pairwise coprime.
Indeed at any unpaid prime the moment triple for \(P\)
has unit Hankel minor, \(m_1^2-m_0m_2=1/10264320^2\).
There must be at least two distinct nonzero contributing labels
outside the base; two independent head collisions would
leave at most one. The only base collision prime is 13,
where all three heads are already distinct outside the base.
Thus none of these exact sieve guards can discard a valid lift.
The integral numerator sizes are at most \(532H^2<2^{44}\);
the compiled replay guards all potentially large products.

The fast integer replay and a separate Python sieve agree
on the three candidates. Independent rational cardinal
integration verifies all twelve scalar moments and all paid
coefficients for each. Their terminal scores are
\(69647/1478400,\ 278137/6098400,\ 17299/415800\)
in the displayed order.

At the first proper reverse row \(a\), the actual
lower triangular matrix \(\mathit K\) reads only the terminal
and \(a\) itself. With \(y=1-x\) and
\(\mathbf W_j=\mathbf w\odot\mathbf y^j\), the two
pointwise equations \(K\mathbf W_0=\mathbf W_1\) and
\(K\mathbf W_1=\mathbf W_2/2\) force the diagonal to be
\(y_a/2\) and the first off-diagonal tap to be
\(w_a(1-a)/(2w(1))\). All nine literal tap values are nonzero
rationals with unpaid denominators. This conclusion neither
uses any later reverse flag nor divides by an unknown
vanishing terminal score.

To replay, run the exact rational height script, compile and
run the small integer sieve, then give its output to the
scalar replay script. The latter can also run the independent
complete Python sieve directly. The core Lean file checks
the denominator obstructions of the nine final literal
taps on all four listed releases; the general height argument
and exhaustive sieve are separate exact mathematical proofs.

Minimal standalone replay from this directory:

```sh
python3 -B height-cap.py | diff -u height-cap-replay.txt -
c++ -std=c++17 -O3 sieve.cpp -o /tmp/dirk12-internal13-sieve
/tmp/dirk12-internal13-sieve > /tmp/dirk12-internal13-result.txt
diff -u sieve-replay.txt /tmp/dirk12-internal13-result.txt
python3 -B replay-scalar.py /tmp/dirk12-internal13-result.txt | diff -u scalar-replay.txt -
```
