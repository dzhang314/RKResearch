# How many trees certify exact order under every coefficient change?

**The next-grade defects must generate the unit ideal modulo the earlier
defects.** A single integer combination may certify this even when no pair
of individual trees does. Without a stage cap, every tree of the next grade
can be necessary.

## Criterion

Fix a tableau over a localization \(C=S^{-1}K\) of a commutative unital ring.
Include any required units, for example the coefficient denominator \(D\)
and \(p!\), in the localization. For an unordered rooted tree \(t\),
the normalized residual is
\[
r_t\coloneqq t!\,\mathbf b^\top\!\boldsymbol{\Phi}_t(A)-1.
\tag{1}
\]
Write \(J=(r_t:|t|\le p)\) and, for a set
\(W\) of grade-\(p+1\) trees, \(I_W=(r_t:t\in W)\). Assume \(J\ne C\).

A unital map \(f:C\to R\) to a nonzero commutative ring gives order at least
\(p\) precisely when \(f(J)=0\). Among these maps, at least one selected
defect survives **for every target** if and only if
\[
J+I_W=C.
\]
Indeed, the unit ideal cannot map to zero. Conversely, the quotient by a
proper sum is a nonzero target in which every selected defect vanishes.
With the full next grade this characterizes universal exact order \(p\).
For one fixed target, a nonzero image of the full defect ideal suffices;
its image need not generate the unit ideal.

Equivalently, the ideal of cleared earlier and selected residuals in
\(K\) must meet \(S\): if \(x/s=1\) for \(x\) in that ideal, then
\(wx=ws\in S\) for some \(w\in S\). The converse is immediate.
For \(C=\mathbb Z[1/M]\), \(M>0\), and order \(p\) already established,
let \(u_t=D^{p+1}r_t\in\mathbb Z\) for a common denominator \(D\) invertible
in \(C\). A given list, including a given pair, works exactly when
\[
\gcd_{t\in W}(u_t)\mid M^N
\quad\Longleftrightarrow\quad
\sum_{t\in W} a_t u_t=M^N
\quad\text{for some }N\ge0,\ a_t\in\mathbb Z.
\]
Thus remove the prime factors of \(M\) from the positive gcd and test
whether 1 remains. An all-zero list fails. This is saturation by the
allowed units, not cancellation in the target.

The [Lean theorem](../../lean/audit/shared-algebra/README.md) checks this
criterion and its specialization to selected tree defects.

## Two small explicit examples

Rows below list only the entries strictly below the diagonal. The
[exact replay](check_exact_order_witnesses.py) evaluates all unordered rooted trees through
the next grade by recursion using Python `Fraction`. Run `python3 check_exact_order_witnesses.py`.
These examples are arithmetic checks, not Lean certificates.

* **Two witnesses.** Over \(\mathbb Z[1/2]\), take rows
  \(()\), \((1)\), \((0,2)\) and \(b=(1,-1/2,1/2)\).
  The order-two conditions hold. The grade-three bush and chain defects
  are \(7/2\) and \(5\). They vanish individually modulo 7 and 5,
  respectively, but together generate the unit ideal.
* **Three witnesses.** Over \(\mathbb Z[1/6]\), take rows
  \(()\), \((1)\), \((-37/18,1/18)\), \((-302/243,545/243,1)\) and
  \(b=(25/12,-14/9,-5/18,3/4)\). The order-three conditions hold.
  The grade-four defects in order (bush, leaf plus two-vertex chain,
  unary over the grade-three bush, chain) are
  \[
  (B,M,P,T)=(77/3,\ 175/81,\ 55,\ 0).
  \]
  The pairs \(BM,BP,MP\) vanish together modulo \(7,11,5\), respectively.
  Pairs with \(T\) vanish wherever their other member vanishes.
  But \(\gcd(77,175,55)=1\), so exactly three trees are necessary.

## Sharpness at every order

Let \(n=p+1\), \(p\ge1\), and choose any \(k\) distinct unordered rooted
trees of grade \(n\), \(1\le k\le\#\{t:|t|=n\}\).
There is an ERK tableau over \(\mathbb Z[1/p!]\) for which all \(k\) chosen
trees are indispensable and together suffice.

Use the [integer tree-profile library](../rk-integer-tree-profile-library-correction/README.md#1-a-library-with-exactly-one-stage-per-tree)
through grade \(n\). It uses a fixed explicit matrix and makes its
elementary weights independently prescribable over any ring inverting
\((n-1)!\). In particular, this step does not require \(n\) to be a unit.

Set \(d_i=1+n!\prod_{j<i}d_j\) and \(L=\prod_{i=1}^k d_i\).
Prescribe zero defects through \(p\), then \(-L/d_i\) for chosen tree \(i\)
and \(-L\) for every other grade-\(n\) tree. All \(d_i\equiv1\bmod n\),
so at grade \(n\) the factor \(n\) in \(t!\) divides \(1+r_t\).
All other subtree orders are units.
The library therefore realizes the prescribed weights \((1+r_t)/t!\),
even for prime \(n\). The chosen defects have gcd 1 by pairwise coprimality
of the \(d_i\). Omitting tree \(i\) leaves every retained defect zero
modulo any prime dividing \(d_i\); each such prime exceeds \(n\).
The same argument works for strict SDIRK using the library with a
[prescribed diagonal of one](../rk-integer-tree-profile-library-correction/README.md#2-a-prescribed-common-diagonal-gives-the-same-determinant).
