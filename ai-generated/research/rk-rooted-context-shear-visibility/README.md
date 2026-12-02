# A rooted context detects the first elementary weight changed by a stage shear

Let \(A\) be lower triangular over a commutative ring, with output
row \(\mathbf{b}^T\). Suppose stages \(i<j\) have equal abscissae
and agree on all Butcher weight vectors of trees of grade at
most \(k\), where grade is the number of vertices minus one.
Let \(S\) agree with the identity except at row \(j\), which is
\(\alpha\mathbf{e}_i^T+\beta\mathbf{e}_j^T\), with \(\alpha+\beta=1\)
and \(\beta\) a unit. The tableau \(SAS^{-1},\mathbf{b}^TS^{-1}\)
has the same abscissae and diagonal as the original. In particular,
the change respects each of the ERK, DIRK, and strict SDIRK classes.

A **one-slot rooted context** is an expression obtained from a
slot by repeated extensions and rooted sums with ordinary trees.
Its cost is the increase in grade upon inserting a tree. Evaluate
it on a numerical vector using the original tableau to obtain a
linear map on stage vectors. Extension contributes one to the
cost, and rooted sum contributes the grade of its ordinary factor.
Set
\[
   D\coloneqq 2k+2. \tag{1}
\]

**Preservation.** If every context of cost at most \(r\), with
\(0\le r<D\), sends \(\mathbf{e}_j\) to a vector annihilated by
\(\mathbf{b}^T\), the shear preserves every elementary weight
through order \(D+r+1\).

**First change.** Over a field suppose \(\alpha\ne0\), a tree of
grade \(k+1\) separates the stages, and \(r<D\) is the least cost
of a context \(Q\) with \(\mathbf{b}^T Q(\mathbf{e}_j)\ne0\).
Then \(D+r+1\) is the first order at which an elementary weight
changes.

## Proof

Express the changed vectors in the original coordinates by
applying \(S^{-1}\). Extension still applies \(A\). At a rooted
sum, multiplication becomes
\[
 S^{-1}((S\mathbf{u})\odot(S\mathbf{v}))
 =\mathbf{u}\odot\mathbf{v}
  -\alpha(u_i-u_j)(v_i-v_j)\mathbf{e}_j.
\]
The first possible correction in a rooted expression has grade
at least \(D\): both unchanged factors must have grade at
least \(k+1\).

Choose a binary rooted-sum expression for a tree and expand using
this identity. In a term of grade less than \(2D\), two correction
sites cannot lie in disjoint branches: each such branch would
have grade at least \(D\). Hence a term containing a correction
has a unique outermost correction, a multiple of \(\mathbf{e}_j\).
The ordinary operations outside it constitute a context of cost
at most the total grade minus \(D\). Applying \(\mathbf{b}^T\)
kills every such term through grade \(D+r\). The remaining term
is the original elementary weight.

For sharpness, let \(t\) be a first separating tree. In a context
\(Q\) of least cost \(r\) with nonzero output, insert \(t\#t\).
Its central correction contributes
\[
 -\alpha\bigl(\boldsymbol{\mathrm{\Phi}}_t(A)_i
          -\boldsymbol{\mathrm{\Phi}}_t(A)_j\bigr)^2
          \,\mathbf{b}^T Q(\mathbf{e}_j).
\]
Any correction strictly outside the inserted rooted sum has an
outer context of cost less than \(r\), after omitting trivial
rooted sums with a leaf. Corrections inside either copy of \(t\)
are impossible, as are those in a disjoint branch. The displayed
change is therefore nonzero. The same argument works over a
ring whenever its displayed product is nonzero.

## Two consequences

1. At costs zero and one the tests reduce to \(b_j=0\) and
   \(\mathbf{b}^T\! A\mathbf{e}_j=0\), recovering the
   [order-\(2k+4\) shear](../erk-lagged-zero-score-same-clock-shear/README.md).
   At cost two the remaining tests are
   \(\mathbf{b}^T\! A^2\mathbf{e}_j\) and
   \(\mathbf{b}^T\! C A\mathbf{e}_j\). A factor multiplying
   \(\mathbf{e}_j\) immediately acts on it by a scalar.
   When \(\mathbf{b}^T\! A=\mathbf{b}^T(I-C)\) and
   \(\mathbf{b}^T\! A\mathbf{e}_j=0\), the two reads differ only
   by a sign. Thus for \(k\ge1\) the one additional vanishing
   \(\mathbf{b}^T\! C A\mathbf{e}_j=0\) suffices through order
   \(2k+5\).
2. Let \(\delta\) be the shortest number of strictly forward
   dependency edges from \(j\) to a stage with nonzero output
   weight. In any correction term, follow an outermost correction
   up to the root. Multiplication cannot enlarge support, even
   when a side factor contains a correction. Each application
   of \(A\) moves support along at most one strict edge.
   The output kills all correction terms below grade \(D+\delta\),
   proving preservation through order \(D+\delta\) without the
   \(r<D\) restriction. If no such path exists, all elementary
   weights are preserved. Paths can overestimate visibility
   because their contributions may cancel.

The rational replay enumerates every rooted tree through order
seven for a five-stage example. Stages 2 and 3 agree through
grade one, the two cost-zero/one tests vanish, and precisely one
elementary weight first changes at order seven. This illustrates
weight preservation, not the existence of an order-six formula.

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py | diff -u expected.txt -
```
