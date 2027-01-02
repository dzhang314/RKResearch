# Fully nonnegative RK tableaux require cubic-logarithmic width

The [shared-clock construction](SHARED-POSITIVE-DIAGONAL.md) has the
optimal stage-count scale: over any ordered field, the minimum number of
stages of an ordinary order-\(p\) tableau with \(A,\mathbf{b}\) entrywise
nonnegative is \(\Theta(p^3\log p)\).
This holds for ERK, DIRK and strict SDIRK, and the upper bound for strict
SDIRK still permits the previously displayed diagonals of size
\(\exp(-2p\log p+O(p))\). The lower bound uses only signs, not triangularity,
nor the size of a diagonal, nor an SSP hypothesis.

**Stronger Lean bound.** Take integers \(N\ge512\) and \(J\ge0\) with
\(6N\le p\) and \(8^J\le N\). The
[shared packing theorem](../../lean/RKCert/ReviewedNative/ClockPackingTheorem.lean)
gives at least
\[
 \bigl(2N+1-\lfloor N/2\rfloor\bigr)\,(J+1)\,
      \lfloor N/64\rfloor\,\bigl(\lfloor N/2\rfloor+1\bigr)
\]
stages. The proof is checked on Lean 4.34.1 and 4.36.0. It uses
the exact donor quadrature described below, algebraic orthogonal-polynomial
spacing, and one disjoint-lane count. Each successive left tap
serves as the next anchor, without taking a minimum over the support.
The last endpoint does not need to donate, so the budget covers
more layers and more taps per lane.

With \(N=\lfloor p/6\rfloor\) and \(J=\lfloor\log_8 N\rfloor\),
the lower bound has leading coefficient \(1/(18432\log 8)\) on
\(p^3\log p\), about 47.4 times the coefficient in the estimate
below. This only concerns fully nonnegative tableaux.

**Earlier lower bound.** Put \(n=\lfloor p/8\rfloor\). Over any ordered
field, if \(n\ge512\), every such tableau has at least
\[
 n\,\lfloor\log_{16}n\rfloor\,\lfloor n/20\rfloor
        (1+\lfloor n/64\rfloor)
\]
stages. This large-order estimate does not determine low-order minima.

For tableaux with some negative coefficients, see the
[signed-abscissa extension](FEW-SIGNED-CLOCKS.md). The same minimum width applies to tableaux whose paid tall-tree weights have [zero absolute path cancellation](TALL-CANCELLATION.md), even if there are negative entries outside their paid dependency paths.

### Exact quadrature at reachable stages

\(\mathbf{c}\coloneqq A\mathbf{1}\).
Let \(S_k\) be the support of \(\mathbf{b}^\top \! A^k\).
Every positive coefficient from a row in \(S_k\) reaches a stage in
\(S_{k+1}\). If \(i\in S_k\)
and \(c_i>0\), the normalized donor rule at \(i\) uses nodes
\(c_j/c_i\) and weights \(a_{ij}/c_i\). For each \(r\ge0\) it
integrates \(X^r\) on \([0,1]\) if \(2r+3+k\le p\):
the primitive defect \(A\mathbf{c}^{\odot r}-\mathbf{c}^{\odot(r+1)}/(r+1)\) has
zero exact-flow stage reference, and its componentwise square, prefixed
by \(\mathbf{b}^\top \! A^k\), is an order consequence of size \(2r+3+k\).
(Each term of the expanded square joins two roots of order \(r+2\)
by rooted sum, and each \(A\) adds one extension. The three tree
factorials differ only by the factors \((r+1)^2,r+1,1\), which
are canceled by the normalization of the two terms.)
Nonnegativity forces the defect to vanish on \(S_k\).
In particular all supports through \(2n+1\) have donor degree
at least \(2n-4\). They also have a positive clock, by the
tall-tree condition \(\mathbf{b}^\top \! A^k\mathbf{c}=1/(k+2)!\).

### Three-root localization

Any open interval in \((0,1)\) containing three nodes \(a<e<b\) of
the \(n\)-node [Gauss–Legendre rule](https://dlmf.nist.gov/3.5#v) must
contain a positive-weight node of **every** nonnegative quadrature exact through degree \(2n-4\).
Use \((X-a)(b-X)Q(X)^2\), where \(Q\) is the monic product over
the other \(n-3\) Gauss nodes. Its integral is strictly positive by
the Gauss rule (only the node \(e\) contributes), and it is
nonpositive off \((a,b)\), even at nodes outside \([0,1]\).
For an interval with rational endpoints the test is valid over every
ordered field: approximate \(a,b,Q\) by rationals, maintaining the two
linear roots inside the interval and the strictly positive integral.

Use \(X=(1-\cos\theta)/2\), and let \(L_n\) denote the Legendre
polynomial on \([-1,1]\). Then \(u=\sqrt{\sin\theta}\,L_n(\cos\theta)\)
satisfies \(u''+Vu=0\) on \((0,\pi)\) with
\[
 V=(n+1/2)^2+1/(4\sin^2\theta)>n^2
\]
by its differential equation. The latter follows since the operator
\(f\mapsto((1-t^2)f')'\) preserves degree and is symmetric under
uniform integration by parts, with leading coefficient multiplier
\(-n(n+1)\) on degree \(n\). Every open angular interval of length
\(h=\pi/n\) with endpoints in \((0,\pi)\) has a zero of \(u\).
Otherwise take \(u>0\) inside that interval, and take a positive
sine arch \(v\) of frequency \(n\) vanishing at its endpoints. Then
\((u'v-uv')'=(n^2-V)uv<0\), but the endpoint difference equals
\(n\) times the sum of the two nonnegative endpoint values of \(u\).
This gives three Gauss nodes in both
\(I_-=(0,64/n^2)\) and \(I_+=(1-64/n^2,1)\): use the three
angular bins between \(h\) and \(4h\), or their reflections, and
\(\sin^2(2h)\le4\pi^2/n^2<64/n^2\).
Any other \(X\)-interval of angular width greater than \(3h\)
also contains three nodes.

### Count disjoint clocks

Let \(M_k\) be the least positive clock on \(S_k\), and use every
\(0\le k<n\). From a row at \(M_k\), test \(I_-\) to see
\(M_{k+1}<64M_k/n^2\). From the same row, find one group center
\(y\) with \(aM_k<y<2aM_k\) for each
\(a=16^{-j}\), \(1\le j\le\lfloor\log_{16}n\rfloor\).
Indeed the angular width of \((a,2a)\) is at least
\(\sqrt{a/2}\ge1/\sqrt{2n}>3h\), since
\(d\theta/dX=1/\sqrt{X(1-X)}\) and \(n\ge512\).
Each center is in \(S_{k+1}\).

From a center \(y\), find seed clocks in each
\((a_i,a_i+8/n)y\), where \(a_i=1/4+10i/n\) and
\(0\le i<\lfloor n/20\rfloor\). These intervals are in
\([y/4,3y/4]\); their normalized angular width is at least \(16/n>3h\).
Each seed lies in \(S_{k+2}\). From each seed follow
\(\ell=\lfloor n/64\rfloor\) successive positive coefficients by testing
\(I_+\) in each row. The clock strictly decreases on every edge,
but the total drop is at most \(64\ell y/n^2\le y/n\).
The deepest endpoint lies in \(S_{k+2+\ell}\) with
\(k+2+\ell\le2n+1\), so all moments needed in this argument are paid.

The \(1+\ell\) clocks counted from seed \(i\) are all in
\((a_i-1/n,a_i+8/n)y\), disjoint for distinct seeds.
Every clock from the group centered at \(y\) is between \(y/8\) and
\(y\), hence in \((aM_k/8,2aM_k)\); these bands are disjoint for
successive powers of 16. Finally, \(a\ge1/n\) and \(n\ge512\)
put all these bands in \((M_{k+1},M_k)\), disjoint for distinct \(k\).
Thus every clock counted is distinct. Multiplying certifies the bound.

The [exact arithmetic check](check_cubic_log_floor.py) verifies the
rational interval counts for three example sizes. A separate [Lean lemma](../../lean/RKCert/ReviewedNative/TwoRootIntervalWitness.lean)
constructs a positive formal moment from two roots of an orthogonal
polynomial over an ordered field, without Gaussian weights. It was
checked on Lean 4.34.1 and 4.36.0. It does not certify the required root
spacing, the clock count, or the asymptotic result end to end.
