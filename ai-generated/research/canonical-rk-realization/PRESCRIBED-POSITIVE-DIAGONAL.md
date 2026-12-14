# How small a nonnegative SDIRK diagonal must be at high order

If all entries of \(A\) and \(b\) are nonnegative, a prescribed
positive common diagonal cannot give high exact-flow order unless it
is very small. The maximum permissible diagonal decays like
\(p^{-2p}\) on the logarithmic scale. This restriction is independent
of the number of stages and does not apply to signed tableaux.

For \(p\ge5\), let \(\Gamma_p\) be the supremum over all positive
common diagonals of real nonnegative strict SDIRK tableaux of ordinary
order at least \(p\), with arbitrarily many finite stages. The same
bounds below apply if order must be exactly \(p\). Write
\(\lambda_n\) for the smallest zero of the shifted degree-\(n\)
Legendre polynomial on \((0,1)\), and put
\[
 n=\lfloor p/2\rfloor,\qquad
 a=\frac{1}{2(n+1)(n+2)}.
\]
Then
\[
 \boxed{\displaystyle
 \frac{a^{p-1}}{(n+1)^2}\ \le\ \Gamma_p\ \le\
 \lambda_{\lfloor p/2\rfloor}
                  \prod_{j=4}^{p-1}\lambda_{\lfloor j/4\rfloor}.}
\]
The upper bound holds over every ordered field (in its real closure).
The lower construction works over every real closed field, for
**every** positive \(\gamma\) no larger than its displayed bound.
Consequently
\[
 \log\Gamma_p=-2p\log p+O(p).
\]
In particular as a fixed prescribed \(\gamma>0\) tends to zero over
the reals, its maximum attainable order is asymptotic to
\(\log(1/\gamma)/(2\log\log(1/\gamma))\). This sharp leading scale
replaces the earlier [one-layer bound](../rk-nonnegative-sparse-row-bounds/README.md#6-a-stronger-common-diagonal-restriction-with-all-coefficients-nonnegative-and-the-sharp-one-predecessor-case)
\(\gamma<1/(3(2\lfloor(p-2)/2\rfloor+2))\); neither claim requires
nonnegative Shu–Osher coefficients.

## Each additional paid layer lowers the clock floor

Let \(c=A\mathbf1\) and \(M_k\) be the minimum clock on the support
of \(b^T A^k\), for \(0\le k\le p-4\). These rows are nonnegative and
their supports are nonempty by the paid tall moments. Every clock is
at least the common diagonal \(\gamma>0\). Whenever a stage is in
the \(k\)-th support, each donor with positive tap belongs to the
\((k+1)\)-st support, including the stage itself via its diagonal.

At a stage \(i\) in the \(k\)-th support, its normalized donor rule
has nodes \(c_j/c_i\) and weights \(a_{ij}/c_i\). It integrates
degrees \(0,\ldots,d-1\) exactly on \([0,1]\), with
\(d=\lfloor(p-1-k)/2\rfloor\). Indeed, for **each** \(1\le r\le d\)
the primitive defect \(q_r=r A c^{\odot(r-1)}-c^{\odot r}\)
has zero reference column. Squaring by root join and adding \(k\)
unary roots gives \(b^T A^k(q_r\odot q_r)=0\), paid since
\(2r+k\le p-1\). Nonnegativity forces \(q_r=0\) at that stage,
giving its \(r-1\)-st moment.

Any nonnegative quadrature exact through degree \(2l-1\) has
minimum node at most \(\lambda_l\). In fact, for \(G_l\) the shifted
Legendre polynomial, test
\((X-L)(G_l(X)/(X-\lambda_l))^2\) at a claimed lower node bound \(L\).
Its exact integral is
\((\lambda_l-L)\int_0^1(G_l(X)/(X-\lambda_l))^2\,dX\)
by orthogonality, and is nonnegative. Apply this to the least clock
in the \(k\)-th support. For \(k\le p-5\) it gives
\[
  M_{k+1}\le
            \lambda_{\lfloor(p-1-k)/4\rfloor} M_k .
\]
Apply it also to the output quadrature to get
\(M_0\le\lambda_{\lfloor p/2\rfloor}\); at the other end
\(M_{p-4}\ge\gamma\). Multiplying yields the stated upper bound.

For an elementary estimate on this product, normalize \(G_l(0)=1\).
Its coefficient of \(X^j\) is
\((-1)^j\binom lj\binom{l+j}{j}\).
At \(x=2/(l(l+1))\) the linear term is \(-2\), the quadratic
term is \(1-2/(l(l+1))\) (zero when \(l=1\)), and the remaining
terms form a decreasing alternating tail starting negative.
Indeed the next magnitude ratio is at most \(2/(j+1)^2\).
Thus \(G_l(x)<0\) and \(\lambda_l<2/(l(l+1))\). Taking logs of
the product and summing \(\log\lfloor j/4\rfloor
=\log j+O(1)\) gives the upper logarithmic scale.

## A fixed positive diagonal attaining the leading scale

Use the \(n\)-node Gauss rule and the right Radau rule with \(n\)
interior nodes and the endpoint \(1\), both for uniform integration.
They are exact through \(2n-1\) and \(2n\), respectively. The Radau
endpoint has weight \(1/(n+1)^2\). All their interior nodes are
at least \(a\): the Gauss and right Radau interior polynomials
normalized at zero have coefficients
\((-1)^j\binom nj\binom{n+j}{j}\) and
\((-1)^j\binom nj\binom{n+j+1}{j}\), respectively.
For \(0\le X\le a\) the first subtractive term has size at most
\(1/2\); subsequent terms decrease in absolute value because the
next-term ratio is at most \(n(n+2)X/(j+1)^2\).
Thus neither polynomial vanishes there.

At any desired positive clock \(x\) and positive grade budget
\(g\le p-1\), mix the two rules to give endpoint mass
\(\gamma/x\), provided this is at most \(1/(n+1)^2\).
Use diagonal \(\gamma\) for that endpoint, and coefficient \(xw\)
into a new predecessor at clock \(x\xi\) for each strict node
\(\xi\) of mass \(w\). Those predecessor stages need budget \(g-1\).
At budget zero only the leaf is required; use a pure diagonal
\(\gamma\) stage instead, regardless of its unused target clock.
Construct the strictly earlier predecessors first.

The row sum at positive budget is \(x\), including when budget-zero
children have actual clock \(\gamma\) instead of their target.
Every tree of grade at most \(g\) has the exact stage monomial
\(x^{|t|-1}/F_t\), \(F_t=t!/|t|\). Induct on the budget for the
strict predecessors and on the tree size for the self contribution.
For a root child \(u\), predecessor values are
\((x\xi)^{|u|-1}/F_u\); the diagonal uses the smaller child at the
same stage, with value \(x^{|u|-1}/F_u\), precisely the endpoint
sample. The rule integrates the child monomial, whose degree is
\(|u|-1\le p-2\). Hence its rooted extension contributes
\(x^{|u|}/u!\), and multiplying all child factors proves the claim.

For the output choose Gauss if \(p=2n\) and right Radau if \(p=2n+1\).
Their nodes are at least \(a\). At any positive-budget stage the
longest possible recursion from its output uses \(p-2\) strict
edges, so \(x\ge a^{p-1}\); the claimed bound on \(\gamma\) makes
every mixture nonnegative. At the root the budget is \(p-1\),
so every paid tree is integrated exactly. The first unpaid bush
fails: the monic node polynomial squared in the Gauss case,
or the interior node polynomial squared times \(X-1\) in the
Radau case, vanishes on the output mesh but has nonzero integral
and degree exactly \(p\). All coefficients and output weights are
nonnegative. Taking logs of \(a^{p-1}/(n+1)^2\) proves the matching
lower scale.

For completeness, the shifted interior rules follow from
\((1-X)^\epsilon R_{n,\epsilon}(X)
=(1/n!)D^n[X^n(1-X)^{n+\epsilon}]\), \(\epsilon=0,1\).
This gives orthogonality and the stated expansions; positivity
makes the roots simple and interior, and polynomial division
proves quadrature exactness. Squared cardinals give positive
weights; for Gauss their degree \(2n-2\), and for right Radau
\(2n\), are paid. In the latter case \(R_{n,1}(1)=(-1)^n(n+1)\)
and \(\int_0^1 R_{n,1}=(-1)^n/(n+1)\), by integrating the
Rodrigues formula \(n\) times by parts against \((1-X)^{-1}\).
The boundary terms vanish because the differentiated numerator
still has higher-order zeros at the endpoints. The cardinal for
the endpoint therefore has the weight asserted above.

## The same layers force a quadratic stage count

The paid donor-quadrature argument above also applies with arbitrary
nonnegative \(A,b\), without triangularity, row sparsity, or a common
diagonal. For \(p\ge2\) it gives
\[
 s\ \ge\ \lfloor p/2\rfloor+\sum_{j=4}^{p-3}\lfloor j/4\rfloor.
\]
An ERK needs one more stage for its zero origin. If all clocks are
positive, the sum improves to \(\sum_{j=4}^{p-1}\lfloor j/4\rfloor\).
At order 20 these bounds are 42, 43, and 50, respectively.
These are ordinary rooted-order bounds for fully nonnegative tableaux,
not bounds for signed methods, for which this proof does not apply.

Take \(M_k^+\) to be the least **positive** clock in the support of
\(b^TA^k\). It exists at every used depth since
\(b^TA^kc=1/(k+2)!\). At the row realizing \(M_k^+\), the preceding
proof gives a nonnegative donor rule on normalized nodes
\(x_j=c_j/M_k^+\), exact through degree \(d-1\),
\(d=\lfloor(p-1-k)/2\rfloor\). If its \(r\) distinct interior
nodes were too few, the test
\[
                  X(1-X)\prod_{0<x_j<1}(X-x_j)^2
\]
would be paid: its degree is \(2+2r\). It is nonpositive on every
donor node but has positive integral. Therefore the rule needs
at least \(\lfloor(d-1)/2\rfloor\) distinct interior nodes.
If there is no zero clock anywhere, omit the first factor \(X\);
the same test gives at least \(\lfloor d/2\rfloor\).

An interior donor has positive clock strictly below \(M_k^+\).
Since it is available in the next support, all these clocks lie
in \([M_{k+1}^+,M_k^+)\). Each counted layer has at least one such
node, so those intervals are disjoint. Separately the output has
at least \(\lfloor p/2\rfloor\) distinct positive clocks by the
nonsingular shifted bush Hankel matrix in degrees \(i+j+1\).
They lie at or above \(M_0^+\), outside the layer intervals.
An explicit origin is outside all these positive-clock counts.

This gives the leading lower coefficient \(1/8\) at scale \(p^2\),
independent of the [bounded-row-sparsity positivity bounds](../rk-nonnegative-sparse-row-bounds/README.md).

## Exact checks

The sufficient and necessary bounds below are rounded outward.
The necessary values use exact rational isolation of the first
Legendre root, not approximate stage solves. At order five the
earlier \(1/12\) necessary bound is still stronger.

| \(p\) | Sufficient \(\gamma\) through this value | Necessary upper bound |
|---:|---:|---:|
| 6 | \(6.103\cdot10^{-10}\) | \(2.818\cdot10^{-2}\) |
| 8 | \(1.428\cdot10^{-14}\) | \(4.340\cdot10^{-3}\) |
| 10 | \(1.334\cdot10^{-19}\) | \(1.310\cdot10^{-4}\) |
| 12 | \(5.866\cdot10^{-25}\) | \(4.209\cdot10^{-6}\) |
| 16 | \(1.829\cdot10^{-36}\) | \(3.993\cdot10^{-10}\) |
| 20 | \(8.067\cdot10^{-49}\) | \(6.098\cdot10^{-15}\) |

The [exact replay](check_positive_diagonal_bounds.py) checks the Rodrigues identities,
first-root isolations, quadrature degrees, and endpoint weights
for Gauss and right Radau through \(n=32\), and 825 rooted
outputs in the polynomial model with both exact local rules
through order nine. The proof supplies the actual recursive
tableau construction; those checks do not enumerate its stages.

The [literal tableau replay](check_positive_diagonal_tableau.py) builds
a 256-stage nonnegative strict SDIRK of exact order five over
\(\mathbb Q(\sqrt2,\sqrt3)\), at the stated sufficient diagonal. It
checks all 17 paid tree weights, signs and strict chronology, and the
nonzero first unpaid bush residual \(1/600\).
