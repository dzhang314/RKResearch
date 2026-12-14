# Exact nonnegative ERK width for a diagonal source prefix

Matching a single prescribed rooted profile can cost much more stages than
the rank of its prescribed moments. For a diagonal source the exact cost has a simple
chronological criterion, even though only finitely many orders are
specified. This is an expressivity statement for nonnegative matrices
and output weights, not a classical order bound.

Over an ordered field let \(\alpha_1,\ldots,\alpha_m>0\) be distinct
and let \(\beta_1,\ldots,\beta_m>0\). The prescribed weight of a tree
\(t\) is
\[
                  f(t)=\sum_{a=1}^m \beta_a\alpha_a^{|t|-1}.
\]
These are the raw weights of a diagonal tableau. Fix
\(p\ge\max(2m+1,4)\) for the explicit clock test below. Put \(H=p-2\),
\(w_a=\beta_a\alpha_a^{p-2}\), and \(D=\sum_a w_a\alpha_a\).
For an ordering \(a_1,\ldots,a_m\) put
\[
 U(a_1,\ldots,a_m)=
        \sum_{j=1}^m w_{a_j}\max(\{0\}\cup
                                      \{\alpha_{a_k}:k<j\}).
\]
**The minimum nonnegative ERK width through order \(p\) is
\(1+mH\) if \(D\le\max U\), and \(2+mH\) otherwise.** It is the same
whether all rooted weights or only linear word weights are prescribed.
The complete tree–context matrix for the diagonal source has rank
\(m\), independent of \(p\).

## Necessary chronology

Let \(A\) be strictly lower triangular with nonnegative entries and
\(b\ge0\), and put \(c=A\mathbf1,\ C=\operatorname{diag}(c)\).
The bush moments through degree \(p-1\) are prescribed. The squared
node polynomial \(\prod_a(c-\alpha_a)^2\) is therefore annihilated by
\(b^T\). Nonnegativity forces every output-supported clock to be an
\(\alpha_a\); the first \(m\) moments and Vandermonde give aggregate
weight \(\beta_a\) at each \(\alpha_a\).

For \(0\le k\le p-4\) the paid word identity
\[
        b^T A^k(C^2A-2CAC+AC^2)\mathbf1=0
\]
holds because it is zero on the diagonal source. Expanding the last
edge gives a sum of nonnegative terms with factor
\(a_{ij}(c_i-c_j)^2\). Thus every edge up to distance \(p-3\) backwards
from a positive output site preserves the clock. Since a row with
clock \(\alpha_a>0\) has at least one positive tap, such a path can be
continued for all \(p-3\) edges. Strict chronology makes the path
visit \(H\) distinct stages of that clock. Different clocks use
disjoint stages, and the leading zero stage is outside all of them.

At equality \(s=1+mH\), these are all the stages, with exactly \(H\)
copies of each \(\alpha_a\), and just one origin. Only the last copy
can have positive output weight, since an earlier copy has too few
same-clock predecessors. Its weight is thus \(\beta_a\). In the
backward path no edge can skip a copy: it must still have enough
earlier same-clock stages to complete \(p-3\) edges. Hence every row
apart from the first copy in each group taps just the preceding
copy, with coefficient \(\alpha_a\).

Order the first copies chronologically. Their row sums are still
\(\alpha_{a_j}\), and every available donor has clock at most the
preceding maximum \(M_j\) in the definition of \(U\). Thus
\((Ac)_{\mathrm{first}(a_j)}\le \alpha_{a_j}M_j\).
The \(p\)-vertex tall tree has output
\(\sum_a \beta_a\alpha_a^{p-3}(Ac)_{\mathrm{first}(a)}=D\).
This forces \(D\le U(a_1,\ldots,a_m)\).

## Attainment

If the ordering passes, use the origin and \(H\) stages per clock.
Build the first copies in that order. At first copy \(a_j\), send
\(\rho\alpha_{a_j}\) of the row sum to a prior clock attaining \(M_j\)
and the remaining mass to the origin, with common \(\rho=D/U\).
If \(M_j=0\), send the full mass to the origin. Append the other
copies in chains with adjacent tap \(\alpha_a\), and read out the
last copy with weight \(\beta_a\). This fixes the tall weight since
\(\rho U=D\). Height counts edges on a longest root-to-leaf path. A first copy
agrees with its diagonal source on all trees of height at most one because its clock agrees. Each later
copy extends that height guarantee by one. Consequently at the
last copy every tree of height at most \(H\) agrees. Among trees
through order \(p\), only the \(p\)-vertex tall tree lies outside
that guarantee.

If the ordering cannot pass, add one shared stage at any
\(L\ge\max_a\alpha_a\) that taps only the origin, with coefficient
\(L\). To each first copy give coefficients \(\alpha_a^2/L\) into
the shared stage and \(\alpha_a-\alpha_a^2/L\) into the origin.
These are nonnegative and achieve \(c=\alpha_a,\ Ac=\alpha_a^2\).
So the same chains pay the tall tree as well. This attains the
other count, with \(L=\max_a\alpha_a\) allowed.

To compute \(\max U\) without enumerating permutations, move every
non-record clock to after the largest clock. This cannot
lower \(U\). Index the clocks increasingly, put \(\alpha_0=0\),
and minimize the loss from \(\alpha_m\sum_a w_a\) by the recurrence
\[
 \ell_0=0,\qquad
 \ell_i=\min_{0\le j<i}\bigl(\ell_j+w_i(\alpha_m-\alpha_j)\bigr).
\]
An increasing chain of record indices ending at \(m\) exactly
contributes this loss, so \(\max U=\alpha_m\sum_a w_a-\ell_m\).

For \(m=1\) the answer is \(p\). For \(m=2,p=5,\alpha=(1,2)\),
weights \((1,1/32)\) give \(D=3/2,\ \max U=2\) and width seven;
weights \((1,1)\) give \(D=17,\ \max U=8\) and width eight.
The weights can be normalized together without changing either
count. The earlier [bounded-height schedule](../rk-bounded-height-minimum/README.md) gives
\(1+m(p-1)\) for matching **all** trees of height at most \(p-1\);
that is a different data set and generally a larger width.

The complete context rank is at most \(m\) from the source
realization and at least \(m\) from the bush Vandermonde pairing.
Thus keeping the full signed context rank visible cannot by itself
make the nonnegative causal cost comparable to it. The proof
does not constrain signed explicit coefficients.

## Boundary order \(2m\)

The two-stage-count alternatives still hold as bounds when
\(p=2m\ge4\). In the necessity argument one can use the \(m\)-square
shifted bush Hankel matrix, whose entries have exponents
\(i+j+1\), \(0\le i,j<m\). It is nonsingular on the source nodes
by Vandermonde with weights \(\beta_a\alpha_a\); on any realizing
tableau it factors through only positive active clocks. Hence
there are at least \(m\), and the same-clock paths give the same
lower bound.

The exact criterion at this boundary is to test the preceding
ordering inequality on **some** positive \(m\)-node quadrature
for the shifted moments, allowing leftover nonnegative mass
at zero. More explicitly, let \(s_k=\sum_a\beta_a\alpha_a^k\).
Choose positive distinct nodes \(\xi_i\) and weights \(\eta_i>0\)
with \(\sum_i\eta_i\xi_i^j=s_{j+1}\), \(0\le j\le 2m-2\), and
\(\sum_i\eta_i/\xi_i\le s_0\). Apply the ordering criterion to
\((\xi_i,\eta_i/\xi_i)\). At lower width there are exactly \(m\)
positive clocks, so every realization gives such a rule. The
construction then works in reverse using the leftover weight at
the shared origin. The positive-node part has the same prescribed
clock moments of all positive degrees, and the origin contributes
only to consistency.

There is only one free scalar for these candidate rules. Their
monic node polynomial \(S\) is orthogonal to degrees at most \(m-2\)
under the shifted moments. Equivalently
\[
                  S(X)=\prod_a (X-\alpha_a)+\theta G_{m-1}(X)
\]
for the unique monic polynomial \(G_{m-1}\) of degree \(m-1\)
orthogonal to the same degrees. The relevant moment systems
are positive definite, by positivity on \(m\) distinct nodes.
For each \(\theta\) for which \(S\) splits into distinct positive
roots in the coefficient field, solve the first \(m\) moments
for \(\eta_i\). Division by \(S\) gives all remaining moments,
and evaluation on squared cardinal polynomials makes
\(\eta_i>0\). Retain only the candidates with nonnegative
origin weight.

For example, at \(p=4\), the source \(\alpha=(1,2),\ \beta=(1,1)\)
has moments \(2,3,5,9\). Its own clocks fail the ordering test
(\(D=9>4=\max U\)). But \(\xi=(3/2,3)\) with weights
\(16/9,1/9\) plus \(1/9\) at zero has the same moments and
\(D=9\le12=\max U\). Thus five stages suffice and are necessary.
Dropping the extra paid bush would genuinely change the test
if it were restricted to the original clocks.

### Over a real closed field the smaller width always suffices

Write \(S_0(X)=\prod_a(X-\alpha_a)\) and take
\(S=S_0-TG_{m-1}\), \(T>0\). At each \(\alpha_i\),
\(\beta_i\alpha_i G_{m-1}(\alpha_i)\) is a positive constant
times \(1/S_0'(\alpha_i)\): the latter vector annihilates
degrees below \(m-1\), and pairing with the monic
\(G_{m-1}\) shows that the constant is its positive squared norm.
The signs of \(S(\alpha_i)\) alternate and \(S(\alpha_m)<0\).
Hence there is a root in every gap and one beyond \(\alpha_m\).
These \(m\) roots exhaust the degree. The largest root \(\xi_m\)
can be made larger than any fixed bound by taking \(T\) large;
the coefficient of \(X^{m-1}\) shows their sum is
\(\sum_a\alpha_a+T\), while all other roots are bounded.

The candidate's origin weight is \(\sum_a\beta_a S(\alpha_a)/S(0)\):
evaluate the polynomial \(S(X)/S(0)\) on both quadratures.
This is nonnegative. Indeed shifted orthogonality against
\((G_{m-1}(X)-G_{m-1}(0))/X\) gives
\(G_{m-1}(0)\sum_a\beta_a G_{m-1}(\alpha_a)
=\sum_a\beta_a G_{m-1}(\alpha_a)^2>0\);
\(S(0)\) and \(G_{m-1}(0)\) have opposite signs.

Order \(\xi_m\) first. The other nodes are at least \(\alpha_1\),
and the shifted weight of \(\xi_m\) is at most \(s_2/\xi_m\).
Therefore
\[
 U\ \ge\ \xi_m\alpha_1^{p-3}(s_1-s_2/\xi_m).
\]
For sufficiently large \(T\) this exceeds the fixed target
\(D=s_{p-1}\). The lower width \(1+m(p-2)\) thus always suffices
at order \(2m\) over a real closed field.

The [exact replay](check_positive_diagonal_prefix.py) checks rational
realizations on both sides of the ordering criterion, the boundary
example, and the dynamic program against permutation enumeration.
This is a written proof, not a Lean certificate.
