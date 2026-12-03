# One numerical first-seed label is impossible at eighth pure rank nine

Let \(K\) have characteristic zero and let an original
strictly explicit 25-stage Runge–Kutta tableau have ordinary
rooted order sixteen. Write \(F_j,E_j\) in rooted grade
(size minus one), \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\),
and \(s=Nb-yb\). Assume \(f_8=9\), and \(s\ne0\).
Then the nonzero physical entries of \(s\) cannot have
only one numerical label \(y_i\). Neither literalness of
the original terminal nor a bound on the physical number
of first-seed sites is assumed.

Here is the coverage on the original tableau:

1. If \(Ns=0\), the
   [stationary one-label proof](../erk16-width25-eighth-nine-stationary-single-first-seed/README.md)
   applies. Its all-paid arguments distinguish a true
   order-sixteen crop from the order-fifteen stationary
   quotient with exact shifted reverse seeds.
2. If \(Ns\ne0\) and the label is reflected zero,
   the [zero-clock ingress](../erk16-width25-eighth-nine-zero-clock-first-seed-ingress/README.md)
   excludes invariant rank two and earns the original
   literal terminal and the ordinary quadratic band
   with the extra physical \(s\)-read.
   The [literal zero-clock exit](../erk16-width25-eighth-nine-zero-clock-first-seed-literal-exit/README.md)
   now applies. It does not assume that the first
   seed is zero.
3. If the label is reflected nonzero, the
   [exact weight-shift ingress](../erk16-width25-eighth-nine-nonzero-clock-first-seed-shift/README.md)
   excludes invariant rank two. At invariant rank
   one with a literal original terminal, use the
   [shifted literal comparison](../erk16-width25-eighth-nine-shifted-literal-band-exit/README.md);
   it uses the literal terminal and exact shifted
   products but not ordinary order sixteen of the
   shifted output.
4. At invariant rank one with a nonliteral original
   terminal, the same weight shift produces a strict
   width-24 **prefix of order fifteen**, with a
   true quadratic band. The
   [actual prefix fit proof](../erk16-width25-eighth-nine-shifted-nonliteral-prefix-fits/README.md)
   earns rank one or two. The
   [prefix rank-two exit](../erk16-width25-eighth-nine-shifted-nonliteral-rank-two-exit/README.md)
   and [characteristic-zero prefix rank-one exit](../erk16-width25-eighth-nine-shifted-nonliteral-rank-one-complete/README.md)
   use the genuine shifted stopped laws rather than
   assuming that prefix has ordinary order sixteen.

In characteristic \(103\) the same coverage leaves only
the last prefix rank-one cell with four distinct unweighted
contrasts including the original live offseed origin, and
physical seed/blind counts \((16,4)\) or \((15,5)\),
as identified in the rank-one proof. This document makes
no claim about a subsequent scalar transfer to that
characteristic or about the other paid primes.

For **real coefficients**, the
[backward census](../erk16-width25-eighth-nine-backward-census/README.md)
already excludes three through seven numerical first-seed
labels at \(f_8=9\); the
[full first-seed band exclusion](../erk16-width25-eighth-nine-first-seed-ordered-complete/README.md)
excludes eight or more over ordered fields. Thus at
\(f_8=9\), if \(s\ne0\), any real width-25 survivor
must have exactly **two** distinct numerical first-seed
labels. This does not exclude a zero first seed or
give any new stage-count bound.
