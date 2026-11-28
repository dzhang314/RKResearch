# Only three paid prefixes in the regular two-copy DIRK12 chart

Over \(R=\mathbb Z[1/12!]\), the regular rank-three old
Lagrange chart of the eleven-scalar-site, two-copy DIRK12
construction has just three possible paid old prefixes
(up to exchanging its two independent mini rows). All are
reflected. This is an exact classification of a **necessary
old ingredient** of this architecture, not a lower bound
against arbitrary eighteen-stage DIRK methods. Whether a
complete universal width-18 tableau can use one of the three
remaining prefixes is not determined here.

## Physical chart

There are ten old rows. Normalize the first genuine mini
clock to one, using actual nonzero clock \(g\). In normalized
units the clocks and their literal causal interpolatory
stencils are
\[
(0,a/4,a/2,a,d,1,t,s,Z,U),\qquad d=(3-5a)/(5-10a);
\]
\[
\varnothing,\ (0,1),\ (0,1,2),\ (0,2,3),\
 (0,2,3,4),\ (0,3,4,5),\ (0,3,4,5,6),\
 (0,3,4,5,7),\ (0,5,6,7,8),\ (0,5,6,7,8,9).
\]
Each literal row is its cardinal primitive to its clock.
Every distinctness guard of these supports holds over
\(\mathbb Q\). The six decoder ports are old indices
\(0,5,6,7,8,9\); the two whole copies have actual clocks
\(gZ,gU\) and are pure through tree size seven. The size-seven
residual space of these decoder ports has dimension three.

The first six old rows are exactly the *specified* old stem;
the proof does not rule out changed supports. The literal
mini-rank determinant and the penultimate extra primitive
are the ones in the
[asymmetric opening](../dirk12-asymmetric-old-mini-ports/README.md),
without setting \(Z=2t\) or \(s=2t-1\). The determinant is
necessary because the two earlier size-six donor errors
give both true tap columns (their donor minor is independent
of \(t,s\)), and the size-seven star provides an independent
old residual which vanishes at all mini clocks. Thus the
three actual size-seven mini columns have rank at most two.
Set \(\sigma=t+s\), \(q=ts\). The two identities are
\[
 \sigma=(5a^2-3a)/(2a-1),\qquad
 2Z^3-3(\sigma+1)Z^2+5(\sigma+q)Z-10q=0.             \tag{1}
\]
The row at \(Z\) consequently integrates every scalar
polynomial through degree five, even though its base stencil
has only five nodes. The last row at \(U\) has degree-five
integration by its six-node definition.

There are additionally two anchored scalar clocks \(0,1\),
six proper body clocks including the two copies \(gZ,gU\), and
three proper head clocks. The actual scalar weights are paid
in \(R\) and exact through degree eleven. The six body
coordinates carry a paid signed cubic-offset vector
\(\boldsymbol\Delta\); after multiplying each component by
its actual clock \(x\), the weights \(x\Delta_x\) are exact
through degree seven for \(-X(1-X)^3/6\). These are the
scalar obligations of the regular two-copy construction,
not claimed necessary of every DIRK method. No lower or
upper sign constraint on the coefficients is imposed.

## Two zero copies cannot occur modulo any prime above 12

Work in \(\mathbb F_p\), \(p>12\). Let \(Y=1-X\).
Combining weights at identical residue labels is permitted.
If both copy clocks vanish, they contribute zero to the
weighted offsets \(x\Delta_x\), and there are at most four
remaining active labels. The Hankel matrix of the moments
\(\mu_j=I(X^{j+1}Y^3)\), \(0\le j\le7\), has
\[
 \det(\mu_{i+j})_{0\le i,j<4}=1/49289264640000.
\]
It is nonsingular in this characteristic; the denominator
has no prime factors above 12. Since a \(k\)-label rule
has moment rank at most \(k\), there must be exactly four
distinct nonzero labels. Their monic nodal polynomial is
the unique monic degree-four polynomial orthogonal to
degree at most three for this weight. It is
\[
 B(X)=(99X^4-165X^3+90X^2-18X+1)/99 .
\]
The explicit identities \(B(0)=1/99,B(1)=7/99\) show that
these four labels avoid both anchors.

Let \(H\) be the monic cubic of three distinct head
labels outside the four body labels and the anchors,
enlarging the set of actual additional scalar labels with
dummy zero-weight labels if necessary. There are enough
unused labels in \(\mathbb F_p\). Regardless of physical
head collisions, \(XYBH\) vanishes at every reduced scalar
site, and so does \(XY^2BH\). These polynomials have degrees
nine and ten. Scalar exactness demands that both their
integrals vanish. Write \(H=Y^2 L+uY+v\) with \(\deg L=1\).
The offset orthogonality removes the \(Y^2 L\) terms from
both integrals. What remains is
\[
 uI(XBY^2)+vI(XBY)=0,\qquad
 uI(XBY^3)+vI(XBY^2)=0 .
\]
Here \(I(XBY^3)=0\) and \(I(XBY^2)=1/83160\) is a unit
at every such prime. Thus \(v=0\) (indeed \(u=0\) also),
contrary to \(H(1)\ne0\). No splitting hypothesis on the
quartic, or distinctness hypothesis on physical scalar
residues, was needed.

An actual paid last old row also has the following effect:
if the five earlier decoder clocks \(0,g,gt,gs,gZ\) all
vanish modulo \(p\), then \(gU=0\) modulo \(p\). In fact
if \(w\) is its diagonal and \(u=gU\), the actual monomial
one and two equations are \(2wu=u^2\) and \(3wu^2=u^3\).
Their difference after multiplying by \(3u\) and \(2\)
gives \(u^3=0\). Hence collapse of all earlier old ports
would cause the impossible two-copy collapse.

## No outside prime can be absorbed just by scaling the old bank

Let \(\nu=v_p\), \(p>12\). A pole means negative valuation
in the *raw normalization* above (physical matrix and
clocks have the common scale \(g\)). We show the early
normalized clocks have no poles, without assuming either
\(g\) or the copy clock \(gZ\) a unit.

Put \(M=\max(0,-\nu(t),-\nu(s))\). By (1),
\(\nu(Z)\ge -M\): if the pole of \(Z\) were larger, the
leading cubic term would have strictly smaller valuation
than every other term, since
\(\nu(\sigma)\ge -M,\ \nu(q)\ge -2M\).
If \(a,d\) have no poles but \(M>0\), choose a mini
clock \(v\) of pole order \(M\). The literal tap to the
origin is
\[
 \frac{\int_0^v(X-a)(X-d)(X-1)(X-v)\,dX}
 {(-a)(-d)(-1)(-v)}.
\]
After changing \(X=vW\), its numerator has valuation exactly
\(-5M\): the divided integral reduces to
\(I(W^3(W-1))=-1/20\), a unit. The denominator has valuation
at least \(-M\). Thus a paid scale \(g\) must have valuation
at least \(4M>M\), collapsing all five earlier decoder
clocks. This is impossible.

If instead a lower donor has a pole, exactly one of \(a,d\)
has positive pole order, say \(e\), and denote it \(b\).
The other donor reduces to \(1/2\). This follows immediately
from the formula for \(d\) if \(a\) has a pole, or by taking
\(2a-1\) of positive valuation when \(a\) is integral.
Moreover \(\sigma/b\equiv5/2\), and \(M\ge e\).
At a largest-pole mini clock \(v\), its tap to the finite
lower donor has numerator
\(\int_0^v X(X-b)(X-1)(X-v)\,dX\).
After removing \(v^5\), the reduction is
\[
 I(W^2(W-b/v)(W-1))=-1/20+(b/v)/12 .
\]
If \(M>e\) this is nonzero. If \(M=e\), it can vanish only
for the leading ratio \(b/v=3/5\). If only one mini clock
has the largest pole its ratio is \(2/5\), so it is safe.
If both have this pole, both leading reads cannot vanish:
that would give \(\sigma/b=10/3\) instead of \(5/2\), whose
difference is a unit. Thus a literal tap has numerator
valuation \(-5M\) and denominator valuation \(-e-M\), so
its pole is \(4M-e>M\). Paying it again collapses all
earlier decoder clocks. This contradiction covers the
cancellation case as well.

Therefore \(a,d,t,s,Z\) are \(p\)-integral for each \(p>12\).
The physical clock \(g\) is paid (it is an actual row sum).
If it has positive valuation all five earlier decoder
clocks collapse, also impossible. It follows that \(g\)
is a unit of \(R\), and that **all raw normalized old
coefficients and clocks are themselves paid in \(R\)**.
This is the step that forbids a hidden pole-clearing scale
or a seed that merely pays any finite selection of primes.

## An exact finite set of lower donors

The true four-donor row at raw clock 1 has tap
\[
 A_{53}=\frac{2d-1}{12a(a-d)(a-1)}
       =-\frac{1}{12a(a-1)(10a^2-10a+3)}
\]
and the analogous tap at \(d\). Thus \(a,a-1,d,d-1\)
and \(10a^2-10a+3\) are units of \(R\); otherwise the
literal numerator \(-1\) leaves an unpaid prime.
Since no outside prime divides \(2a-1\) (a pole of \(d\)),
for reduced \(a=m/n\), \(n>0\), the seven homogeneous
forms
\[
 n,\ m,\ m-n,\ 2m-n,\ 5m-2n,\ 5m-3n,\
 10m^2-10mn+3n^2
\]
are supported only on \(2,3,5,7,11\). In particular
\(\sigma,\sigma-2\) are units by (1).

The complete primitive projective checks modulo \(4,9,25,49,11\)
show that at each of the five small primes at most one of
these forms can lie above exponents \(1,1,1,1,0\),
respectively. For each power \(p^k\), normalize one of
\(m,n\) to 1 via a unit, enumerating \((r,1)\) and
\((1,pr)\); homogeneous divisibility is unchanged.
The core Lean receipt checks these finite cutoffs, also with
the extra quadratic used in the separate tangent scout.
Thus at least two of the seven original forms are signed
divisors of 210. At most one is quadratic, so one form is
linear; their solutions are determined by two linear
equations, or a linear equation and an exact quadratic
integer discriminant check. There are 1,001 primitive
rational solutions of these finite pair tests, and 24
passing all seven original unit tests. The full list and
the resulting 12 values of \(\sigma\) are in
\(\mathtt{old\mbox{-}a\mbox{-}candidates.json}\).
This is a complete reduction, not a height-limited test.

## Outside prime bounds for the literal penultimate and mini clocks

Solving (1) for \(q\) gives
\[
 q=\frac{Z[-2Z^2+3(\sigma+1)Z-5\sigma]}{5(Z-2)}.
\]
Since \(\sigma-2\) is a unit, \(Z-2\) must be a unit: at
\(Z\equiv2\) its numerator reduces to \(2(\sigma-2)\).
This also excludes \(Z=2\) over \(\mathbb Q\) directly by (1).

We use a simple exact four-site primitive check. If a
degree-five primitive to a unit clock \(L\) has all its
nodes in the support \(\{0,1,B,L\}\) modulo \(p^k\),
the nodal polynomial and its \(X\)-multiple vanish on all
literal donors. Their primitives vanish modulo \(p^k\).
Direct integration, after dividing by \(L^3,L^4\), gives
\[
 -3W+5V-10B=0,\qquad -2W+3V-5B=0,\quad
 W=L^2,\quad V=(1+B)L .
\]
Thus \(L=1+B,L^2=5B\), using that \(L\) is a unit. The
calculation works over \(\mathbb Z/p^k\) and does not
assume the four labels distinct; if duplicates occur
the same tests are necessary.

If \(e=\nu(Z)>0\), the product formula has
\(\nu(q)=e\), because \(\sigma\) is a unit. One mini
clock is zero modulo \(p^e\), and the other is
\(\sigma\) modulo \(p^e\). The final primitive to \(U\)
then has reduced support \(\{0,1,\sigma,U\}\).
The clock \(U\) is a unit modulo \(p^e\) by impossibility
of double-zero copies and the unit of \(g\).
Consequently
\[
 \nu(Z)\le \nu(\sigma^2-3\sigma+1).
\]
If \(Z\equiv1\pmod{p^k}\), apply the same check after
scaling the penultimate interval by its unit clock \(Z\),
or directly apply the anchored four-support check at
\(Z=1\) with interior nodes \(t,s\). It gives
\(t+s\equiv1\pmod{p^k}\), and so
\(\nu(Z-1)\le\nu(\sigma-1)\). These are exact congruence
tests on the literal primitive stencils.

Consider now the prime valuations of \(t,t-1\).
If \(t\equiv0\pmod{p^k}\) and \(Z\) is a unit, the
penultimate primitive has support \(\{0,1,\sigma,Z\}\)
and the same check gives
\(\sigma^2-3\sigma+1\equiv0\pmod{p^k}\).
If \(Z\) is not a unit, \(s\) is a unit and
\(\nu(t)=\nu(q)=\nu(Z)\), so the same valuation bound
already holds. If \(t\equiv1\pmod p\) and \(Z\equiv0\),
then \(s\equiv0\) and \(\sigma\equiv1\), impossible by
the bound for \(Z\). Hence when \(t-1\) has positive
valuation, \(Z\) is a unit. Apply the four-site check now
with \(B=\sigma-1\) to get
\[
 \nu(t)\le \nu(\sigma^2-3\sigma+1),\qquad
 \nu(t-1)\le \nu(\sigma^2-5\sigma+5).
\]
Repeat these inequalities with \(s\) in place of \(t\).

Finally let \(P_4=X(X-a)(X-d)(X-1)\) with primitive
\(J\) from zero. If \(t\equiv a\pmod{p^k}\), its own
literal mini diagonal has denominator
\(t(t-a)(t-d)(t-1)\), with all other factors units at \(p\).
Its numerator \(JP_4(t)\) is congruent \(JP_4(a)\)
modulo \(p^k\). Paying it requires
\(\nu(t-a)\le\nu(JP_4(a))\). The same argument applies
to \(d\), and to both taps at \(s\). All constants used
as bounds are nonzero on the finite 24-donor set,
verified exactly.

## Complete finite mini-site census

For \(t=m/n\) reduced, the preceding inequalities bound
all outside-prime valuations in its linear distances to
the eight pins
\[
 0,1,a,d,\sigma,\sigma-1,\sigma-a,\sigma-d .
\]
The ninth form is \(n\), with no outside-prime factors.
Each form at pin \(p_i/q_i\) is \(q_i m-p_i n\).
For coinciding pins we keep the smaller outside bound
prime by prime. Each of the 24 cases has at least seven
distinct forms (the outside-bound intersections and
counts are explicitly replayed).

For any seven, at a small prime only one can exceed the
largest valuation of their two-by-two projective
determinants, by eliminating each pair against primitive
\(m,n\). Thus at least two forms divide, up to sign, the
product of their fixed outside cap with a fixed common
small-prime power product. Enumerate signed divisors
and solve the two true linear equations for \(m,n\),
then check every form against its exact outside bound.
This requires no \(S\)-unit equation oracle or height
assumption. After fixing \(t\), set \(s=\sigma-t\).
Exchanging the two does not change causal feasibility,
since they have symmetric donor supports and no taps
to each other; keep one orientation only. The rational
root theorem exhausts \(Z\) from the cubic in (1).
All surviving literal row entries are checked separately
by integrating their actual cardinals over \(\mathbb Q\)
and requiring the reduced denominators to be paid.

The exact output is:

| \(a\) | \(d\) | \(t\) | \(s\) | \(Z\) | raw common denominator |
|---:|---:|---:|---:|---:|---:|
| \(-1/2\) | \(11/20\) | \(-5/4\) | \(-1/8\) | \(-1/4\) | \(4790016000\) |
| \(2/3\) | \(1/5\) | \(1/9\) | \(5/9\) | \(10/9\) | \(30618000\) |
| \(4/5\) | \(1/3\) | \(5/9\) | \(7/9\) | \(14/9\) | \(134719200\) |

In each row \(Z=2s\) and \(t=2s-1\) in the displayed
orientation. None can provide a genuinely non-reflected
old opening in this architecture. The scalar and mixed
continuation of these three remaining prefixes is open.
This also excludes the regular non-reflected rational
tangent family, including any attempted pole-clearing
scale. It does not contradict the separately verified
characteristic-thirteen tangent tableau.

## Reproduce

Run \(\mathtt{python3\ -B\ old\mbox{-}a\mbox{-}census.py}\)
then \(\mathtt{python3\ -B\ old\mbox{-}mini\mbox{-}census.py}\)
from an empty temporary copy of this folder. Both use only
standard-library exact integer or rational arithmetic
(including the cubic rational-root enumeration). Compare
the logs and JSON lists. The separate tangent-only unit
and seed guards run with
\(\mathtt{python3\ -B\ tangent\mbox{-}normal\mbox{-}unit\mbox{-}census.py}\)
and \(\mathtt{python3\ -B\ double\mbox{-}collapse\mbox{-}census.py}\);
these additional scoped checks are not needed for the
main exclusion.

The accompanying core Lean arithmetic
\(\mathtt{RKCert.ReviewedNative.DIRK12TwoCopyTangentCore}\)
checks the Jacobi determinant, four exact orthogonality
relations, anchor values, mixed moment, factor supports
and primitive projective cutoffs on **4.34.1, 4.35.0, 4.36.0,
and 4.37.0-rc1**. The argument connecting valuations and
chronology with the complete finite census is mathematical,
not claimed as an end-to-end Lean theorem.
