# Five contrasts: exact characteristic-zero reverse-only obstruction

The [direct reverse-only scalar proof in characteristic 103](../erk16-width25-five-contrast-reverse-only-103/README.md)
also gives an obstruction over **every characteristic-zero
field**, by the rational numerator degree argument below.
The scalar hypotheses are identical: one nonzero quartic-or-
lower reflected fit, its four nonorigin numerical contrast
clocks, the three true reverse stops, and six global
\(Y(1-Y)\) moments. No forward port or integral stage
coordinate is assumed. Hence the original single fifth
advance with fifteen distinct physical seeds and blind
rank four is impossible over characteristic zero as
well, with the original origin earned by the
[physical reduction](../erk16-width25-single-step-blind-rank-four-leakage/README.md).
This is not a claim in other positive characteristics
or a general width lower bound.

## 1. The same two exact projective pivots

Use the same \(a\ne0\) and \(r=b/a\) as in the direct
proof, the same normalized polynomials \(H_2,H_3,H_4\),
and its row \(T_2,T_3,T_4\). At least one of \(T_2,T_3\)
is nonzero: \(T_2\) vanishes only at \(3/4\), where
\(T_3=-1/160\). In each nonzero chart the binary-cubic
minors are the same original six-by-three Hankel
minors, on the homogeneous line of genuine \(q\)'s.
Take sums with weights \((i+1)^j\), \(j=2,3,5,7\)
(the fifth sum of the prime-field packet is not needed).
Take the three fixed-degree-three resultants against the
first sum, and divide each exactly by \(a^9T_p(r)^9\).
These are legitimate nonzero factors on the chosen
pivot. The resulting three bivariate filters
\(G_0,G_1,G_2\) have bidegree \((90,45)\) and all
coefficients in the paid integer localization. These
claims are checked in \(\mathbf Q[a,r]\).

An actual solution would make all three \(G_j(a,r)\)
zero, including a projective \(q\)-solution with first
homogeneous coordinate zero. Thus both nominal
degree-45 resultants \(R_j(a)=\operatorname{Res}_r(G_0,G_j)\)
for \(j=1,2\) would vanish at \(a\). Their symbolically
generic degrees in \(r\) are 45, so a finite common
\(r\) still implies this even where specialized degrees
drop.

## 2. Exact weighted end bounds and nine-fold contacts

For each of the three exact \(G_j\), in each pivot,
the replay verifies the following coefficient
conditions. They are rational identities, not
conditions sampled modulo a prime.

* At \(a=0\), the coefficient of \(r^k\) is divisible
  by \(a^{\max(0,k-9)}\). At \(k=0,9,45\) the orders
  are exactly \(0,0,36\). The degree-nine reduction
  at \(a=0\) is a nonzero scalar times
  \((r-3/4)^9\). Moreover \(G_j\) lies in the local
  polynomial ideal \((a,r-3/4)^9\).
* At the other end put \(s=1/a\) and
  \(W_j(s,r)=s^{90}G_j(1/s,r)\). The coefficient
  of \(r^k\) is divisible by \(s^{\max(0,36-k)}\).
  At \(k=0,36,45\) the orders are exactly \(36,0,0\).
  The reduction at \(s=0\) is a nonzero scalar times
  \(r^{36}(r-5/6)^9\). Moreover \(W_j\) lies in
  \((s,r-5/6)^9\).

For the ideal claims, expand at the stated rational
centre and verify every coefficient of total degree
below nine is exactly zero. No whole high-degree
integer Sylvester expansion is required.

We spell out how these conditions bound both
resultant ends, with valuations normalized so that
the current parameter has valuation one. At \(a=0\),
consider \(a^9G_0(a,b/a)\) in \(b\). Its coefficients
are integral, its leading coefficient is a unit,
and its reduction is \(b^9\) times a degree-36
polynomial nonzero at \(b=0\). This follows from
the weighted coefficient bounds and the two exact
nonzero vertex coefficients at \(k=9,45\).
Consequently, in an algebraic closure of the
valued field, 36 roots of \(G_0\) have
\(v_a(r)=-1\) and the other nine have \(v_a(r)>-1\),
counted with multiplicity. For a root with
\(-1<v_a(r)<0\), the term of degree nine has
strictly smaller valuation than all other terms:
for \(k<9\) use the integral coefficient bound,
and for \(k>9\) use \((k-9)+k v_a(r)>9 v_a(r)\).
So these nine other roots are integral and reduce
to \(3/4\) by the degree-nine face polynomial.
The exact local contact makes \(v_a(r-3/4)\ge1\):
otherwise the term \((r-3/4)^9\) has uniquely
smallest valuation by the same argument in the
translated coordinate. Higher Taylor terms are
integral. Thus \(G_j(a,r)\) has valuation at least
9 at each of those nine roots. At each of the
36 roots of valuation \(-1\), the ordinary
coefficient bound gives valuation at least
\(\min_k(\max(0,k-9)-k)=-9\). This bound
holds regardless of how roots at the same
valuation collide; cancellation can only
increase valuation. The resultant product
formula, whose leading coefficient factor is
of valuation \(45\cdot36\), gives
\[
                  v_a(R_j)\ \ge\ 1620-324+81=1377 .
\]

At \(s=0\), \(W_0\) has unit leading coefficient and
its reduction shows that exactly 36 roots reduce
to zero and nine reduce to \(5/6\). The same single
minimal term test with degree 36 for
\(0<v_s(r)<1\), and the constant term of valuation
36 for \(v_s(r)>1\), forces the small roots to have
valuation one. The coefficient bound on \(W_j\)
then gives valuation at least 36 at each small
root. For the other nine roots the translated
nine-fold contact again proves \(v_s(r-5/6)\ge1\)
and valuation at least 9 for \(W_j\) there.
This covers the two root clusters individually;
mixed-valuation roots cannot reduce the stated
termwise lower bounds. Hence
\(\operatorname{Res}_r(W_0,W_j)\) has valuation at
least \(36\cdot36+9\cdot9=1377\). But
\[
 \operatorname{Res}_r(W_0,W_j)=s^{8100}R_j(1/s),
\]
by homogeneity in the two degree-45 inputs.
It follows that \(\deg R_j\le8100-1377=6723\).

## 3. Exact degree-preserving modular coprimality

By Section 2, \(R_j/a^{1377}\) is a polynomial
of degree at most 5346 over the paid localization.
Reduce the **exact bivariate** \(G_j\) at 103 and
recompute their fixed resultants. For each pivot
and each \(j=1,2\), the result has order exactly
1377 and degree exactly 6723. In particular the
normalized constant and leading coefficients are
units at 103; their residues are printed by the
replay. The two reduced resultants have monic gcd
\(a^{1377}\), so their normalized reductions have
gcd one in degree 5346.

Any nonconstant common factor over \(\mathbb Q\)
would have a primitive integer representative
with leading coefficient a unit at 103, since it
divides the degree-preserving normalized inputs.
It would therefore survive in that modular gcd.
The exact normalized pair is consequently
coprime over \(\mathbb Q\). As \(a\ne0\), the
unmodified pair cannot have an actual common
root in any characteristic-zero extension.
At least one genuine pivot is available, so this
contradicts the original scalar system.

This argument does not reduce the actual
characteristic-zero abscissae at a good place;
it uses exact rational polynomial end bounds
and verified preservation under coefficient
reduction. It does not transfer the modular
unit claims to any other prime.

Run with Python and python-flint:

    python3 replay.py
