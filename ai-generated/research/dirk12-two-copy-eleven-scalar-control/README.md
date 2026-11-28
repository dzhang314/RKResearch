# Eleven scalar sites and two copies: an exact DIRK12 control in characteristic 13

This is a different eighteen-stage architecture from the
three-copy rational and clean-ring portfolio. It has a
ten-row old bank of size-seven residual rank three, ten
reverse rows, and two actual whole-row redirects. There
is no Jacobi rank-one injection. The literal construction
here works over \(\mathbb F_{13}\); it is a positive control
for the new architecture, **not** a new stage bound or an
integral/rational lift of this shape.

## The two offset equations on a symmetric scalar rule

For four nonzero, distinct absolute centred clocks
\(\rho,|s_1|,|s_2|,|s_3|\), none equal to 1, put
\(X=(1+Z)/2\). The eleven scalar nodes are the endpoints,
the centre, and the four reflected pairs. The six body
sites are the centre, both members of the \(\rho\) pair,
and \(x_i=(1+s_i)/2\), \(1\le i\le3\). The three proper
heads are \(1-x_i\). The unique degree-ten scalar
quadrature is symmetric and therefore exact through degree
eleven. Its coefficients still need to be checked in the
target ring; symmetry does not pay their denominators.

The signed offsets must satisfy
\[
\sum_{c\in C} c^j\Delta_c=-\frac16\int_0^1 X^j(1-X)^3\,dX
\quad(1\le j\le8).
\]
On the six body sites the weighted offset
\(\zeta_c=c\Delta_c\) is a degree-seven quadrature for
\(-X(1-X)^3/6\). Thus the two necessary and sufficient
extra nodal moments are the nodal polynomial and its
linear multiple against this weight. With \(q=\rho^2\)
and \(S,T,U\) the three elementary symmetric functions
of \(s_1,s_2,s_3\), they are the moments of
\[
Z(Z^2-q)(Z^3-SZ^2+TZ-U)
\]
and its \(Z\)-multiple against \((1+Z)(1-Z)^3\).
Writing
\[
A=33q^2-30q+5,\qquad B=A+2q,\qquad D=11(3q-1)^2,
\]
the exact equations are
\(DT=AS-4q\) and \(DU=-(2BS+A)\). The square \(q=1/3\)
is impossible for rational \(\rho\), so \(D\ne0\).
For a proposed unpaired root \(s\), its cubic equation
is linear in \(S\). Its coefficient and constant are
\[
-Ds^2+As+2B,\qquad Ds^3+A-4qs.
\]
There is no singular rational branch: if both vanish,
multiplying the first by \(s\) and adding the second
gives \(A(s+1)^2=0\). The quadratic \(A(q)\) has
nonsquare discriminant \(240\), so \(s=-1\); substitution
would give \(-2(3q-1)(11q-3)=0\). Neither resulting
\(q\) is a rational square, and \(s=-1\) also collides
with an endpoint. Thus after fixing \(\rho,s\), the
other two unpaired clocks are given by an exact
quadratic discriminant test.

## A cheap actual top direction

Let \(P_9(X)\) be the product of the nine interior
scalar factors and \(\mathbf w\) the symmetric scalar
weights. The vector
\[
\mathbf h=\boldsymbol\zeta+
    \mathbf w\odot\mathbf x\odot(\mathbf1-\mathbf x)^3/6
\]
on the nine interior sites annihilates polynomials
through degree seven. Here \(\boldsymbol\zeta\) is
zero at the three proper heads. Uniqueness of the
one-dimensional Vandermonde kernel gives
\(h_i=\kappa/P_9'(x_i)\). At a proper head \(1-x\)
paired with an unpaired body site \(x\), the derivative
and scalar weight agree with those at \(x\) by reflection.
Consequently the body offset is exactly
\[
\Delta_x=w_x(1-x)(2x-1)/6.
\]
This is a relation on the actual physical weights.

In the reverse block, the four first scalar labels are
the terminal and the three proper heads. Let
\(P_H(X)=(X-1)\prod_i(X-(1-x_i))\) and
\(\Xi_x=w_xP_H(x)\). When the first two active body
sites are unpaired \(a,b\), with the remaining unpaired
site \(c\), the compensated variation's fourth-power
response per unit \(\mathbf x\odot\boldsymbol\Delta\)
response is
\[
\beta_{a,b}=\frac{\Xi_b/\Delta_b-\Xi_a/\Delta_a}{b-a}
            =-6(a+b-1).
\]
Indeed the two factors \(x-1,2x-1\) cancel explicitly in
the ratio at each unpaired site. At the third unpaired
site \(c\), subtracting the earlier variation therefore
gives pure fourth-power response
\(\beta_{a,c}-\beta_{a,b}=-6(c-b)\).
If that gap is a unit, this otherwise difficult top
normalization is paid. The scalar weights, offset
normalizations, and actual early/late mixed pairings
still need independent checks.

## Finite-field census and actual tableau

The independent anchored support census treats any at
most eleven distinct scalar labels above \(\mathbb F_{13}\),
even with zero weights. Testing their nodal polynomials
and all needed multiples leaves five supports, all with
eleven distinct sites. The six-body offset check leaves
two scalar/body pairs:

| Scalar labels | Body labels | Proper head labels |
|---|---|---|
| \(0,1,2,3,4,5,7,9,10,11,12\) | \(3,4,5,7,9,12\) | \(2,10,11\) |
| \(0,1,3,4,5,6,7,8,9,10,11\) | \(3,5,7,8,10,11\) | \(4,6,9\) |

Both fit the symmetric rule above. Take the **first**
grid with normalized old parameter \(a=4\) and old copy
clocks \(z=5,u=7\). The actual reverse order of the body
is \(12,3,4,9,7,5\). The constructor checks the lower
actions and fits both top pairings on the three
independent actual old residual polynomials. The two
literal raw suffix rows at \(5,7\) are old rows 8 and 9
up to the verified copy-coordinate differences.
After both redirects the physical count is \(10+10-2=18\);
the first two diagonal entries are \(0,1\).

The independent balanced-word rooted-tree replay checks
**all 7,813** conditions through order twelve. The size-13
bush already has density factor 13 and so its normalized
defect is \(-1\) in \(\mathbb F_{13}\). The order is
therefore exact.

Run \(\mathtt{python3\ -B\ construct\mbox{-}F13.py}\) to
regenerate \(\mathtt{tableau18\mbox{-}F13.json}\), then
\(\mathtt{python3\ -B\ verify\mbox{-}F13.py}\) and
\(\mathtt{python3\ -B\ f13\mbox{-}grid\mbox{-}census.py}\).
The separate \(\mathtt{symmetric\mbox{-}paid\mbox{-}sieve.py}\)
tests rational \(\rho,s\) of reduced numerator and denominator
height at most 1000 and absolute centred value at most 3,
after exact necessary residues at six primes. It finds no
paid configurations in that search only. It is not a global
rational nonexistence result and the finite-field control
does not prove any rational or universal arithmetic lift.

## Native certificate and bounded lifts

The six Lean modules build on the generic
\(\mathtt{RingFlagReplay}\). The exact field flag sizes at
grades \(0,\ldots,11\) are \(0,0,0,1,2,4,6,10,12,14,15,16\).
The kernel checks all marked actions, Hadamard products,
and weight functionals; it then uses the general rooted-tree
sufficiency proof, not the external enumeration.
The imported typed audit checks the theorem
\(\mathtt{RKResearch.Certified.DIRK12TwoCopiesF13.exactOverCharacteristicThirteen}\):
the literal specializes to every nontrivial commutative ring
of characteristic thirteen, with diagonals \(0,1\), order
12 and not 13. This is verified on Lean **4.36.0** with its
pinned Mathlib, using only \(\mathtt{propext}\),
\(\mathtt{Classical.choice}\), and \(\mathtt{Quot.sound}\).
Other Mathlib releases were not tested. Use
\(\mathtt{bash\ replay\mbox{-}native.sh}\) here for regeneration
and replay.

Separately, \(\mathtt{lift\mbox{-}13.py}\) tests the very same
two-copy architecture modulo \(13^j\), \(j=2,\ldots,6\).
It fixes the centred coordinates \(\rho=4,s_1=10\), uses
the exact quadratic for the two remaining centred body
roots, and tries every compatible digit of the old rank-three
parameter. At each of these five tested powers the search
finds one compatible old digit, constructs the actual literal
and verifies all 7,813 paid trees. Each next-bush defect is a
unit. The independent balanced-word checks are recorded in
\(\mathtt{bounded\mbox{-}lifts}\) alongside the literals.
These are **bounded arithmetic lifts**, not a native proof
for the prime powers, a proof of unbounded Hensel lifting,
or a rational/factorial-only lift.
