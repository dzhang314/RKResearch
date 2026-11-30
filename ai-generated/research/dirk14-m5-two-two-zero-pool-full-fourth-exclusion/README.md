# Original real DIRK14 M5 (2,2) zero pools: full fourth rank is impossible

**Theorem.** No real ordinary, lower triangular order-14 width-19
tableau in the original full-E11 M5 gain (E8 to E9), with
reverse/forward invariant ranks (k,z)=(2,2), every numeric
q-pool zero, and f4=3 exists. Its fifth rank would necessarily
be four. The proof covers both possible true M4 spaces,
including M4 different from U_r and the genuine unrestricted
extra E9 direction. It never needs any E9 class identity or
grade-nine commutator. It does not exclude saturated f4=2
or any nonzero-q-pool chart.

## 1. Actual grade-four masks, exact class and head values

Use the [original dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
and the [zero-pool seven-head classification](../dirk14-m5-two-two-zero-pool-unsaturated-exclusion/README.md),
§1, before that note uses f5=3. Here the numeric closure
\(D_\infty=\operatorname{Ann}U_r\) has dimension 17,
contains E8, and has seven distinct true w-head labels.
The true terminal is \(e_s=G(c)+u_s\), \(G=xD\),
\(D=L_7'/56\), with \(u_s\in U_f\). Ordinary numeric
pools are the eight positive fixed Lobatto weights.
Since f4=3, the actual lower cap fills exactly
\(F_4=U_f+\mathbb Rw\); all local core directions
and w are genuine grade-four pure vectors.

For any localized \(u\in U_f\) and \(v\in F_4\),
the coordinatewise \(uv\) is an actual F8 product
which is zero at the literal terminal. In
\(E_8=P_7(c)+U_f+w\mathcal P_4\), a pure scalar
part is a multiple of \(H_8=L_6+L_7\):
it is anchored at 0 and its true scalar moments
through degree five vanish after subtracting the genuine
pure core and head. The positive fixed polynomial
integral gives exactly this line. Both head and
core are terminal-zero, and H8(1)=2, so on
\(uv\) the scalar coefficient vanishes. Its local
head multiplier of degree at most four would vanish
at the other six head labels. Thus \(uv\in U_f\).
In particular the locally supported U_f is a
real coordinate algebra on each clock block.
Such an algebra has a basis of literal support
indicators: select a generic vector distinguishing
the nonzero evaluation functionals, then interpolate
their distinct values and zero by polynomials with
zero constant term. Do this separately on each clock.
There are two disjoint actual mask classes, and all
their indicators are genuine F4.

For either mask indicator H its real coordinate
multiplication preserves \(U_f\). The just paid
product has \(Hw\in U_f\), and symmetry plus
\(w\perp U_f\) makes it also orthogonal to \(U_f\).
Hence w is zero on both masks. The actual square
\(w^2\in F_8\) has zero literal terminal and
its core part is zero on the two masks, so
\[
                           w^2=w P(c),\qquad\deg P\le4 .
\]
Every head value equals the same polynomial P there,
and is nonzero. The terminal identity with S=0
requires a head clock to be a root of G, since all
head rows are nonterminal and unmasked. There are
seven distinct head labels, so they are **exactly**
the seven G-roots. In particular \(P(r)\ne0\) at
every proper fixed root and at zero.

The two mask classes, one head at each of the seven
labels, and the actual unmasked clean w=0 states
form literal \(D_\infty\) classes. The numerical
closure separates these by local unit, masks and w;
its annihilator consists of the class-sum-zero
covectors, not an assumed pointwise condition.
At every G-root the q pair consists of nonzero
opposite class pools on the head and its clean
complement. Indeed q kills the masks and the full
numeric unit, but has nonzero qw pool there. This
also forces both unmasked literal classes to exist.
The actual \(b w\in M_4\subset U_r+\mathbb Rq\),
since w is genuine F4. On any such w-zero clean
class its pool is zero whereas the q pool is not,
forcing the constant q coefficient to be zero.
Thus bw is in \(U_r\). The ordinary mass at each
fixed label is now entirely its clean class mass;
the other classes have zero ordinary pool by
\(bH\in U_r\) and \(bw\in U_r\).
Neither individual signed ordinary weights nor
higher grade class identities are asserted.

The exact terminal relation means any off-grid whole
indicator and any preterminal block at clock 1 lies
in \(U_f\); this includes a possible raw repeated
numeric 1, without deleting it. The literal terminal
is a different singleton clean class, and \(Ae_s=0\).

## 2. Two first proper clean pivots are genuinely zero

Define the true grade-four clean-only contrast
\[
       \Theta=P(c)-w-\sum_{\text{two masks }H}P(c_H)H .
\]
Its scalar model is P, and it is zero on all masks
and all heads. Choose the first and second distinct
proper clean representatives in actual forward order,
call their clocks a,b. The literal origin and any
raw repeats at that clock have zero inputs after C
multiplication. Since P is nonzero at all six proper
knots, these are also the first two active proper
clean pivots for \(C\Theta\) and \((C-a)C\Theta\),
respectively. Every \(F_7\) error vanishes on all
clean classes by its genuine core plus head strip.

The commutator on \(C\Theta\in E_5\) is F7,
so its value at first a is zero. Its literal pivot
value is the negative diagonal square times
\(aP(a)\ne0\), hence the actual a diagonal is zero.
Next \(K_A((C-a)C\Theta)\) is genuine F8. Its early
raw value at a is zero, killing the H8 clean line
(\(H_8(a)\ne0\)). Its real first pivot at b forces
the actual second diagonal zero too. All of this
costs only F7/F8; no calibration mutates the array.

Use the true advances of \(C\Theta,C^2\Theta,C^3\Theta\)
at a and of \(C(C-a)\Theta,C^2(C-a)\Theta\) at b.
Each output is zero by actual causal prefix and the
just paid diagonal. The F7 errors on the lower inputs
are zero on cleans, and the two grade-eight errors
use the same coefficient ell of H8, since their inputs
differ by \(a C^2\Theta\in E_6\). Thus the five necessary
homogeneous conditions are
\[
 \begin{aligned}
 J[xP](a)&=0,& J[x^2P](a)&=0,&
 J[x^3P](a)+\ell H_8(a)&=0,\\
 J[x(x-a)P](b)&=0,&
 J[x^2(x-a)P](b)+\ell H_8(b)&=0 .
 \end{aligned}                                                  \tag{1}
\]
The replays check rank five. A projectively fixed
nonzero cofactor vector spans these six scalar unknowns
(five coefficients of P and ell). There is no claim
that the physical stage follows from just these scalar
parameters.

## 3. All six proper head representatives are earlier than a

For each proper \(r\ne a\), use the degree-six
cardinal polynomial \(G(x)/[(x-r)G'(r)]\) on the
seven roots of G. The exact grade-seven primitive
at clean a gives its integral through a, which is
nonzero by the fixed unequal-center contact.
This is precisely the sum of actual taps to
the clock r: all extra off-grid contributions,
the preterminal numeric-1 block, and the literal
terminal separately give zero, since advance of
each respective whole indicator has zero clean
read and \(Ae_s=0\). At r the pure mask taps also
sum to zero, because those masks are genuine F4.
Since no other proper clean precedes a, the nonzero
tap must go to a head-class row at r **strictly
before** a. Thus five other proper head
representatives are earlier.

For the sixth, at numerical a, put
\(\Omega=G/(x-a)\), \(B=xG'(a)/[aP(a)]\) and
\(\mathcal F=\Omega-PB\). The actual
\[
 \Phi=\mathcal F(c)+wB(c)-\text{the two actual mask values}
\]
is an E6 input with scalar model \(\mathcal F\).
It has head value exactly \(\Omega(c)\), hence only
one nonzero entry class among the heads, at a;
on all clean classes its value is \(\mathcal F(c)\).
It is anchored at both 0 and a. The mask subtraction
uses genuine indicators without paying an unearned
pure product; \(wB\) is already F5.
If that head representative were after the proper
clean a, the full actual prefix through a would be
input-zero. The actual A output there is the true
grade-seven clean primitive, however:
\[
 J[\mathcal F](a)=J[G/(x-a)](a)
                   -\frac{G'(a)}{aP(a)}J[xP](a)
                =J[G/(x-a)](a)\ne0 .
\]
The last statement is the fixed **self**-centered
contact, not the unequal one; both are checked by
the new replay. This contradiction proves the
sixth earlier head. The zeroth-clock head may
occur anywhere; it is not counted in the six or
used as an additional advance guard.

## 4. The existing grade-eight leakage cannot fit those six heads

At all six earlier proper heads \(A(C^3\Theta)\)
is zero by its genuine zero-input prefix. Its actual
grade-eight expression is \(J[x^3P](c)\) plus
\(\ell H_8(c)+u+wR_4(c)\), with \(u\in U_f\),
\(\deg R_4\le4\). Here ell is the same scalar
coefficient already fixed in (1), because it is the
**same advance**. There is no additional free leakage
in interpolating its head values. On each of those
heads \(u=0,\ w=P(r)\), so the six samples
\[
                   \frac{J[x^3P](r)+\ell H_8(r)}{P(r)}
       \qquad (D(r)=0)
\]
must fit the degree-four polynomial \(-R_4\).
The exact replay finds a nonzero fifth divided
difference, at the projective cofactor from (1),
for every ordered pair (a,b). This contradiction
excludes f4=3. It applies whether or not an actual
E9 free axis is supported on any of these labels:
no profile or time ordering from E9 was used.

## Reproduce

```sh
python3 -B verify_inputs.py
bash replay.sh
lean -j1 M5ZeroPoolFullFourth.lean
sha256sum -c SHA256SUMS
```

The isolated replay checks all six self and 30 unequal
primitive contacts; integral common-denominator Horner
checks their finite reductions. For all 30 ordered
(a,b), it checks a nonzero cofactor rank with unit
fixed evaluations, and the same divided-difference
nonvanishing by an independent six-by-six Vandermonde
determinant. Modular elimination matches integer
Bareiss and optional independent FLINT. Products
1071, 416, 47198, 46676 occur at the four split places.
The fixed denominators are units at those places and
all fixed root assignments occur, so the nonvanishings
lift. No unknown tableau parameter is reduced.
The new module verifies cleared algebra and grade
counts, not whole-tableau rooted reasoning.
