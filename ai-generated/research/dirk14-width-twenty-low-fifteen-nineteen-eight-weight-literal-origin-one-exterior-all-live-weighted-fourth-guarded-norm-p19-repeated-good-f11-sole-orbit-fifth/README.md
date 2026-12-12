# Repeated-good f11: fifth companion for the only surviving pair orbit

This is limited to the one degree-eleven
residue factor at 19 in the real DIRK14 width-20 seven-pair chart with
ranks \((12,15,19,20)\), eight ordinary nonzero weights, literal
weighted origin, one ordinarily weighted exterior singleton,
noninvariant \(F_6^0\), the first three proper heads live, first
physically weighted nonorigin raw at the fourth proper debut, and
all five exterior ghosts preceding the third proper debut.

The [exact pair receipt](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f11-pairs/RECEIPT.md)
covers all 420 roles and leaves exactly one orbit of length three:
on zero-based label indices the representative is
\((r,u;\{a,b\})=(1,4;\{5,6\})\).
Its padded pair rank is four, its finite gcd is square-free of
degree two and coprime to the actual reduced guard, and it has no
common infinity point. The other 87 orbit representatives are
already ruled out by the pair alone. Thus this test should inspect
**only one role**, with all three omitted fifth slots, without
reconstructing any broader role scan or running the jet gate.

## 1. Actual pair and guard in both normalizations

Read the exact public Gate A manifest and stdout, the exact field,
hull and seven labels, and re-evaluate the original-time pair
and guard just on the certified representative. Independently
evaluate the normalized-time \(M,F\) and guard helper of the
[two-cubic proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight/README.md),
with \(\delta=D/r\). Its output is written as polynomials in
the **same** original diagonal variable \(D\). Verify the three
nonzero scale factors, exact polynomial equality after scaling,
the same finite gcd \(g\), and that \(g\) is coprime to both
guard polynomials. All normalizing denominators here are
distinct nonzero clock factors. These equalities do not
require the actual diagonal or any affine diagonal guard
to be invertible in characteristic zero. No projective point
is removed because of a reduced guard; nonzero clock factors
and the no-infinity conclusion are checked from Gate A.

## 2. Check the actual fifth condition in two normalizations

The [actual fifth equation and exact clock-factor clearing](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot/README.md#3-fifth-linear-test-with-exact-clearing-before-any-specialization)
states that the fifth proper debut must use one of the three
omitted hull root slots. The monic complementary cubic is
therefore computed from the three omitted labels
\(\{0,2,3\}\) in index notation, **not** an assumed numerical
zero root (all seven labels here are nonzero). Each omitted
root \(e\) gives an affine polynomial in \(D\). For the true
omitted slot the polynomial is zero. The proved characteristic-
zero clearing divides by the nonzero
\(E(e)=e(e-r)\prod_{s\in\{a,b,u\}}(e-s)\); no diagonal guard
is used in obtaining this necessary equation. All clock factors
are also units in this fixed residue field.

Compute the cleared cubic \(K_{\rm c}\) from the determinant
on the monic complementary-cubic quotient. Independently
compute the three cleared affine factors using the original
Hermite cardinal and the direct exact local formula at each
omitted slot. Require their product to give the same \(K_{\rm c}\).

In the ordinary normalization use
\[
  \omega_s(D)=\frac{r P_s V_s(D)}{s^3\tau'(s)^3},
  \qquad \tau(X)=(X-a)(X-b)(X-u).
\]
Its denominators are clock units. Compute the ordinary
determinant \(K_{\rm o}\), substituting these weight coefficients
into the scalar construction. Independently compute ordinary
affine factors by integrating the polynomial
\(X^jE(X)(X-e)\) in its own \(X\) variable at each actual omitted
label \(e\) for \(j=0,1\); form the two scalar probes and divide
by \(E(e)\) afterward. This omits neither constant nor identically
zero affine polynomials. Check agreement both at the factor level
and the determinant level:
\begin{equation}
  \mathscr D\coloneqq\bigl(abu(a-b)(a-u)(b-u)\bigr)^3,\qquad
  L_{{\rm c},e}=\mathscr D L_{{\rm o},e},\qquad
  K_{\rm c}=\mathscr D^3 K_{\rm o}.
\end{equation}
Here \(\mathscr D\) is checked nonzero. The raw pair guard is
retained separately from the Hermite clearing scalar.

Because the pair already has no infinity, all projective
survivors of the three forms are exactly the roots of
\(\gcd(g,K_{\rm o})\) in the algebraic closure. No diagonal field
extension is needed. As an independent check, \(g\) is
square-free and the lcm of the three individual \(\gcd(g,L_{{\rm o},e})\)
is exactly the same finite survivor polynomial. Verify
that every surviving point stays in the recorded finite
guard-unit support; if the triple gcd is nonconstant, keep
the entire selected factor in the necessary residue bank.

## 3. Why one role and one parameter representative suffice

Relative \(q=19^{11}\)-Frobenius fixes \(t\) and the fourth
clock \(r\) at index 1. It cycles the three labels \(4,5,6\)
forming the entire early triple, cycling the singled-out
third \(u\), and it permutes the three omitted roots as a
set. The program checks the literal length-three role cycle
and the omitted-label transport as indices. The original
pair and normalized guard equations commute with Frobenius
because their coefficients are rational constants integral
at 19 and the clock scalar denominators are units. Sorting
the first two root indices afterwards does not affect them.

The ordinary fifth form is symmetric in the full early
triple: the Hermite sums simply relabel, and the product over
omitted slots is unchanged. Thus \(K_{\rm o}\) is fixed by this
relative Frobenius; verify it coefficientwise. On the given
ordered triple the 3-cycle is even, so \(\mathscr D\) and
\(K_{\rm c}\) are likewise fixed under Frobenius. If the first
two labels are then swapped to sort a different orbit
representative, the cleared form changes by a nonzero sign
only, which does not change its zero set. The finite gcd and
common-infinity/no-infinity status transport as well. Frobenius
extends to the algebraic closure, including the roots of the
quadratic gcd, whether they are in the splitting field or not.
Thus exactly this representative's triple gcd tests all three
vanishing roles.

Finally the eleven possible residue roots of \(f_{11}\) themselves
are conjugate under the absolute 19-Frobenius. The same polynomial
equivariance transports the hull, all role indices as slots,
and the pair/fifth equations, with no transport of an ordering
or positivity assumption. For any actual parameter place reducing
into \(f_{11}\), the previously paid unit-leading necessary
norm gives integrality of the parameter, and the monic hull
gives integrality of the actual clocks after extending that place.
The good residue hull has seven distinct nonzero roots, so
the actual root slots reduce bijectively. The actual projective
diagonal reduces to a pair point, since the homogeneous cubics
have integral formulas. No assumption of affine diagonal
integrality is made in advance; Gate A rules out its infinity
residue. Hence if the exact triple gcd is one, this excludes
only places whose parameter residue belongs to \(f_{11}\) in
this fixed chart, and removes its degree-66 mass from the
necessary residue support. It does not supply any real lift,
an unrestricted stage-bound tightening, or an inference about
a different place.

## 4. Separately capped invocation

The source verifies the two sides of the exact degree-666
untouched complement and degree-732 full retained support
through the pinned f11 receipt. Both complements and their
hashes are printed whether the selected residue component
is excluded or survives. If any pin, unit or equality fails,
stop as a diagnostic without dropping any component. A
nontrivial triple gcd is only a surviving residue condition.

One proposed **15-second** capped process. Four live direct
manifests; one already fixed absolute degree-66 field from
Gate A; one representative pair; two fifth multiplication
determinants and two independent three-factor constructions.
There is no new parameter factor, new splitting field, other
role evaluation, guard-based exclusion, jet or 19-adic lift.
The [exact receipt](RECEIPT.md) records the single approved
invocation and its checked result.

~~~sh
sha256sum -c SHA256SUMS
bash fifth11.sh
~~~
