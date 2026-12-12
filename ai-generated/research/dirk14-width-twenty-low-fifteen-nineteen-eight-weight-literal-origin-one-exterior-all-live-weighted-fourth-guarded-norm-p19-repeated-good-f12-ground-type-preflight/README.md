# The degree-twelve repeated-good residue: ground-only septic type

This inspects the next smallest nonlinear
repeated-good residue factor at 19 in the same earlier-ghost,
all-live, first-weighted-fourth real DIRK14 width-20 chart.
It is only a scalar hull type check, with no diagonal, pair, or
fifth companion. It makes no new exclusion and does not update
the unrestricted stage interval.

## 1. The canonical raw complement and the separately joined complement

The [verified degree-eleven exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f11-sole-orbit-fifth/RECEIPT.md)
removes only the multiplicity-six degree-eleven factor from
the exact degree-732 support. The canonical raw complement is
\(C^{12}H_{\rm other}^6\) of degree **666**, with coefficient
SHA-256
`2422975602a367453dfcc8215a3c5505ecbc3ff20c6f531bec1e93d7dfef3d91`.
Here \(C=T+7\) is the separate zero-clock factor (root 12 modulo
19) and \(H_{\rm other}\) is square-free of degree 109. Its
factor degrees are \(1,1,12,95\) from the repeated-good census
and exact prior partition. We retain individual factors at
the stated multiplicities, not merely their radicals.

Independently the [verified prime-field place theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete/README.md),
manifest
`c9df3573ad1756b85fddf5bcad23d18b4631db25f1f84d7099d633b6aa964c3c`,
applies to the normalized real width-20 seven-pair chart with
\((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight physical
ordinary weights, and the literal first class weighted.
These are all hypotheses of the present chart; earlier ghosts,
live heads, weighted fourth and the other current restrictions
only narrow it further. The theorem's qualifying condition is
the projective residue of the parameter in
\(\mathbb P^1(\mathbb F_{19})\), not that the entire residue
field is the prime field. Here we use it only at finite
prime-field parameter values. It removes \(C\) of multiplicity
12 and the two degree-one \(H_{\rm other}\) factors of
multiplicity six each. The latter are found as
\(\ell=\gcd(H_{\rm other},T^{19}-T)\), a degree-two product
disjoint from \(C\). Thus **642** is a *joined* necessary mass
using a separate previously verified theorem, neither a
replacement for the canonical raw degree 666 nor a result of
this preflight: \(666-12-2\cdot6=642\).
The program pins the exact prime-field theorem receipt, does not
re-run it, and separately outputs the raw and joined arrays
and their hashes.

Compute the ground Frobenius values at steps 1, 4, 6 and 12
modulo \(H_{\rm other}\). The proper divisors of 12 all divide
4 or 6. Their gcds with \(H_{\rm other}\) agree exactly with
\(\ell\). Define
\begin{equation}
  f_{12}\coloneqq
    \gcd(H_{\rm other},T^{19^{12}}-T)/\ell.
\end{equation}
Check exact degree 12; independently verify
\(T^{19^{12}}=T\) modulo \(f_{12}\), and gcd 1 at steps 4 and 6.
These verify irreducibility. Check the degree-95 remaining
nonlinear quotient by exact division, without any field
or root test on it. Verify both reconstructions:
\[
 \begin{split}
  \text{raw}&= C^{12}\ell^6 f_{12}^{\,6} h_{95}^{\,6},
       &\deg(\text{raw})&=666,\\
  \text{joined}&= f_{12}^{\,6} h_{95}^{\,6},
       &\deg(\text{joined})&=642 .
 \end{split}
\]
Only \(f_{12}\) is selected for inspection; retain its full mass
\(6\cdot12=72\). The other-support polynomials of degrees 594
(raw) and 570 (joined) are *complements to the selection* and
not new bounds on necessary residue mass. The source emits
each factor/ledger array and digest without removing anything
on the strength of this inspection.

## 2. Relative Frobenius type using only ground polynomials

Work in the quotient \(A=\mathbb F_{19}[T]/(f_{12})\), representing
each of its coefficients by its degree-at-most-11 polynomial
in \(T\). Arithmetic uses only ground-field polynomial operations
`nmod_poly` and reduction modulo \(f_{12}\). No native extension
field object, irreducible factor of the septic, hull splitting
field, or individual residue clock is constructed.
Use the pinned exact integer Jacobi generator to form the
monic septic in \(X\),
\[
             W_t(X)=[J_7(X)+t J_6(X)]/6435 .
\]
This uses only the fixed prime-field unit \(6435\) as a
denominator; certify its full degree, nonzero constant, and
squarefreeness.

Multiplication in \(A[X]/(W_t)\) uses monic reduction. For gcd
degrees use pseudo-remainders: if a current dividend and divisor
have leading coefficients \(\alpha,\beta\), subtract the leading
term by \(\beta A-\alpha X^mB\). In the verified field \(A\) the
nonzero \(\beta\) is a unit, so this operation preserves the
common divisors. No coefficient inversion or point division is
performed in the septic. Use this same routine to prove
\(\gcd(W_t,W_t')=1\) before any type inference.

With \(q=19^{12}\), make \(X^q\bmod W_t\) by binary power.
Check it independently using twelve semilinear applications
of the 19-power map: each raises the coefficients to the 19th
power modulo \(f_{12}\) and substitutes \(X^{19}\bmod W_t\).
The check \(T^q=T\bmod f_{12}\) ensures that all coefficients
are fixed by the relative \(q\)-power. Consequently successive
composition with the one \(X^q\) residue gives
\(X^{q^j}\bmod W_t\).
For \(1\le j\le7\), the gcd degree
\[
       d_j=\deg\gcd(W_t,X^{q^j}-X)
\]
is the sum of degrees of irreducible factors whose degrees
divide \(j\). Extract the full cycle type by successive
subtraction in increasing \(j\); validate weighted sum seven
and the returned least common multiple by checking the
relative Frobenius full-period identity. This certifies the
type without factoring \(W_t\) or visiting another parameter
factor.

As a consistency diagnostic only, a 7-cycle or a 5-cycle is
incompatible with the independently verified good
multiplicity-six role norm budget. A 7-cycle moves all
individual role labels with period seven. With a 5-cycle
there are only two labels outside it, so every four-slot role
has period divisible by five, even allowing the unordered
first pair. An incompatible type stops with the complete
ledger preserved. It is not permission to drop the residue
factor; a compatible type is not a coefficient lift or an
exclusion.

## 3. Strict preflight budget

One proposed **12-second** process, three direct endpoint pins
including the separate prime-field result. Ground polynomials
outside the type calculation have degree at most 732; the
type calculation has only the degree-12 ground quotient and
monic septic degree seven, with a fixed cap of 400 quotient
multiplications. All exact polynomial arrays, coefficient hashes,
type gcd degrees, and checks are printed. There is no finite
field context beyond representing the certified ground quotient,
no root enumeration, extension construction, pair or fifth
test, diagonal guard, jet, later-prime or lift. No arithmetic
beyond the [verified ground-only preflight](RECEIPT.md) ran.

~~~sh
sha256sum -c SHA256SUMS
bash preflight12.sh
~~~
