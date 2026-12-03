# The one-sided depth-nine obstruction from the full reduced scalar algebra

At most ten stages, a common nonzero diagonal, ordinary order eight, and an active nine-edge chain are assumed. Consider the case in which one first-step ratio is \(u=1\) or \(u=2\) and the other ratio is not in \(\{1,2\}\). The [published one-sided calculation](../sdirk-eight-depth-nine-no-vertical-ends/README.md) proves that this case is impossible in characteristic zero. Here is a simpler arithmetic proof of that part. It never chooses a root of the diagonal polynomial, never extends a valuation to the tableau field, and does not use irreducibility, separability, or squarefreeness. This is not a new stage bound or an end-to-end Lean lower bound.

## Why a single finite calculation can exclude all characteristic-zero values

Let \(D,W\in\mathbb Z[X]\), with \(D\) nonconstant, and choose a prime \(p\) not dividing the leading coefficient of \(D\). If \(W\) is a unit in
\[
   \mathbb F_p[X]/(\overline D),
\]
then \(W(x)\ne0\) at **every** root \(x\) of \(D\) in **every** characteristic-zero field. Merely finding one nonzero residue in this quotient would not suffice.

Indeed, the inverse gives a Bézout identity for the reduced polynomials. Their resultant is nonzero. Padding the degree of the second reduced polynomial back to its original degree multiplies this resultant only by a power of the surviving leading coefficient of \(D\). The integer resultant therefore cannot be zero. Its Bézout identity evaluated at a common root would make it zero.

The [native reduction lemma](../../lean/RKCert/ReviewedNative/ScalarFibreReduction.lean) proves this for arbitrary coefficient rings, coefficient maps into domains for reduction, and injective coefficient maps into commutative target rings for evaluation. The [rational-circuit lemma](../../lean/RKCert/ReviewedNative/ScalarFibreCircuit.lean) provides the version actually needed here: each intermediate characteristic-zero fraction and its reduced image have a common numerator and denominator; the latter has unit image in the entire reduced algebra. Addition, multiplication, and negation preserve this relation. An inverse can be taken after proving its reduced image is a unit. In particular a final unit rules out vanishing even though an inverse performed in the finite algebra need not itself lift as an integral polynomial inverse. We **do not** infer that a zero residue is a zero in characteristic zero.

## Recover the physical data without guessing any coordinates

Use the original [one-sided pencils](../sdirk-eight-nine-chain-one-sided-clock-eliminants-native/README.md) and the [three sextics](../sdirk-eight-nine-chain-single-vertical-unique-parameters/README.md). Their earlier exact pairwise projection forces \(D_u(g)=0\), where \(g\) is the common diagonal and \(\deg D_1=96,\ \deg D_2=84\). This prior projection is an input to the present argument. Neither exclusion below assumes that the remaining tableau coefficients belong to the diagonal field.

1. The three sextics in the opposite ratio \(v\), each multiplied by \(1,v,v^2,v^3\), give twelve rows on the ten monomials \(1,v,\ldots,v^9\). In each phase use the first stored set of nine rows, and delete **column 0**. With zero-based indexing the rows are \(0,1,3,5,7,8,9,10,11\) for \(u=1\), and \(1,3,4,5,6,7,8,9,11\) for \(u=2\). The determinant of the remaining \(9\times9\) matrix is a unit on the whole reduced fibre, so it is nonzero at every physical diagonal. Its first Cramer coordinate gives the physical \(v\) as a rational expression in \(g\).
2. Evaluate the original strict pencil at its fourth clock \(a=0,1\). Its affine slope is a unit on the whole fibre. Thus the physical \(a\), too, is recovered without discarding vanishing slopes at individual diagonals. The strict first head-pair, mass determinant, and both middle-clock divisors are units. The resulting \(c_4,c_5\) are the *ordered* clocks in the nonvertical orientation, not an unordered pair of roots.
3. The original three chronological row equations reconstruct the fourth row in the nonvertical orientation. In the fifth row add the actual first head-ratio equation. Both coefficient determinants and both recovered adjacent strict taps are units. For a signed input, perform the argument first with unknown weight \(z_i\) and unknown products \(m_j=M_{ij}z_j\): if \(z_i=0\) these nonsingular homogeneous equations force all \(m_j=0\), contradicting the consecutive edge from the known live \(z_{i-1}\). The first three weights are obtained from the original live source, adjacent tap, and normalized second-tap equation. Only then divide each of these five rows by its own nonzero weight. No unobserved late weight is assumed nonzero.

## The two final obstructions

For the ordinary case or the signed case with a detected defect, the true five normalized rows must put the squared defect in the span of the four columns obtained from the commutator \(CA-AC-A^2\) applied to the four grade-two inputs. This is the [weight-sensitive signed-square implication](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md), not an unconditional squaring rule for signed vectors. The first four columns have a unit minor on the first four rows. The residual of the squared defect on the fifth row is also a unit, excluding membership in their span.

In the remaining signed case the ordinary vertical end has its first three individual weights zero: its three initial defects are \(g^2[1/2+j(u-u^2/2)]\), \(0\le j\le2\), all nonzero for \(u=1,2\). The degree-seven monic polynomial whose roots are the remaining seven ordinary clocks must therefore have zero integral, even if some of those clocks coincide. Its integral is a unit on the full reduced fibre, a contradiction. The seven roots and their ordinary orientations are those of the original order condition; no fourth weight is set to zero.

There are 21 individually checked units in each phase, including the two final obstructions. One prime suffices. The entire calculation agrees coefficient for coefficient at each of 1009, 1013, and 1033. Neither the number of finite-field roots nor a selected residue representative is involved.

## Exact checks and their boundaries

* **allroots.py** uses FLINT quotient arithmetic, a subset expansion for each determinant, Cramer's rule, the divided-power pencil, expanded chronological equations, interpolation on the first four rows, and coefficientwise integration.
* **independent.py** uses only the Python standard library. It computes polynomial products and remainders in the entire quotient and uses only verified unit Gaussian pivots. It reconstructs pencil entries from literal rooted-word factorials, perturbs each raw physical tap to reconstruct the row equations, evaluates the augmented \(5\times5\) determinant, and integrates the seven-clock polynomial by elementary symmetric sums.
* **dual.py** checks equality of every coefficient of both computations: the ratio, three physical clocks, both final obstructions, and each of the 21 unit elements and their inverses. **arithmetic-exact.txt** gives a compact content hash for each full record. The optional --json argument prints the full records, rather than the receipt. The extra zero controls in the first implementation are diagnostics only.
* The two generic mathematical reduction and circuit modules are native Lean proofs, with a fresh nine-theorem consumer. **The integer sextic projection, the 21 full-algebra circuit certificates, and their instantiation on physical tableaux are not one certified Lean theorem.** The separately published front-end pencil proof and the original physical interpretation remain necessary.

From this folder in the complete checkout:

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c INPUT-SHA256SUMS
python3 -B dual.py | diff -u arithmetic-exact.txt -
for p in 1009 1013 1033; do python3 -B independent.py "$p"; done | diff -u arithmetic-exact.txt -
python3 -B replay.py plan --repo ../../../ | diff -u closure.txt -
python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" \
  --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_BUILD" | diff -u native-exact.txt -
~~~

The first arithmetic command uses python-flint 0.9.0; the second has no external Python dependencies. The Lean transcript was checked on 4.36.0 with Mathlib. Only repository proof modules appear in the three-source import plan.
