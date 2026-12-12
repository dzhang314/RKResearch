# Structural norm degree-and-multiplicity census at 19

**Source only, unrun.** The input is the immutable
[structural division receipt](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-structural-division/OUTCOME.md),
not a new norm evaluation. Use the monic normalization of the same
degree-6360 \(\overline{\mathcal N_\sharp}\), and check both its
exact and monic coefficient digests. The fixed shape is the real
DIRK14 normalized width-twenty chart with ranks \((12,15,19,20)\),
eight ordinary nonzero weights, literal weighted origin, one
ordinarily weighted exterior singleton, noninvariant \(F_6^0\),
three live first proper heads, first physically weighted nonorigin
raw at the fourth proper debut, and all five ghosts before the
third. This census itself will make **no exclusion**.

We want to count how much of the finite necessary parameter locus
can be addressed by a later unique-role argument. Full irreducible
factorization could require splitting large equal-degree blocks.
That splitting is unnecessary here: all work is in \(\mathbb F_{19}[T]\),
though degrees of individual irreducible factors are counted exactly.

## 1. Preserve multiplicity and bad fibers

A square-free layer \(L_m\) contains once each monic irreducible
factor of exact multiplicity \(m\) in the input. Recover the layers
by derivative gcd, exact division and characteristic-19 root
extraction: in a recursive call with monic \(Z\), define
\(C=\gcd(Z,Z')\) and \(W=Z/C\). The first \(W\) contains once
exactly the irreducibles of multiplicity not divisible by 19.
At index \(i\), output \(W/\gcd(W,C)\) at multiplicity \(i\)
if nontrivial, replace \(C\) by \(C/\gcd(W,C)\), and replace
\(W\) by that gcd. When \(W=1\), the remaining \(C\) is a pure
19th power; its coefficientwise 19th root has exponents divided
by 19, and multiplicities from that call are multiplied by 19.
The root is checked by exact reexpansion. Compare every layer with
native **square-free decomposition only**, check pairwise
coprimality and squarefreeness, and reconstruct the original
monic input as \(\prod_m L_m^m\).

For each \(L_m\), take both \(\gcd(L_m,\overline C_0)\) and
\(\gcd(L_m,\overline{\mathcal D})\), using the explicit \(C_0\)
and monic-hull discriminant of the same source receipt. Their
intersection gives the **zero and coalescent** class. The two
differences are **zero-clock only** and **coalescent only**.
The complementary quotient is **good**, in the sense of
seven distinct nonzero residue hull roots, not feasibility
of any tableau. Check pairwise coprimality and exact
reconstruction of each \(L_m\) by these four pieces.
Every repeated factor in any of the four classes keeps its
original \(m\). A reduced diagonal, reduced guard, or pole
at projective diagonal infinity is not tested; no bad
piece is dropped. In particular, prior small-residue
exclusions are not used to alter the census.

## 2. Count exact irreducible degrees, without splitting blocks

Let \(U\) be one nonconstant square-free piece. Recover its
distinct-degree decomposition. At the start of a discovery batch
with degree index \(d\), every factor of the current remainder
has degree at least \(d\). In that fixed modulus compute
\(T^{19^j}-T\) for a consecutive block of at most 16 indices
\(j\) starting at \(d\), by successive modular Frobenius
powers. The gcd with their product selects exactly the
union of factors meeting one of the individual tests.
Refine it in increasing \(j\) by gcd with each individual
polynomial, dividing out the earlier results. A monic
irreducible of degree \(e\) divides \(T^{19^j}-T\) exactly
when \(e\mid j\); a proper divisor of \(j\) would have been
removed at its earlier test. So the block found at \(j\)
is exactly the product of remaining irreducibles of degree
\(j\). Reduction of the running Frobenius value modulo the
remainder preserves its residue congruence at the next batch.

When the remainder's degree is less than twice the next
index and the remainder is nonconstant, it is one irreducible:
there is no lower-degree factor left. Independently validate
**every** output block \(H_j\), including that final case,
by checking
\[
 H_j\mid T^{19^j}-T,\qquad
       \gcd(H_j,T^{19^{j/\ell}}-T)=1
       \quad \text{for all prime divisors }\ell\text{ of }j .
\]
These conditions hold exactly for a square-free product of
degree-\(j\) irreducibles. That is an independent arithmetic
check in the block's own fixed modulus, not the discovery
logic. Recombine degree blocks to the exact original piece.
A reported row \((\text{clock class},m,j,\deg H_j/j)\)
counts irreducible factors of degree \(j\), multiplicity
\(m\) in \(\overline{\mathcal N_\sharp}\), without extracting
their individual polynomials. No member of a repeated or
clock-bad block is replaced by a conjectural lift. All
blocks are covered by exact reconstruction and the
multiplicity-weighted degree sum 6360. Only the degree,
multiplicity, class, count and coverage data are printed.

The [separate resource plan](LIMITS.md) limits a check if it
is later authorized. There is no K/role arithmetic, no
equal-degree factorization, no root or extension field
construction, and no modular parameter exclusion.

~~~sh
sha256sum -c SHA256SUMS
bash census.sh
~~~
