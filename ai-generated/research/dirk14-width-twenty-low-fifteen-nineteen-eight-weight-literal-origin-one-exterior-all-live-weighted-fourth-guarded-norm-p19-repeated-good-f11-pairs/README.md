# The repeated-good f11 role pairs and their first derivatives

**Gate A verified; Gate B unrun.** This is only the one degree-eleven
residue parameter factor in the earlier-ghost, all-live,
first-weighted-fourth real DIRK14 width-20 chart, as in the
[verified f11 preflight](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f11-type-preflight/RECEIPT.md).
The septic factor degrees over the selected parameter field are
\(1,1,2,3\). The untouched complement still has degree 666, and
the complete retained support has degree 732, including the selected
factor to power six and the separate zero-clock \(C^{12}\) factor.
Both gates verify the exact complement reconstruction from the
pinned arrays and publish those same hashes. See the
[exact Gate A receipt](RECEIPT.md) for the observed pair records. There is no fifth test,
19-adic lift, stage-bound change, or parameter exclusion here.

## Gate A: a minimal deterministic field and only 88 actual pair ranks

Let \(k=\mathbb F_{19}[t]\) be the pinned degree-eleven parameter
field, \(q=19^{11}\), \(g_2(Y)=Y^2+A Y+B\) the pinned quadratic,
and \(g_3(Y)\) the pinned cubic. Their joint splitting degree over
\(k\) is the least common multiple of 2 and 3, namely 6. Reduce
\(g_3(Z-Y)\) by the monic \(g_2(Y)\) to \(U(Z)+V(Z)Y\), and set
\begin{equation}
      P_0(Z)\coloneqq U(Z)^2-A\,U(Z)V(Z)+B\,V(Z)^2 .
\end{equation}
Its six roots are \(\alpha_i+\beta_j\), a quadratic root
and a cubic root each. They are distinct: equality of two such
sums places each difference in \(k_2\cap k_3=k\). The respective
traces are zero because the differences are between Frobenius
conjugates, and 2 and 3 are units. The \(q\)-Frobenius acts
transitively on the six pairs. Thus \(P_0\) is irreducible over \(k\).

If the coefficients of \(P_0\) all lie in \(\mathbb F_{19}\), set
\(e=1\) and \(P(Z)=P_0(Z-t)\); otherwise set \(e=0\) and \(P=P_0\).
In the former case the degree-five coefficient changes by \(-6t\),
so some coefficient of \(P\) is outside \(\mathbb F_{19}\) in
either case. The coefficientwise 19-Frobenius orbit of \(P\)
has length eleven. Its eleven conjugates are pairwise distinct
irreducibles over \(k\); Frobenius is transitive on the factors
and its eleventh power transitive on each factor's roots. Hence
their product is a monic degree-66 absolute irreducible. Check
prime-field coefficient descent and independently verify the
ground irreducibility by \(Z^{19^{66}}=Z\) modulo the product,
with gcd 1 at the proper prime-divisor indices \(6,22,33\).

Construct only this absolute field in addition to \(k\). Let \(\lambda\)
be its fixed generator. Write \(P(Z)=\sum_i c_i(t)Z^i\) in the
pinned parameter basis. Recover \(t\) from the linear gcd of
\(f_{11}(T)\) and \(\sum_i c_i(T)\lambda^i\): distinctness of the eleven
conjugates gives exactly one compatible parameter root. Recover
\(\alpha\) from the linear gcd of \(g_2(Y)\) and
\(g_3(\lambda-e t-Y)\); the distinct-sum argument gives exactly one
compatible pair. Set \(\beta=\lambda-e t-\alpha\). The two linear
roots and the \(q\)-Frobenius orbits of \(\alpha,\beta\) are the
seven labels. The source verifies the two gcds, the exact monic
hull reconstruction, seven distinct nonzero labels, and the
Frobenius permutation \((2\,3)(4\,5\,6)\) on zero-based indices.
It performs no root scan or factorization in a splitting extension.

A role \((r,u;\{a,b\})\) fixes \(r,u\) individually and fixes only
the unordered two-set. Under the nontrivial \(q\)-Frobenius powers
1, 2 and 3 the numbers of fixed roles are 2, 12 and 80: one
has respectively 2, 4 and 5 fixed labels to choose \(r,u\) from,
and may choose the available invariant pairs. These counts and
the total 420 give \(2,5,26,55\) orbits of lengths \(1,2,3,6\).
The source certifies the complete integer-label partition and
evaluates the pair only at the 88 least representatives.
The original polynomial forms and guards are equivariant under
Frobenius and symmetric under the swap of \(a,b\). No real
inequality or choice of actual chronology is transported.

Use the original-diagonal homogeneous \(M,F\) and polynomial guard
from the [pinned two-cubic source](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight/README.md).
For each representative compute the padded Sylvester rank and
determinant and independently check the projective common divisor
by the ordinary finite gcd and the common infinity multiplicity
\(\min(3-\deg M,3-\deg F)\), ignoring an identically zero input in
that minimum. For two nonzero binary cubics with common divisor
of degree \(k_0\), the kernel of the six multiplier columns consists
of the two relatively prime complementary forms times one form
of degree \(k_0-1\), with opposite signs, so its dimension is
\(k_0\). A single zero input gives rank three and the other whole
cubic; two zero inputs give rank zero and the full projective line.
Check the matrix corank against these branches.

A finite gcd's radical is split by its gcd with the actual reduced
guard, retaining both factors, the original finite gcd with
multiplicity, and the guard itself. For an identically zero guard
the complete finite radical stays in the guard-zero component.
At infinity no affine guard evaluation is presumed. The surviving
records contain all image slots, their actual finite forms and
infinity flags and are emitted before any mass inconsistency stops.
No role is discarded merely because a guard vanishes after reduction.

## Gate B: first derivatives only after a separately pinned pair receipt

Gate B has no default or combined mode. First run and audit Gate A
separately. A later canonical receipt packet must include the literal
Gate A stdout as `expected.txt`, its literal empty stderr as
`expected.stderr`, and unchanged source plus wrappers in its
`SHA256SUMS`. The jet entry point requires both the externally
approved receipt manifest SHA-256 and the approved literal stdout
SHA-256. It verifies every manifest entry and the literal streams
before constructing the field. The unrun draft has no such receipt
files and cannot authorize the second stage.

Reuse the pinned field, verify the hull/embedding, and read the exact
vanishing-role records from Gate A. Recompute only those pairs to
validate their coefficient and guard records; there is no new
88-pair matrix scan. Since the residue hull remains simple, its
labeled clock derivatives at formal parameter \(t\) are
\[
  \dot w=-J_6(w)/(J_7'(w)+tJ_6'(w)).
\]
The denominator is a verified clock unit. The implementation
substitutes the dual clock values into the same actual \(M,F\)
source at \(D=0,1,2,3\); the Vandermonde is invertible in
characteristic 19. Reconstruct the full padded cubic jets,
check the constant-in-parameter part against Gate A, and check
both jets at \(D=4\) independently of interpolation. The formal
diagonal variable is not a choice of actual \(D\).

The first derivative of the padded determinant is the sum of six
determinants with one row replaced by its derivative. No inverse
of a singular Sylvester matrix or reduced guard is used. A
nonzero derivative gives order exactly one. Otherwise the order
is at least the maximum of two and the corank: constant row
elimination makes as many rows divisible by the formal parameter
as that corank. Dividing the raw resultant by its paid clock factor to obtain the
normalized role affects neither order nor whether its first derivative
is nonzero, since that divisor is a residue unit on this good grid.

The pinned multiplicity-six product and separability give
\(\sum_O |O|\mu_O=6\) over vanishing orbits, with finite formal
orders \(\mu_O\). The S1 split also needs at least two individual
roles. Gate B enumerates all remaining nonnegative integer
order assignments after charging the derivative/rank lower
bounds and fixes simple roles at exactly one. If more than one
assignment fits, all are kept. These are formal orders of vanishing,
not 19-adic valuations or information about a characteristic-zero
lift of any pair. Infinity and all finite guard-zero cases from
Gate A remain exactly as recorded.

## Caps and reproducibility

Each separately reviewed gate would have a hard **30-second**
arithmetic cap and one process. Gate A uses one parameter field of
degree 11, its one deterministic absolute field of degree 66,
66 ground Frobenius steps, two linear gcd recoveries, exactly
88 padded pair ranks/determinants and 420 cheap integer-label
coverage slots. Gate B uses the same field, at most six vanishing
representatives, at most 30 dual diagonal evaluations and at most
36 replacement-row determinants. No additional parameter field,
fifth companion, root lifting, or guard-based exclusion is present.
A failed certificate is a diagnostic; all assigned residue support
including the zero-clock and other parameter factors remains.

~~~sh
sha256sum -c SHA256SUMS
# Gate A, only with its own grant:
bash pairs.sh
# Gate B, only from a verified Gate A receipt and a separate grant:
bash jets.sh <approved-pair-manifest-sha256> <approved-pair-stdout-sha256>
~~~
