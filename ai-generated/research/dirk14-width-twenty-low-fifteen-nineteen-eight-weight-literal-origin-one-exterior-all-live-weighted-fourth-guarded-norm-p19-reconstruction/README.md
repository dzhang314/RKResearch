# Exact guarded norm reconstruction at 19 (source draft, unrun)

This draft is the genuine full-grid successor to the
[sealed 16-value and synthetic transform tests](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-preflight/README.md).
It is only for their real DIRK14 earlier-ghost, first-weighted-fourth
physical chart and the prior cubic residue grid. No new target-field
or stage-bound conclusion has been computed here.

## 1. Fixed polynomial to reconstruct

The parent proves exact divisibility of the padded marked/first-adjoint
resultant \(R\) by
\[
                 B=r^{10}(r-u)^4(r-a)^2(r-b)^2(u-a)(u-b)u .
\]
Its separate degree bounds for \(R/B\) are \(42,23,24,24\);
the common symmetric product \(\mathcal N(T)\) over 420 roles has
degree at most \(6780\), not assumed to be attained. Its coefficients
are integral at 19 and it vanishes at the true parameter in this
chart. The pinned t=0 witness has all determinants and division
factors nonzero, hence \(\overline{\mathcal N}(0)\ne0\).
The existing projective place result provides integrality of an actual
parameter at 19; the degree cap need not give a unit leading coefficient.

The [complete cubic-place proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-complete/README.md)
has exactly 2,280 cubic residue parameter orbits, square-free and
nonzero proper hulls, and no projected finite or infinity survivor.
All substituted factors of B are therefore residue units in this
specific grid. The arithmetic checks each factor; it stops with
the exact role and coefficient data if a denominator or expected
nonzero resultant is missing. No values are inferred by dividing
on any prime-field, coalescent, or projective boundary fiber.

## 2. Slice value ledgers and independent checks

The normal and direct modes each take one specified slice \(0\le i<24\).
One fixed \(\mathbb F_{19^3}\) model, exact relative hull factoring,
and cached embeddings generate the parameter list. An independently
written prime-field no-root check enumerates the same 2,280 monic
irreducible cubic identifiers. Each slice covers its exact assigned
95 lexicographic identifiers, not just 95 arbitrary parameters.
Slice zero imports the literal 16 earlier exact value records from
the pinned dual preflight; no new determinant arithmetic is done for
them. The other 2,264 identifiers are checked by both methods.

For each unordered early triple the marked polynomial and moment
data are shared. The three chronological third-label values are
then multiplied. For a relative Frobenius orbit multiply its actual
conjugate group values, checked with the represented sizes, rather
than raising one group value to its orbit length. Coordinate
restriction to the fixed cubic field uses the checked minor and
full re-embedding. The normal mode evaluates the actual padded
determinant; the direct mode independently computes the normalized
polynomials and quotient multiplication norm, pays all normalizing
unit checks, and compares the whole determinant in the same field
against the original Sylvester computation before taking the ratio
by B. Their outputs must agree literally, including the old known
coordinates and the canonical value digest. The normal and direct
code use no distinct-root hypothesis on \(D\) itself.

Raw bounds per slice are 39,900 actual role index slots and 13,300
unordered-group slots. The 67,936 grouped representatives already
counted in the complete baseline include 396 imported from the
sealed sample; the new determinant-value count is thus
\(3(67936-396)=202620\) per mode, besides the imported receipts.
All residue fields have absolute degree at most 36. Every invocation
has an independent 60-second hard cap. Do not reuse a partial or
failed slice, silently drop a nonzero-guard failure, or start
more than one approved diagnostic process at a time.

The eval wrapper writes only its two verifier entries, one header
and 95 value rows, and one exact coverage/coordinate-digest summary.
To assemble a successful paired ledger, retain bytes for each stdout
and stderr, including verifier lines, in files named by slice and
mode as follows.

~~~text
PAIRS.json
slice-00-values.stdout
slice-00-values.stderr
slice-00-direct.stdout
slice-00-direct.stderr
...
slice-23-values.stdout
slice-23-values.stderr
slice-23-direct.stdout
slice-23-direct.stderr
~~~

PAIRS.json has object keys manifest_sha256 (the actual SHA-256 of
the unchanged packet SHA256SUMS) and slices. The latter is an ordered
array with one record per i containing slice, exit_codes (both zero),
stdout_sha256 (the shared literal-output hash), and stderr_sha256
(the two empty-stream hashes). The reconstruction checks the values
of **both** complete files against these hashes, compares both stdout
bytes, and rejects a differing manifest, ID, coverage, initial sixteen
rows, group totals, or canonical value hash. It reruns the independent
eligible-ID list, so neither aggregate checks nor receipt-provided
IDs alone suffice.

## 3. Fast genuine reconstruction and independent validation

Write \(H(T)=(T^{19}-T)\overline{\mathcal N}(T)\).
The uniform cap gives \(\deg H\le6799<6858\). All 19 prime-field
arguments have prescribed zero H value, including the possible
singular original denominator argument. The 2,280 cubic representatives
and their two conjugates supply every other value. Check all
6,859 arguments are present exactly once. Use the two independently
implemented inverse techniques already checked on full-size synthetic
input: exact Bluestein polynomial convolution, with no doubled-order
root required, and independent mixed radix \(2\cdot3^3\cdot127\).
Require their complete coefficientwise equality, coefficients in the
prime field, zero terms above 6799, and exact monic division by
\(T^{19}-T\). Require the resulting \(\overline{\mathcal N}\) nonzero
with its independently known nonzero constant. As a further
independent check, evaluate the reconstructed quotient directly
at all 2,280 already supplied parameter representatives, not by
either transform, and compare the field values exactly.

The transform input holds 6,858 values at nonzero group elements.
The Bluestein input polynomial degrees are at most 6,857 and 13,714,
and the mixed-radix work bound is unchanged from the synthetic
test. The additional quotient evaluations use at most
\(2280(6780+1)\) coefficient steps, in the fixed cubic field only.
Reconstruction reports the *actual* degree and prime-field coefficient
digest; a lower degree is retained without any inference about the
unreduced leading coefficient. A missing grid argument, arithmetic
mismatch, nonprime coefficient, degree breach or unexpected zero
is an audit failure, not permission to force a result at the cap.
No root scan or degree-four check runs in this reconstruction mode.

## 4. Separately gated, optional degree-four gcd

The separate filter4.sh entry point is not called by the value or
reconstruction stages. It would consume a completed reconstruction
stdout and the exact independently approved SHA-256 of that stdout.
It verifies both the separate norm-coefficient hash and the original
grid/degree evidence. It computes
\[
 \frac{\gcd(\overline{\mathcal N},T^{19^4}-T)}
      {\gcd(\overline{\mathcal N},T^{19^2}-T)}
\]
through four successive Frobenius modular powers of degree at most
6780 (only to remove the factors of degrees dividing 2). Exact
monic quotient and square-freeness are checked. The output is only
the polynomial for possible **degree-four** factors and their
count. No factorization or root scan takes place. This separate
entry point requires its own approval after genuine reconstruction,
and is not authorized merely by a value-slice success.

## Source-only entries for subsequent verification

~~~sh
sha256sum -c SHA256SUMS
bash norm.sh values 0
bash norm.sh direct 0
# After all approved paired slices have been stored:
bash norm.sh reconstruct /path/to/paired-ledger
# Only as a separately approved stage:
bash filter4.sh /path/to/reconstruction.stdout <approved-sha256>
~~~

No arithmetic from this packet has been executed.
