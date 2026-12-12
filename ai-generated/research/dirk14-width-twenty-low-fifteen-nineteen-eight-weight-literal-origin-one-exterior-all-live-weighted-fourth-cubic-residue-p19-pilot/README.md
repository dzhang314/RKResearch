# A bounded cubic-parameter residue exclusion at 19

This pilot concerns only the order-fourteen, width-twenty, early-ghost real
chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary
weights, a literal weighted origin, one ordinary weighted exterior
singleton, a noninvariant \(F_6^0\), an all-live first-three proper prefix,
and the first weighted nonorigin raw at the fourth proper debut. Its actual
fourth diagonal \(D\) satisfies the two marked/first-adjoint cubics \(M,F\)
of the [checked two-cubic packet](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight/README.md).
The third proper raw is distinguished. The order of the other two early
roles does not affect a root test.

The replay checks **exactly 16** parameter Frobenius orbits, including every
degree-three critical parameter orbit and the first needed ordinary orbits
in a fixed order. It does not test all cubic parameters or change an
unrestricted stage bound. The recorded normal and direct runs matched exactly; the consequence is stated below.

## 1. Candidate residue field: no conjectural factor choice

Let \(\theta\) have degree exactly three over \(\mathbb Q\) and let
\(K=\mathbb Q(\theta)\). The [projective nineteen theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete/README.md)
excludes a pole at **any** place over 19 as well as any prime-field residue.
The [square-free quadratic theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-squarefree-quadratic-complete/README.md)
and [separate repeated quadratic theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-quadratic-double-residue-complete/README.md)
exclude all degree-two parameter residues at such a place. For each nonarchimedean
place above 19, the residue degree \(f\) is at most three, and now
\([\mathbb F_{19}(\bar\theta):\mathbb F_{19}]=3\). The identity
\(\sum_{v\mid19}e_v f_v=3\) proves that there is one place with \(e=1,f=3\).
In particular \(\theta\) is integral at 19 and its monic degree-three
minimal polynomial has 19-integral coefficients. Its reduction is irreducible:
it has \(\bar\theta\) of degree three as a root. This is **not** a claim about
integrality of the actual diagonal \(D\), or a fixed irreducible three-degree
factor of any earlier parameter norm.

The eligible residue orbits are exactly the
\((19^3-19)/3=2280\) monic irreducible cubic polynomials over \(\mathbb F_{19}\).
For a cubic, testing absence of roots in the prime field is an exact test
of irreducibility. Use the identifiers \((a,b,c)\) for \(T^3+aT^2+bT+c\)
in lexicographic integer order. The pilot includes all critical cubic
identifiers (§2) and the lexicographically first remaining identifiers
until the total is 16. There is no assertion that the pilot selector
includes the minimal reduction of an arbitrary hypothetical real tableau.

## 2. Critical parameter census and true residue-root lifting

Let \(G=J_7,H=J_6,C=G'H-GH'\) in residue characteristic 19, and write
\(W_T=G+TH\). The fixed leading coefficients of \(G,H\) are units; the
code checks their degrees, coprimality and the square-freeness of \(G,H\)
in this characteristic. Thus \(C\) has degree 12, and it has no common
root with \(H\). At any root \(x\) of \(W_T\) one has
\(C(x)=W'_T(x)H(x)\), with \(H(x)\ne0\). Hence the critical parameter
polynomial can be computed either from \(\operatorname{Res}(W_T,W'_T)\)
or from the determinant of multiplication by \(W_T\) on
\(\mathbb F_{19}[X]/(C)\). These two are proportional as polynomials:
the product formula gives
\(\operatorname{Res}(W_T,C)=\operatorname{Res}(W_T,W'_T)\operatorname{Res}(W_T,H)\),
whose second factor is a nonzero constant, and monic normalization of
\(C\) introduces only a constant. The direct determinant has order 12
and is affine in \(T\) entrywise, so the degree is at most 12. Both modes
evaluate at 13 distinct prime-field arguments, check at one extra point,
and factor the monic result, keeping the complete factor/multiplicity
census. In particular there are at most four critical cubic identifiers.
None is dropped merely because it is repeated or is outside the ordinary
lexicographic fill.

Fix any one selected parameter residue. The monic hull is integral at the
given place, and reduction preserves seven factors with multiplicity.
After extending to the actual splitting field, its seven actual distinct
proper roots are integral, and their reductions match the multiset of
seven residue lifts, not necessarily the set of seven distinct values.
This follows by reducing the actual monic product, with no separability
assumption on the reduction. No proper residue root is zero:
\(W_{\bar\theta}(0)=-8+7\bar\theta\ne0\) since the parameter has degree
three. There is no hull point at infinity at these places because its
leading coefficient is a unit. This does not exclude an infinity point
for the diagonal.

For each parameter, split the hull in a field of absolute degree
\(3m\), with \(m\) the least common multiple of the relative factor degrees.
The partitions of 7 give \(m\le12\). Check the entire factorization and
the relative \(19^3\)-power Frobenius cycles; retain every repeated root
as separate index slots with identical values. A four-role selection
\((r,u;\{a,b\})\) uses four distinct **indices**: fourth \(r\),
third \(u\), and the other two early indices unordered. There are
\(7\cdot6\cdot\binom52=420\) slots per parameter even when values
coalesce. The complementary three index slots are the possible fifth
roles. The fifth proper label is a hull root because its proper retained
debut is a debut of an ordinary weighted class, whether or not that
physical raw carries its weight.

Relative Frobenius acts on equal-value tagged copies by retaining the
copy number when transporting its residue value. It fixes the parameter.
The tests below are unchanged under that field equivariance, even if
reordering the unordered pair changes the sign of a cleared factor.
Thus grouping the **residue** role slots into its exact orbits preserves
the covered count. This does not use any actual Galois transitivity or
ordered automorphism of the real tableau, and does not identify distinct
physical stages.

## 3. Fifth linear test with exact clearing before any specialization

Use original times. Put \(\tau(X)=\prod_{s\in\{a,b,u\}}(X-s)\),
\(v(X)=XJ_6(X)\), \(E(X)=X(X-r)\tau(X)\) and
\(P(x;e)=E(x)(x-e)\). For \(j=0,1\), define
\[
 I_{j,s}(e)=\int_0^s x^jP(x;e)\,dx,\qquad
 U_{j,s}=v(r)I_{j,s}-v(s)I_{j,r},\qquad
 T_j=\sum_s\overline\omega_s\,U_{j,s}\prod_{t\ne s}(e-t).
\]
The genuine fifth scalar identity is \(L=U_{0,e}T_1-U_{1,e}T_0=0\):
this is the [verified fifth calibration](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-calibration/README.md#3-the-fifth-two-scalar-probes-give-one-linear-equation).
Restoring original time multiplies that equality by \(r^{19}\):
\(v\) gains \(r\), its paired primitive gains \(r^{j+7}\), and \(T_j\)
has two further powers. The \(\overline\omega_s\) multiply the original
Hermite normal by the single, nonzero characteristic-zero factor
\[
 \mathcal D=\left(a b u\,(a-b)(a-u)(b-u)\right)^3 .
\]
No volume or sign of the actual scalar quadrature is needed.

In detail, for given early \(s\) and the other two labels \(v,w\) in their
original index order, put \(t_1=(s-v)(s-w)\), \(t_2=2[(s-v)+(s-w)]\),
\(B_s=2t_1+s t_2\), and \(U_s^*=\mathcal D/(s^3\tau'(s)^3)
=(-1)^i v^3w^3(v-w)^3\) for index \(i=0,1,2\) of \(s\). The expression
on the right is its polynomial definition. The original (unscaled)
cleared Hermite cardinal is
\[
 \overline H_s(X)=U_s^*\,X^2(X-v)^2(X-w)^2
                         [\,s t_1-B_s(X-s)\,].
\]
It is exactly \(\mathcal D H_s\) on a distinct actual role: the
uncleared basis has normalization \(V_s(s)=s^2\tau'(s)^2\) and
\(V'_s(s)=s\tau'(s) B_s\). Therefore
\(\overline\omega_s=\overline H_s(r)-D\overline H'_s(r)\).
Normal mode evaluates the equivalent expanded coefficients from the
parent homogeneous normal; direct mode differentiates the displayed
cardinal before evaluation. Both are polynomial expressions in the
four role values, even if some of them coincide after reduction.

As a polynomial in \(e\), \(L\) has degree at most 11 and is affine in
\(D\). The exact monic factor \(E(e)=e(e-r)\tau(e)\) divides both diagonal
coefficients. At \(e=0,r\), both \(U_{j,e}\) are zero. At \(e=s\) early,
only the \(s\)-summand in each \(T_j\) can survive, and the cross-product
cancels. These are formal coefficient-ring identities, before any labels
are specialized, so the polynomial quotient commutes with specialization
even if multiple factors later have the same value. At a genuine fifth
role this product is nonzero, justifying the necessary quotient identity
in characteristic zero. No residue inverse of \(\mathcal D\), \(E(e)\),
\(v(r)\), the fifth head, or any actual nonzero guard is used.

For each four-index role let \(Q\) be the complementary monic cubic,
obtained by dividing the monic hull by the four selected factors. The
selected factors include multiplicities; \(Q\) may also repeat or contain
a value already in the selected labels. Normal mode computes the quotient
\(L/E\), reduces it in the three-dimensional algebra \(k[X]/Q\), and
takes the determinant of multiplication by the result. The output \(K\)
is of degree at most three in \(D\). Direct mode instead evaluates the
three factors using exact truncated Taylor expansions. If a remaining
value \(e\) is a root of \(E\) of multiplicity \(k\), evaluate the coefficient
of \(Z^k\) in \(L(D,e+Z)\) and divide by the coefficient of \(Z^k\) in
\(E(e+Z)\). The denominator is a residue unit by the exact multiplicity.
All preceding coefficients vanish, as asserted by the polynomial
identity. A repeated complementary root is included once for each index.
Multiplication on a split algebra, including a quotient by repeated
linear factors, gives exactly that product with multiplicity. Hence both
modes compute the same \(K\), including where a cleared test is identically
zero.

## 4. No diagonal poles or repeated finite roots silently lost

The necessary equations are the homogeneous degree-three forms in
\([d_0:d_1]\) associated to \(M,F,K\), with \(D=d_1/d_0\) in the finite
chart. An actual diagonal has primitive integral projective coordinates
after extension of the place; this applies even if \(D\) is not integral.
All three forms used here are the equations cleared in characteristic
zero, and their coefficients are integral because only fixed primitive
denominators of degrees through eight occur. No table order or rank is
asserted over the residue field.

* On the finite chart normal mode takes the successive gcds of \(M,F\)
  and then \(K\), preserving multiplicities and treating the zero gcd
  as the all-point case. Direct mode intersects the exact factor lists
  of \(M,F\), then accounts independently for the product of the three
  affine fifth factors. A zero fifth factor leaves the previous gcd
  unchanged; otherwise each linear root receives its exact number of
  factors and no larger irreducible factor can newly enter. If both
  initial equations vanish identically, the common finite set is just
  that of \(K\). A constant nonzero gcd means no finite common root.
* At infinity the order of a nonzero padded cubic is
  \(3-\deg_D\), so record the minimum among the nonzero forms. In direct
  mode the fifth order is independently the number of nonzero constant
  affine factors if none is identically zero. If all three forms vanish
  identically, infinity is unresolved as well. An infinity order greater
  than zero is not a proved finite solution, but it prevents a projective
  exclusion at that residue.
* Nonzero characteristic-zero guards may vanish at residue. The report
  keeps the guard-only and identically-zero-guard quantities separate,
  but never removes a common factor because it divides a reduced guard.
  At four distinct selected values only, direct mode independently checks
  the canonical normalized M,F,guard formulas against the homogeneous
  forms via the earned nonzero scale factors. At coalescent selected
  values it retains the same necessary polynomial M,F from the parent,
  without those normalization divisions; the independent fifth and
  root tests still apply. The direct mode also compares both whole fifth cubics,
  finite gcds and the infinity order exactly in the same splitting field.
  Its comparison does not use coordinates from another process's field.

A parameter is excluded by this pilot only if every four-index role
has no finite common root and no common infinity. A surviving role is
only a residue obstruction to this sieve, not a tableau or a root
lifting result. This distinction is essential at repeated hull values
and if all leading coefficients vanish.

## 5. Verified 16-orbit result

In both modes the monic critical polynomial factors into simple
irreducible factors of degrees \(2,10\). Therefore **no** degree-three
parameter residue at 19 has a repeated proper hull root, whether or
not the parameter is in the pilot. Together with the nonzero constant
test in §2, this verifies the simple, nonzero hull guard for any cubic
residue. It is not an exclusion of untested parameter residues.

For the 16 selected identifiers in the transcript, both modes cover
6,720 four-index roles, represented by 1,118 relative-Frobenius orbits.
All evaluated \(M,F,K\) have degree three. The first two already have
constant finite gcd; consequently the joint gcd is also constant.
There are no common points at infinity, coalescent selected values,
finite common guard factors or identically zero guards. Thus a
real tableau under the stated hypothesis cannot have any of these
16 cubic parameter residues. The remaining 2,264 of the 2,280 cubic
parameter orbits are untested. No other real rank chart or unrestricted
stage interval changes.

## Scope and operation caps

Only the selected 16 parameter orbits and a fixed 420 index roles each
before relative-Frobenius grouping (6720 in total) are permitted. Relative
splitting degree at most 12, absolute at most 36. The finite \(D\)
polynomials have degrees at most three; composition jets have truncation
degree at most four. The critical preflight uses two degree-at-most-12
formulations, 14 prime-field evaluations per mode, no expanded large
parameter polynomial, and no other prime. Each mode has a 60-second
hard cap. A hard-cap failure or any divergent count stops the pilot;
do not retry with a larger run absent separate review. Check the
coefficient/factor censuses and the role-orbit census digests
between both modes; the digests contain no choice-dependent field coordinates. The approved runs took 1.331 seconds normal and 5.329 seconds direct. Their exact common transcript is in `expected.txt`.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash pilot.sh | diff -u expected.txt -
bash pilot.sh direct | diff -u expected.txt -
~~~
