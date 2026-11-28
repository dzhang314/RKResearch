# A non-origin 15-stage ERK10 witness with rational outer clocks

The [compact non-origin cubic](../erk10-fifteen-nonorigin-cubic/README.md)
gives an exact, strictly explicit fifteen-stage tableau of order ten,
with a unit first failure at order eleven. The outer mesh is rational:
\[
 (c,g,R,h,f)=(1/2,2/3,1/4,19/20,22/39).
\]
The inner product \(\tau=de\) is a root of the primitive cubic
\[
 107600091571325\tau^3-32692496039640\tau^2
             -4342746664868\tau+362024293632 .
\]
This cubic is irreducible over \(\mathbb Q\), as already certified
projectively modulo \(13\). This is **not** a rational tableau
or a lower-stage-bound result.

The [real embedding analysis](REAL-EMBEDDINGS.md) gives four of these
tableaux with every stage abscissa in the step interval.

The names \(R,g,a\) on the literal's three relation arrays follow
the shared integer-verifier schema; here the actual generators
are \(\tau,d,a\), as recorded by the generator-name field.
They have monic relations of degrees \(3,2,2\).
The two quadratic discriminants both lie in the same
cubic field \(\mathbb Q(\tau)\).
The [literal](literal-tau.json) contains every exact entry of
\(A,\mathbf b,\mathbf c\) and the normalized eleventh-order bush
defect, using ascending rational coordinate arrays.
The exact construction checks the true head/contact identities,
nonlinear pairings, eight reverse raw words and physical retained
decoder. A separate streamed GMP verifier checks strictness, all
literal row sums, and every coordinate of all 1,205 rooted equalities.
The exact integer multiplication determinant of the cleared bush
numerator is nonzero modulo \(103\), proving a unit bush defect
in the rational coefficient field.

## The coefficient field has degree twelve

For the cubic field, the norms of the inner discriminant, the head
discriminant, and their product are all rational nonsquares.
Respectively, the replay uses nonsquare values \(10\bmod11\),
\(7\bmod13\), and \(2\bmod13\).
A square in the cubic field would have a square rational norm,
so the two square classes in the cubic field are independent.
The tower is a field of degree \(3\cdot2\cdot2=12\).

This is the degree of the fields of the **tableau entries themselves**,
not only of a surrounding provider field. The literal row-sum clocks
in physical rows \(9,10,14\) recover \(1-e,1-d,1-a\).
Consequently one recovers \(\tau=de\), \(d\), and \(a\) directly.

## 127 explicit prime-power specializations

Relative to the cited 61 Stepanov entries, the 130 signed-pair
entries, and the individually excluded-from-this-catalog \(17,29\)
entries, this literal gives **127 further listed prime
characteristics** through \(6000\), of which \(52\) are at most \(3000\).
This is a new explicit catalog relative to those listed data, not a
claim that these primes are disjoint from all earlier implicit field
coverage.

For each listed \(p\) all literal denominators are \(p\)-units, and
the three monic relations have a specified simple-root chain
\((\tau,d,a)\bmod p\). Lift the cubic first, then the inner
quadratic, then the head quadratic. Hensel gives compatible roots
in \(\mathbb Z_p\) and modulo every \(p^m\); the actual bush defect is
a unit at every precision. The seed table includes \(p,p^2,p^3\)
as independent arithmetic fixtures. The replay checks all 1,205
literal equations at each of those three precisions for all listed
primes. The all-power proof follows instead from exact
coefficient identities and simple-root Hensel, not from the
finite precision checks alone.

These scalar \(p\)-adic seeds give exact-order methods over
every nonzero commutative ring of exact characteristic \(p^m\)
by the canonical map from \(\mathbb Z/p^m\mathbb Z\).
They do not imply such a map when only an extension-residue
witness is present.

## Replay

From this directory:

    python3 -B nonorigin-literal.py ../erk10-fifteen-split-fixed-q-spectrum /tmp/literal-tau.json
    cmp literal-tau.json /tmp/literal-tau.json
    g++ -O3 -std=c++17 ../erk10-fifteen-q2/verify-q2-stream.cpp -lgmpxx -lgmp -o /tmp/rk-tau-verify
    python3 -B ../erk10-fifteen-q3/emit-integer-q3.py literal-tau.json | /tmp/rk-tau-verify | diff -u gmp-exact.txt -
    python3 -B degree-tau.py literal-tau.json | diff -u degree-exact.txt -
    python3 -B tau-primes.py literal-tau.json .. --limit 6000 --check --emit /tmp/tau-primes.json | diff -u prime-exact.txt -
    cmp tau-primes.json /tmp/tau-primes.json

The literal construction, complete rooted replay and prime-power
transport are exact mathematical/arithmetic results, not an
end-to-end Lean tableau certificate.
