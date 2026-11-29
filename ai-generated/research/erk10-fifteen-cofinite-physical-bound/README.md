# An effective prime bound for the fifteen-stage ERK10 curve

**Theorem.** For every prime `p≥845280` passing the [explicit geometric sieve](../erk10-fifteen-cofinite-ramification/README.md) and not dividing the [explicit physical integer V](physical-vertical.hex), a strict 15-stage exact-order-ten tableau exists over `F_p` and lifts to `Z_p` and every `Z/p^e`. The same conclusion holds **unconditionally for every prime `p ≥ 2^606989`**. The huge absolute cutoff is intentionally distinguished from the much smaller good-prime cutoff. Neither asserts a rational tableau or resolves the remaining exceptional primes. The [bounded small-prime packet](../erk10-fifteen-bounded-regular-lifts/README.md) handles every prime from 13 through 199 without relying on either large-prime condition.

The proof applies the [genus-259 curve](../erk10-fifteen-cofinite-ramification/README.md) and its [generic physical tableau construction](../erk10-fifteen-cofinite-origin/README.md); the new ingredients are a bound for the boundary of the **actual** 15-by-15 physical tableau and explicit vertical exclusions that ensure its formulas do not collapse in a different characteristic.

## Bounding the poles of the full tableau

Work with the nine raw clock variables `(a,b,c,d,e,f,g,h,R)`. [height.py](height.py) propagates exact rational function expressions in these variables throughout the regular physical decoder. The test place `t=0, p=167` is already [matched entry-by-entry](../erk10-fifteen-cofinite-origin/exact.txt) against the characteristic-zero dyadic reference field. It selects the same regular Mobius and host alternatives and a nonsingular set of rows for each linear solution. An indicated nonzero value there proves the chosen pivot is nonzero generically in characteristic zero.

The symbolic representation is a rational scalar times integer powers of named **polynomial** atoms. Products add exponent vectors. For sums, pull out the componentwise minimum of the two exponent vectors; the residual sum has nonnegative exponents, so it gives a new polynomial atom. Its polynomial degree is at most the larger monomial degree. Negative entries in the shared part are retained, not discarded. Each linear solve uses a nonsingular square minor selected at the test place, with exact Cramer's formulas. For each determinant, factor common monomial powers first across rows, then across columns, omitting only structurally zero entries. This leaves a polynomial matrix. A subset dynamic program gives the maximum sum of polynomial degrees along a nonzero matching, bounding the determinant degree without supposing terms fail to cancel. These are formal upper bounds, valid even if there are extra factors or cancellations in the curve function field. The scalar test place selects pivots; it is not used to estimate any degree.

For the final physical inputs `(A,b)`, the ledger contains **76** distinct possible denominator atoms of total-degree sum 1712; one is a harmless degree-zero factor which is retained in the vertical sieve. Input poles and numerator degrees, not intermediate solver pivots, bound the points where the resulting rational functions cannot extend.

Use the six variable groups `(a,b); (c,d,f); e; g; h; R`. Their joint pole divisors have respective degrees at most **624, 12, 48, 36, 36, 36**, as proved in the [clock-height note](../erk10-fifteen-cofinite-bounds/README.md). The same estimates hold in the passing characteristics by the preserved bidegrees of the curve and Cramer data. The nine variables together cost at most 792 points. For a polynomial of multidegree `(d1,…,d6)`, its poles and hence its zeros have degree at most the scalar product with these six budgets, provided the polynomial is not identically zero. Repeating the sum and determinant bounds one variable group at a time yields these totals over all denominator atoms:

```
(a,b) 508   (c,d,f) 836   e 223   g 249   h 238   R 249
```

Thus physical poles cost at most `792+624·508+12·836+48·223+36·(249+238+249)=365016` geometric points. See the [exact calculation](height.txt).

The normalized bush error is `−11 I(prod(Y−y))` on the **ten scored scalar sites** `0,1,a,b,c,d,e,f,g,h`. Combine the two head factors as `Y²−(a+b)Y+ab`; the pair of symmetric coefficients has a *joint* pole bound 624. Therefore this single polynomial expression has pole degree at most `624+3·12+48+36+36=780`, not ten times the total raw-clock bound. Once its nonvanishing is checked vertically, it removes at most 780 geometric points.

## Vertical protection and lifting

[vertical.py](vertical.py) evaluates all final denominator atoms over the whole degree-12 characteristic-zero reference algebra at `t=0`. Its multiplication table is independently constructed from the published [literal monic R,g,a relations](../erk10-fifteen-q2/literal-q2.json). In the basis `R^i g^j a^k` take the rational linear functional `L(z)=Σ z_ijk·139^i·76^j·44^k`: modulo 167 this is evaluation at the known scalar place. It is **not** treated as a ring map over the rationals or at other primes. Each of the 76 exact rational values `L(atom)` is nonzero, as is `L(bush)` from the physical reference. If a value remains nonzero modulo another prime, the corresponding tensor in that characteristic is nonzero, which is all that is needed.

The positive integer `V` contains these numerator/denominator factors, a common denominator for all polynomial, output and reference multiplication data, and the numerators and denominators certifying that at `t=0` the outer leading coefficient, discriminant, inner `1+ωd`, and the resultant of the first-root cubic and Cramer pivot remain units. The [geometric sieve](../erk10-fifteen-cofinite-ramification/README.md) also preserves the head-radicand resultant at this base point. Consequently the reference tensor is the whole fibre of the finite free monic tower on a neighbourhood of zero. Since the geometric generic tower is integral, a polynomial with nonzero image in this fibre cannot vanish in its function field (the localized tower is finite free over the base and embeds in the generic fibre). Thus all the needed denominator atoms and the bush are nonzero **as functions** modulo every passing prime, even if there is no rational point over `t=0`. The [exact integer](physical-vertical.hex) has **64,373 bits**; its unsigned big-endian SHA-256 is recorded in the [vertical replay](vertical.txt). One may test divisibility directly, without factoring it.

On the open where the rational coefficients are regular, the order identities extend identically. More concretely the tower is obtained using monic relations after inverting the outer leading coefficient and head Cramer pivot (with norms if localizing the base). It is finite free before the remaining localizations, hence torsion-free over the integral coefficient base. Thus the polynomial rooted identities with the physical denominators cleared carry over from characteristic zero, not from a finite sample. The raw moments and line coefficients not covered by the explicit polynomial ledger have only primes ≤13 in their fixed denominators.

For a simple-root lift also remove the 213 finite base sites consisting of the cubic discriminant and head-radicand resultant support (including the outer leading coefficient), plus infinity: at most `214·12` points. The head Cramer pivot has pole and zero degree at most `37·12+5·36=624`. The factor `1+ωd` costs at most `4·12=48` points. Counting possible overlaps twice is harmless. Overall the number of deleted geometric points is at most

```
365016 + 780 + 214·12 + 624 + 48 = 369036.
```

By the Weil bound, `p+1−518 sqrt(p)>369036` for all integers `p≥845280`. A surviving rational point gives the actual strict tableau and unit bush. To lift it, lift `t` to an integer, then solve the simple monic root equations for the chosen distinct outer roots and head root. The clock and final polynomial denominators stay units. There is no need to impose nonvanishing of every historical Gaussian pivot at the lifted point: the final symbolic Cramer expressions represent the physical tableau, and all the rooted equalities are rational-function identities extending wherever those expressions are regular. The same construction works in any nonzero henselian local ring of residue characteristic `p`, and CRT gives the [finite-characteristic corollary](../erk10-fifteen-cofinite-bounds/README.md).

## Size-only absolute cutoff and replay

The previous good-geometry test excludes only prime divisors of `ct·disc(Q)·Res(L,r)`, with degrees `213,9,8` and fully specified primitive integer polynomials. The Sylvester matrix for a resultant has translates of the two coefficient vectors as rows. The determinant is bounded by the product of their Euclidean norms, in turn bounded by their integer one-norms. [cutoff.py](cutoff.py) applies this both to `Q,Q′` and `L,r` and verifies

```
|ct·disc(Q)·Res(L,r)| < 2^542616,
|ct·disc(Q)·Res(L,r)·V| < 2^606989.
```

No prime at least the last power of two divides this nonzero integer. This proves the unconditional (very conservative) numerical statement, separately from the far more useful two-sieve condition at 845,280. [cutoff.txt](cutoff.txt) gives the integer inequality checks and examples. This is a mathematical result with exact arithmetic replay, not an end-to-end formalization of the geometric or degree arguments.

From this packet in the complete research tree:

```sh
python3 -B height.py
python3 -B vertical.py --exact --primes 167 845287 1000003 1000000007
python3 -B cutoff.py
```

The first two accept an explicit research root (positional for `height.py`, `--research` for `vertical.py`). The last uses the adjacent frozen degree and ramification packets. No prime-range sweep or factorization of the exceptional integers is involved.
