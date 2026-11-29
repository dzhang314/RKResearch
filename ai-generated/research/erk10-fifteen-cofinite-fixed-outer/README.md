# A smaller effective curve: genus 39 and a 90,128 good-prime threshold

Fix `c=−2, d=−1/2, e=−1/1130` and vary just `f=t−1/9`. This is a **different** line from the earlier [three-moving-parameter line](../erk10-fifteen-cofinite-origin/README.md), with the same complete physical reference field at `t=0`. For all primes **`p≥90128`** passing the explicit new geometric sieve and not dividing the earlier [64,373-bit physical integer](../erk10-fifteen-cofinite-physical-bound/physical-vertical.hex), this line has a strict 15-stage exact-order-ten ERK tableau over `F_p`, lifting to `Z_p` and all positive powers. In particular the same holds **for every prime `p≥2^108453`**, without a sieve condition. The good-prime assertion is much more useful than this immense size-only guarantee. There is no new rational point or exhaustive intermediate-prime sweep.

## Geometric proof

The original signed-minor cubic, symmetric head Cramer system and entire regular physical decoder make sense before specializing the parameters. Their [constructive sufficiency](../erk10-fifteen-cofinite-origin/README.md#why-this-curve-carries-an-exact-tableau-on-an-open) therefore applies on this new line as well. The [complete nonvanishing reference](../erk10-fifteen-cofinite-physical-bound/README.md#vertical-protection-and-lifting) at the dyadic `t=0` field is unchanged.

The [exact computation](exact.txt) now gives the following bidegrees in `(t,R)`: outer cubic `(2,3)`; both first Cramer rows at most `(3,3)`, `(3,2)`; all three Cramer minors `(6,5)`; head radicand `(12,10)`. The outer binary discriminant is squarefree of degree eight, coprime to the squarefree degree-two leading coefficient `F3`. As in the [general geometric proof](../erk10-fifteen-cofinite-ramification/README.md), the positive-bidegree smooth cubic divisor is geometrically irreducible, its discriminant is nonsquare, and the sextic splitting curve has group `S3`. Its eight transpositions give `2g6−2=−12+8·3=12`, so `g6=7`.

The radicand resultant attains degree `2·10+3·12=56`. Its primitive square-free factors by resultant multiplicity now have degrees `26,1,2`, at multiplicities `1,6,12`; none meets the cubic discriminant, and the last factor is exactly `F3`. At the middle factor the pseudoremainder is coefficientwise divisible to order two and the norm valuation is six, forcing three branch valuations all two. At the two leading-coefficient sites both finite roots are units for the radicand by the quadratic remainder norm; the divergent root has valuation `12−10=2`. At infinity each valuation is `−12`. Thus the last quadratic branches only over the 26 simple resultant zeros, at two sextic points each. It is geometrically nonsplit, with `B=52`, and the final smooth projective genus is **`2·7−1+52/2=39`**.

The explicit characteristic test in [fixed.py](fixed.py) is the [same resultant/squarefree/finite-root sieve](../erk10-fifteen-cofinite-ramification/README.md#explicit-good-geometry-test-in-other-characteristics) on the new primitive polynomials, with additional integers preserving the signed cubic leading coefficient, outer discriminant and head pivot at `t=0` after re-primitive scaling. This proves the same geometric integrality and genus in every passing characteristic; no appeal to an unspecified good-reduction set is needed.

## Boundary and effective prime bounds

The full physical decoder, its Cramer choices at the reference, and its full numerator/denominator atom ledger do not depend on which line passes through the reference point. Only the clock pole budgets and horizontal degree costs change. On the new curve `f` has pole degree ≤12; each outer root `g,h,R` has pole degree ≤8 (the index-four map to the bidegree-(2,3) curve); the joint symmetric head coefficients and both head roots have pole degree ≤`6·12+5·8=112`. The other raw clocks are constant. The joint clock pole cost is ≤148. There are 76 potential polynomial denominator factors, nonzero generically in every passing characteristic by the protected degree-12 reference specialization from the [physical vertical sieve](../erk10-fifteen-cofinite-physical-bound/README.md). Regrouping their monomial degrees gives

```
clock group                 a,b     f     g     h     R     constant clocks
possible degree total       508   256   249   238   249           804
pole budget                 112    12     8     8     8             0
```

Thus physical poles cost at most `148+112·508+12·256+8·(249+238+249)=66004`. The ten-site bush expression removes at most `112+12+2·8=140` geometric zeros. At most 37 finite base sites, plus infinity, remove `38·12` points to protect the tower discriminants and leading coefficient; the head pivot costs ≤112; the inner denominator is the already-protected nonzero constant. Total removed is **66,712**.

The strictly checked threshold for `p+1−78 sqrt(p)>66712` is `p≥90128`. Hensel lifts from any surviving point stay in the guarded rational-expression domain, preserving the actual equations and the unit bush, just as in the earlier theorem. This also covers arbitrary nonzero henselian local targets of the same residue characteristic and the finite-characteristic CRT combinations.

A determinant one-norm bound on the explicit geometric exceptional integer gives `<2^44080`. Multiplying by the physical integer gives `<2^108453`, so primes at least that power of two automatically pass. For a concrete prime far below that enormous absolute value, factoring is unnecessary: reduce the known physical integer and test the explicit geometric gcds for that prime. The [replay](exact.txt) includes 90,149 and 1,000,003 as passing examples.

Run `python3 -B fixed.py` from this packet, with the adjacent predecessor packets and SymPy present. It applies the already-audited polynomial circuit for the **changed displayed line**, then recomputes its own exact resultant, valuation data, multidegrees and unrounded integer threshold. This is exact arithmetic supporting a mathematical proof, not an end-to-end formalization.
