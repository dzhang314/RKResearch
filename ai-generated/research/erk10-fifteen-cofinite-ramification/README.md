# Exact geometric genus and a vertical good-geometry sieve

This sharpens the [earlier 259–301 interval](../erk10-fifteen-cofinite-bounds/README.md) to **exactly 259**. It also gives an explicit finite-exception test for geometric integrality and characteristic-`p` genus of the line curve itself. It does not certify all physical tableau guards, remove their poles, give a numerical stage cutoff, or assert a rational point.

Use the earlier notations `F=F3 R^3+F2 R^2+F1 R+F0` and `H=Ns^2-4 Delta Np`. Over the algebraic closure choose the distinguished outer root `R` and order the other two. The resulting degree-six splitting curve has 36 simple base branch points and genus 49. Its quadratic extension is by a square root of `H`.

## Finishing the divisor parity calculation

* At the five ordinary zeros with resultant multiplicity six, the coefficients of the quadratic pseudoremainder `F3^8 H mod F` all vanish to order at least two. The same statement holds to order four at the single ordinary zero of multiplicity twelve. Here `F3` is a unit and the outer cubic is étale, so each of the three local branches has at least that order. The resultant valuation is the sum of these three valuations; it is exhausted by these lower bounds. All three valuations are even in both cases.
* Over a zero of `F3`, the other two roots are finite and distinct, and are units for `H`. Indeed, reduce `H` modulo `F2 R²+F1 R+F0` in the coefficient field of the degree-nine polynomial `F3`, obtaining (up to a nonzero constant in that field) `u+vR`. The finite quadratic norm numerator `F2 u²-F1 u v+F0 v²` is coprime to `F3`. The divergent root then has valuation `12-10=2` by the affine resultant identity `Res(F,H)=F3^10 prod_R H(t,R)`.
* At base infinity the leading-in-`t` homogeneous forms of `F,H` have nonzero homogeneous resultant, equivalently the data attain the full resultant degree 312. The three outer limits are finite and distinct, and each `H` has pole order 74, even.

Thus only the 162 simple resultant zeros branch in the last quadratic; each has precisely two lifts with odd valuation in the sextic. **B=324** and Riemann–Hurwitz gives **g=2·49−1+324/2=259**.

## Explicit good-geometry test in other characteristics

The final part of [ramification.py](ramification.py) constructs a positive integer `ct`, and primitive integer polynomials `Q,L,r` of degrees 213,9,8. Here `Q` is the squarefree union of the outer cubic discriminant and the primitive radicand resultant, `L` is the leading cubic coefficient, and `r` is the cleared finite quadratic norm numerator above. The construction includes the scalar content and denominators for the signed cubic and the head radicand, the nonzero integer special-value resultant at zero (hence its constant content), leading polynomial coefficients, contents of the cubic discriminant and leading-coefficient polynomial, and the denominators from the finite-root calculation. A sufficient and directly computable condition is

```
p > 13,  p ∤ ct,  gcd(Q,Q')=1 over Fp,  gcd(L,r)=1 over Fp.
```

In particular only prime divisors of the **explicit nonzero integer** `ct·disc(Q)·Res(L,r)` (and the primes ≤13) can fail this test. The integer need not be expanded or factored to test a given prime. [Replay output](exact.txt) records the exact characteristic-zero computations and the geometry test on primes 17 through 199. A rejection is not a negative stage theorem and need not indicate actual bad reduction.

Here is why the test works: the leading degrees and multiplicities in the primitive resultant are preserved, with all its distinct finite factors separable and disjoint away from their specified overlap with `L`. The binary-cubic discriminant stays degree 36 and squarefree, and its support remains disjoint from `L` (this relative scaling is also detected by the integral discriminant identity and the primitive-polynomial construction). The degree-(9,3) projective divisor of the binary cubic on the product of the two projective lines is smooth: outside discriminant zeros the projection is étale; at a simple discriminant zero there is one double root, and its local branch equation has nonzero base derivative (otherwise the discriminant would have a multiple zero). No entire fibre occurs, which would give a multiple discriminant zero. The fibre at base infinity is separable. Such a smooth divisor of positive bidegree is geometrically connected: two disjoint components of effective bidegrees can only be parallel ruling fibres, whereas the total divisor has both degrees positive. Thus the geometric cubic is irreducible. Its nonsquare discriminant gives an `S3` splitting cover, and the simple radicand norm zeros show that the last quadratic remains nonsplit geometrically. The same local divisor proof and tame Riemann–Hurwitz give genus 259 in each passing characteristic. In particular its smooth projective model has at least `p+1−518 sqrt(p)` rational points. The geometry test deliberately excludes more primes than necessary; it says nothing yet about the boundary where the open physical decoder is undefined.

Run `python3 -B ramification.py` from this packet with SymPy and the adjacent [degree calculation](../erk10-fifteen-cofinite-bounds/degree.py) present. All calculations are exact over the rationals or named prime fields.
