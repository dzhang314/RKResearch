# The two independent fourth calibrations cannot both lose rank on a full chain

Over any characteristic-zero field let a common-nonzero-diagonal, lower triangular, ordinary order-at-least-eight tableau have at most ten stages and an actual nine-edge path. **At least one of its two original three-by-four calibrations has rank exactly three**: the determinant clock pencil (J), or the Legendre interpolation coefficient matrix (Q). This does not assert that one designated calibration is always regular, exclude the full-chain sector, or change the unrestricted real width interval 10–11.

The [full-chain exclusions](../sdirk-eight-depth-nine-fourths-avoid-own-initial-triples/README.md) give all ten nowhere-zero quadratic defects and two unequal initial shifts u,v, neither 0,1,2. The [clock pencil](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md) annihilates the finite fourth pair (1,a,d,ad); the independent [quartic calibration](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md) annihilates its true nonzero scaled coefficient vector. A rank loss means **all four** signed maximal minors of that specific matrix vanish. No pivot of either matrix is divided by here.

## A complete projection covering every common rank loss

Let σ=u+v and π=uv. Use (H_0,\ldots,H_3) from the [symmetric clock minors](../sdirk-eight-depth-nine-rank-loss-three-vertical-curves/README.md). These are physical equations at rank loss, not isolated points selected from their plane gcd. For the four original already-cleared quartic minors divide numerical content and **only** factors from γ,u,v and the respective β(s)=1+2s−s², k(s)=4s−β(s)(2−s), j(s)=4s³−12s²+3s+2. All are nonzero on the true all-dirty chain (the proof of the k guard and the third actual defect are in the quartic reference). Original repeated exact polynomial divisions, not a modular factorization, give (q_0,q_1,q_2,q_3) of tridegrees (6,8,3), (6,3,8), (10,5,8), (10,8,5); the first two exchange, as do the last two. Transform the symmetric sums and the differences divided by the genuine unit u−v to primitive (E_0,E_1,E_2,E_3) in (γ,σ,π). Their degrees are (6,8,5),(6,7,5),(10,8,6),(10,7,6). We need only the first two; using fewer necessary equations does not strengthen their hypotheses.

The entire single original π-resultant of (E_0,E_1), up to numerical normalization, has factorization
```
γ³ (4γ−1) C(γ,σ) M(γ,σ),       bidegrees C=(4,3), M=(52,28).
```
Unlike deleting a common plane gcd, this product necessarily vanishes for **every** genuine point with both ranks lost, including isolated points or coefficient drops. Strictness removes γ=0. The [independent all-rank quarter-diagonal theorem](../sdirk-eight-depth-nine-quarter-diagonal-impossible/README.md) removes 4γ−1. For both remaining surfaces form the four complete original π-resultants
```
R0=Res(E0,H0), R1=Res(E1,H0), R2=Res(E0,H1), R3=Res(E1,H1).
```
After constant normalization these have bidegrees (134,72), (134,63), (192,96), (192,84). For Z=C or M, all four (A_i=\operatorname{Res}_\sigma(Z,R_i)) are necessary univariate γ equations. At a finite common root the padded Sylvester matrix is singular, regardless of loss of leading degree, first in π and then in σ. Both input and intermediate axes retain their verified degrees at the chosen control primes. Only the diagonal remains to be specialized.

## Small curve C

Full original integer interpolation reconstructs the first outer polynomial of degree **662**, exact order **26** at γ=0 (nominal outer bound 690). At 1009 and 1013, the actual strict first polynomial retains both its leading and constant coefficients. With all three other **raw** companion polynomials the reduced common gcd is 1 at each place. Thus no nonzero characteristic-zero diagonal can lie over C, even if a clock or ratio has a pole at such a place.

## Main curve M: original zero and infinity pay the large first projection

Let (A_0=\mathrm{Res}_\sigma(M,R_0)). Its **original** order at zero is 310; its degree is exactly 7394. We describe how these are proved without treating the observed finite-field degree as an original upper bound.

At zero use t=γ; at infinity use t=1/γ and integer Laurent coefficients, so negative exponents are allowed. For (F(t,X)=\sum f_j(t)X^j), write (v_F(s)=\min_j(\operatorname{ord}_t f_j+js)). For a slope where multiple exponents attain the minimum, the initial σ-polynomial consists of those terms' leading coefficients, after removing its monomial factor. Its degree counts all nonzero initial roots with multiplicity. Equivalently pass to the algebraic closure of the Laurent series field and factor M: initial forms of a product are products, giving the stated counts and roots. The resultant order is
```
degσ(R0) · ord_t(lcσ M) + Σ over all 28 roots ξ of M of ord_t R0(t,ξ).
```
If an initial root of M at slope s is not a root of the initial R0, its order contribution is exactly v_R0(s). For each common nonzero irreducible factor f we instead put σ=t^s(α+w) in **both original** polynomials, work in ℚ[α]/f, clear fractional exponents by a ramified uniformizer if needed, and remove their respective exact lowest t powers. For the roots approaching this α the new w has positive valuation. The new positive-slope edges account for every root of M with that initial α: the implementation checks their total equals the exact multiplicity in the original M initial. Each new pair of initial polynomials has gcd one over the original number field, so no hidden further order is possible. No branch at infinity is counted by its finite limit value.

| place | first-slope triples (s, count, baseline R0 order) | baseline including leading coefficient | additions from all common initial factors |
|---|---|---:|---|
| γ=0 | (−1,7,−53), (0,21,6) | 259 | slope −1: (4X−3) +12; slope 0: (X−4) +15, (3X−8) +6, (X³−9X²+24X−19) +18 |
| infinity | (0,25,−134), (1,3,−116) | −7442 | slope 0: (4X²+X−2) +12, (2X³−8X²+X+2) +18; slope 1: (X+1) +18 |

Thus the valuations are 310 and −7394. All additions include the degrees of the residual fields. [full-exact.txt](full-exact.txt) records every translated multiplicity and valuation. For example at zero the initial α=4 has two branches of translated slope 1/2 and R-order 9/2 and one of slope 1 and order 6, giving 15. At infinity the common quadratic and cubic each have one slope-one branch per conjugate with R-order 6. The calculations use exact rational quotient-field Euclid, not numerically isolated roots.

In the **original** ring both M and R0 vanish at γ=1/6,σ=4 (also true for R1,R2,R3). Thus 6γ−1 divides the original A0. It occurs with multiplicity one at the two degree-preserving places. The [independent all-rank sixth-diagonal theorem](../sdirk-eight-depth-nine-sixth-diagonal-impossible/README.md) permits removing it from the actual diagonal equation. By Gauss's lemma the strict first polynomial (A_0/[γ^{310}(6γ−1)]) has integral coefficients after harmless constant normalization and degree **7083**. At 1009 and 1013 its nonzero leading and constant terms survive; the raw outer degrees there are 7394,6926,10232,9608. Its entire gcd with the other three raw companions is one at each place. No division by a constant-clock residue, field embedding, quartic cofactor, or estimated order is used.

In either case, the first nonzero original strict projection proves that any physical γ would be algebraic. Its two unit extremes make both γ and its reciprocal integral over the selected local base and allow extension of that place to its field. The reduced root would annul all four displayed polynomials, impossible by the complete Bézout identity. Integrality of any uneliminated tableau coefficient is not assumed. Consequently both C and M are impossible and the claimed rank alternative follows.

## Independent replays

Run `python3 -Bu certify.py`, then `python3 -Bu kernel.py`, for the primary log (python-flint 0.9.0). Run `python3 -Bu direct.py` for the separate [direct log](direct-literal.txt). The latter uses literal rooted-word clock minors, a separate physical Legendre interpolant, exact bivariate π-resultants on complete positive integer γ-sections, and independent recovery of all intermediate coefficients. It reproduces all sixteen proof-place outer polynomials. As a third control, p=12503 permits evaluating every entire outer determinant on the base field: 691–961 points on C and 7,029–10,369 points on M, through each nominal γ degree with proper padding. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineNoDoubleRankLoss.lean) certifies four full finite-field Bézout combinations by integer no-carry identities. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` tests its public consumer. The rational-calibration and valuation proof is source-level, not an end-to-end native HasOrder theorem.
