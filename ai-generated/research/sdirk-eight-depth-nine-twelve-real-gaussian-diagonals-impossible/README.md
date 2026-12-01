# Twelve explicit positive diagonal values are impossible at width ten

Let j(s)=4s³−12s²+3s+2 and L(t)=70t⁴−140t³+90t²−20t+1. None of the **twelve different positive real numbers**
```
γ = ξ/(1+2r),      j(r)=0,  L(ξ)=0
```
can be the common nonzero diagonal of a lower triangular, ordinary order-at-least-eight, width-at-most-ten tableau. In fact the exclusion holds over every characteristic-zero field for every root of the original eliminant below. Neither a deficient calibration nor any extra clock coincidence is assumed. Other real diagonal values, ten-stage existence and the global minimum 10–11 remain open.

The primitive integer s-resultant of j(s) and L(γ(1+2s)) is the polynomial D₁₂(γ) with ascending coefficients
```
[1, −180, 11250, −343740, 5921910, −61948800, 407646000,
 −1701000000, 4433486400, −6943104000, 6096384000, −2667168000, 444528000].
```
Its degree 12 is preserved in the irreducible reduction at 47. Its original rational Sturm sequence has 12 sign variations at −∞ and zero at +∞. The cubic changes sign in (−1/2,0), (0,1), (1,3); these are all its roots and every 1+2r is positive. L has the four shifted Gaussian nodes in (0,1). Thus D₁₂ singles out exactly the displayed twelve positive real numbers, without any numerical root choice.

## Divide only the actual forbidden lines, in the original field

The [forced full active chain](../sdirk-eight-width-ten-full-active-chain/README.md) and [normalized end laws](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md) give two distinct first shifts u,v. At both ends s, s−1, s−2, β=1+2s−s², k=4s−β(2−s), and j(s) are nonzero; in particular the individually nonzero third normalized defect is −βj/k. The original clock and even-Legendre Segre polynomials S,G of ratio bidegrees (18,18),(15,15) vanish at the actual ordered pair.

Work in K=ℚ[γ]/D₁₂, for its named generator. The original gcd in K[s] of j(s) and L(γ(1+2s)) is **s−r**, with its exact r in [controls.json](controls.json). In K[u,v] the entire specialized G has the two true factors
```
G(γ,u,v) = (u−r)² (v−r)² G*(u,v).
```
The code performs all four monic synthetic divisions with zero remainders in K, not in a residue field; G* has bidegree (13,13). Both factors can be removed: u=r or v=r would set the genuine corresponding j to zero. No claim that every physical u avoids the *residue* r is needed or used. The common numerical denominator of all power-basis coefficients of G* is 8278134905049030, a unit at both proof primes. Without this original-field removal the raw 540-degree projection has repeated residues with lost quartic rank and would not give this proof.

## Test all surviving pairs, with every required residue divisor paid

For any root γ identify its generated field with K by its indicated generator. Use either of the following distinct named places of that field; each is enough for **every characteristic-zero embedding**, irrespective of where a chosen real embedding orders the roots. The D₁₂-leading coefficient is a unit and the named root is simple. The place extends to an algebraic overfield carrying the tableau. The two padded coordinate resultants of S,G* have degree at most 18·13+18·13=468, both attain that degree at the tested place, and are squarefree there. All their integral coefficients are defined after only unit localizations. The unit leading terms make both true u and v integral at an extension of the selected place. For every finite irreducible u-factor, retaining both original v-degrees 18,13, the monic v-gcd is linear. Thus the following list covers **all** possible specializations; it does not omit a singular original point that might meet an eliminated residue line.

| p | γ | forbidden r | all u-factor degrees |
|---:|---:|---:|---|
| 1087 | 878 | 1034 | 4,4,14,14,113,113,206 |
| 1093 | 29 | 980 | 2,2,2,2,2,5,5,5,5,6,55,55,156,166 |

In the full field of each listed factor (not merely some linear roots) the one-end guards, u−v, first clock cofactor J₀ and the quartic calibration cofactors q₀,q₁ are units. Hence the actual forward dimensionless fourth X=J₁/(γJ₀) and B=q₂/q₁ are both integral and forced modulo that place. The [original fourth equation](../sdirk-eight-depth-nine-finitely-many-tableaux/README.md#once-the-ratios-are-fixed-there-are-at-most-three-ordered-fourth-clock-pairs) at these forced values is nonzero on every factor; the Chinese-remainder combination is coprime to the full 468-degree coordinate resultant. This disproves any original tableau without a comparison of raw weights across orientations.

**Replays:** with python-flint 0.9 and SymPy, `python3 -Bu certify.py`, `python3 -Bu direct.py`, `python3 -Bu kernel.py`. The second rebuilds the original D₁₂ by 13 full integer sections, the original clock and quartic from literal rooted rows and actual three-site interpolants, then divides the two forbidden factors afresh at each place. It compares the entire 468-degree coordinate projection by 469 properly padded ordinary sections and independently uses true fourth tap adjugates and a separate quadratic clock wedge over every residue component. `python3 -Bu stock.py LEAN FRESH_DIRECTORY` checks the [module](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineTwelveRealGaussianDiagonals.lean) and a public consumer on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. It kernel-checks the two losslessly packed full Bézout identities, not the source-level tableau theorem.
