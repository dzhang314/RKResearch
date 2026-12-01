# The initial quadratic factors cannot both vanish at depth nine

Consider an ordinary order-≥8 lower triangular Runge–Kutta tableau over a characteristic-zero field with at most ten stages, constant diagonal g≠0, and a **nine-edge active path**. Write u and v for the first normalized clock shifts at the actual forward and signed reverse ends and put β(s)=1+2s−s². Then **β(u)=β(v)=0 is impossible**. No positivity, full output support, distinct-clock, or assumed calibration-rank hypothesis is imposed. The argument includes both v=u and its other conjugate v=2−u. It does not change the real width interval 10–11.

## The reverse zero-profile column forces a second physical sink clock

Label the actual stages 0 through 9 in the path order, so every consecutive strict edge and the individual final weight b₉ are nonzero. Let C=diag(c), Y=I−C, M=Nᵀ for N=A−gI; reverse the coordinate ordering when reading local heights. With the actual initial vector b in the signed experiment, put δ′=(gI+M)Yb−Y²b/2. Its scalar profile vanishes, hence its terminal reading 1ᵀδ′ is zero. At the actual sink its entry is g²b₉/2≠0. By the [unnormalized signed grade-three identity](../sdirk-eight-saturated-signed-reverse-heights/README.md),
`(Y−gI)δ′=β(v) Mδ′`.
Thus, if β(v)=0, **some other physical stage** must have Y=g, equivalently original clock 1−g. This is an entrywise conclusion from the actual b, not a claim about pooled masses. We have not divided by a weight, assumed the additional site has a nonzero weight, or compared weights on different sites.

The [ordinary](../sdirk-eight-saturated-first-two-heights/README.md) and signed singleton laws give the actual clocks in order:
```
g, g(1+u), g(1+2u), a, c₄, c₅, 1−d, 1−g(1+2v), 1−g(1+v), 1−g.
```
The last two nonterminal sites cannot be the additional sink clock since g,v≠0. The remaining possibilities are exactly the first three, the two physical fourth clocks a,d (requiring a=1−g or d=g), or one of c₄,c₅. On β(u)=β(v)=0 both ratios avoid 0,1,2 and both local directions are regular in the [two-site sense](../sdirk-eight-depth-nine-middle-rank-exact/README.md). Its exact factorization B=OE, K=O diag(c₄,c₅) E with invertible middle restrictions O,E makes a necessary central test det(K−(1−g)B)=0, even at equal central clocks. This is distinct from the rank of the three calibration equations determining a,d.

## Exact norm on both possible ratio assignments

Use the [three bilinear pencil equations](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md), with cofactor order 1,a,d,ad. In the original field F=ℚ[u]/(u²−2u−1) substitute v=u or v=2−u. These two choices exhaust every containing characteristic-zero field, since the quadratic splits over F. Multiplying by the common scalar normalization of the source does not change the kernels. The four alternating raw cofactors have the exact common divisor g⁴. With qᵢ their quotients, S₀=(q₀q₃−q₁q₂)/g⁴ lies in F[g] and annihilates every physical g. It has degree 42 on either assignment. Only nonzero strict g powers and, in a primitive integer norm, nonzero constant content are removed. Equivalently the extra u,v shift factors of the general calibration are units on these assignments. A change of embedding is kept rather than selecting an approximate root.

For z=A+Bu with A,B∈ℚ[g], its ordinary field norm is A²+2AB−B². The exact primitive integer norm N(S₀) has degree 84 and factors as **U₅₆ U₁₄²** on v=u and **U₄₂²** on v=2−u; subscripts are degrees, each listed factor is irreducible in ℚ[g]. [controls.json](controls.json) contains their full integer coefficient vectors in ascending order. The following table lists original-field tests whose integer norms are each coprime to the indicated factor:

| Assignment and diagonal factor | Seven tested polynomials |
|---|---|
| v=2−u, U₄₂ | q₀; the three early hits; the two calibrated fourth hits; the calibrated middle determinant |
| v=u, U₅₆ | The same seven, computed separately on this assignment |
| v=u, U₁₄ | J; the three early hits; the two unordered fourth-hit tests; the unordered middle determinant below |

Here the early polynomials are 2g−1, g(2+u)−1, g(2+2u)−1. In the first two rows q₀ is therefore a genuine unit on the entire candidate fiber; the true a,d are q₁/q₀,q₂/q₀, respectively. The fourth tests are q₁−(1−g)q₀ and q₂−gq₀. In the middle determinant multiply the second basis vector on *each* side by q₀ to clear these divisions; this scales the determinant by q₀². The cofactor guard is not transferred into the U₁₄ case.

**Lost equal calibration U₁₄.** Use only the first two *raw* bilinears, det(T) and the mixed B,T coefficient. Their symmetric form in x=a/g, y=d/g gives J(x+y)=S and Jxy=T from the [original cleared linear equations](../sdirk-eight-depth-nine-equal-lost-eight-candidates/README.md#two-raw-symmetric-bilinears-no-original-cofactor-pivot). That step alone does not use a Legendre or full-output hypothesis: in the prior calculation the two removed row and cofactor contents are constants times powers of g,u,u−1,u−2, all units here. The norm of J is coprime to U₁₄. In particular every ordering is covered, even when x=y. The two necessary fourth-hit expressions are
```
J(1−g)²−Sg(1−g)+Tg²,     J−S+T.
```
For the middle use the *actual* determinant with (a,d)=(gx,gy), in unsolved x,y. Call it m₀+m₁x+m₂y+m₃xy; it is separately affine because the uncertain clock changes just one basis vector on each side. Compute its four coefficients by the probes (0,0),(1,0),(0,1),(1,1). Multiply by J, substitute Jy=S−Jx and Jxy=T, and put L=Jm₀+Sm₂+Tm₃, D=m₁−m₂. At an occupied middle clock one orientation makes L+JDx zero, so the product across both ordered assignments is
```
L²+SLD+TJ D²=0.
```
No division by x−y, D, or a raw cofactor is needed. All seven integer gcds are 1 in this last row also. A true zero in any extension on either embedding forces its original integer norm to vanish, so these exact gcds exclude every possible additional physical sink clock. This proves the theorem without deducing a characteristic-zero assertion from a selected residue.

**Consequences at depth nine.** The [physical count through seven](../sdirk-eight-seven-zero-char-zero/README.md#combined-physical-count) and [eight-zero exclusion](../sdirk-eight-eight-zero-char-zero/README.md) leave either all original defects nonzero or the nine nonsource defects zero. In the latter case the forward second defect is g²β(u)/2, hence the present theorem forces β(v)≠0. In the former case full individual support and the [same-site nonzero comparison](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md#a-second-original-segre-equation-before-either-fourth-clock-is-known) force β(v)≠0 too. Moreover the [equal-ratio exclusions](../sdirk-eight-depth-nine-equal-other-scales-impossible/README.md) close u=v in the all-dirty case; in the nine-clean case equality would give both β zero. Thus every stage-saturated physical depth-nine tableau would have β(v)≠0 and u≠v. No implication for the ratios at depth eight or for existence at width ten is asserted.

Use python-flint 0.9.0: run `python3 -Bu certify.py`, `python3 -Bu kernel.py`, and independently `python3 -Bu direct.py`. The first recomputes the integer norms and gcds in the original number field. The literal control builds the three pencil and sink-hit rows by combining factorial rooted words at four *physical* fourth-clock probes; it checks the entire degree-84 projection and all fourteen guard values at the two residue roots on two full split places for each assignment/factor. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineBothFirstClean.lean) and a separate importing consumer; it verifies all six products and Bézout identities for the 42 reduced integer norm guards. The physical implications and original-field algebra are source-level, not an end-to-end native HasOrder proof.
