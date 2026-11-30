# The free, noncubic ordinary fifth on five ordinary clocks cannot coexist with an active eighth

Assume a ten-stage strict common-nonzero-diagonal SDIRK of order at least eight over a characteristic-zero field, the sole nonzero quadratic defect at ordinarily silent physical first, its cubic defect individually undetected (bᵢhᵢ=0), and five nonzero ordinary weights on five distinct ordinary clock sites. Suppose fifth and eighth are ordinarily active. Let g=γ, s=c₄/g, y=c₅/g and H the literal fourth-amplitude cubic of the actual front. Then the chart **h₅=0 and H(y)≠0** is impossible. This proof treats y as a genuinely free variable; it does not mark it by the fourth cubic. The [separate H(y)=0 theorem](../sdirk-eight-undetected-five-active-ordinary-cubic-fifth-eighth/README.md) has a different fourth reconstruction. Neither the silent fifth nor the unrestricted real 10–11 interval is decided here.

Physical 2,3 are silent, fourth must be silent given active fifth, and 9,10 are active by the [five-site support cut](../sdirk-eight-silent-one-five-cuts/README.md) and the terminal D₁/trimming argument in the cubic sibling. Therefore exactly one of 6 and 7 is ordinary. Their cases below use, respectively, four nonfirst predecessors, or five including the actual sixth. Silent and ordinary sites are **not** presumed disjoint.

## Universal physical nodal surface in two free variables

Five distinct ordinary sites integrate degree seven. As in the [rank-two nodal-frame proof](../sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth/README.md#an-original-diagonal-of-degree-15-or-30-with-free-reverse-gap), their monic physical nodal quintic lies in span(L₅,L₄,L₃), with Lⱼ monic shifted Legendre. The evaluations at any two distinct ordinary sites have rank two; L₄ is nonzero at all five sites. Work now directly with the physical ordinary fifth n=gy and last x=1−g. Take the cross product of the Legendre triples at n,x and divide it by n−x. Its combination of L₅,L₄,L₃ is Φ, and K(Z)=Φ(Z)/((Z−n)(Z−x))=aZ³+bZ²+cZ+d. The source constructs all of these in **Q[g,y,Z]**, checks the polynomial divisions, and does not use H(y)=0. At a genuine tuple, n≠x and a≠0 because the two evaluation rows determine the same line as the monic nodal polynomial.

For true weighted reverse star, the other two terminal roots of K sum to 2(x−g); hence the fifth ordinary physical node z* must equal B/a with B=−b−2(x−g)a. For reverse arithmetic, let w be the physical last/penultimate gap, which is nonzero. The other two terminal nodes are x−w,x−2w. Put q(W)=K(x−W), so q(w)=q(2w)=0. Dividing only the physical w out of their difference gives the genuine second polynomial 7q₃w²+3q₂w+q₁. These suffix laws derive from the three actual nonzero terminal weights, not from a numerical equality of any two weights.

In the **entire univariate-free polynomial ring Q[g,y]**, the source verifies the following exact multiplications, with no power of g removed:

| reverse law | original parent P | actual (g,y) grades of P | original identity | grades of R |
|---|---|---|---|---|
| star | a³K(B/a) | (27,12) | P=a²R | (15,6) |
| arithmetic | Res_W(q,7q₃W²+3q₂W+q₁) | (36,15) | P=aR | (30,12) |

Here a has grades (6,3); K itself has grades (6,3) in (g,y) and is cubic in Z. The actual a is nonzero before reduction, so R(g,y)=0. No finite common factor has been promoted to a characteristic-zero divisor.

## The independent front H(y)≠0 and full outer grades

Use the [actual unweighted fifth equations C,F,G](../sdirk-eight-undetected-five-active-silent-fourth-eighth/README.md#two-physical-tests-on-the-same-fifth-and-fourth-without-assuming-all-nonfirst-sites-distinct) at h₅=0. Their calculation uses only actual rows 2,3,4,5 and the undetected pure-four flag on five distinct ordinary sites. Their clock/pure-line fourth denominator is paid over the original head field by gcd(R_A,R_τ)=1, and the true s≠A,B by padded fourth uniqueness. C,F,G remain valid when the actual fifth repeats an earlier clock; no (y−A)(y−B)(y−s) factor is canceled here.

* In the front star, the actual noncubic fifth implies s=(2y+1)/3. Its remaining parent S(g,y) has grades (4,6). Set T=S.
* In the front arithmetic, the fixed fourth-clock determinants Resₛ(C,F), Resₛ(C,G) have grades (12,21),(12,23). The [original multiplication receipts](../sdirk-eight-undetected-five-active-silent-fourth-eighth/source.py) verify that both contain the square of the monic literal cubic Hₘ(y); after this **physically nonzero original** factor is removed, necessary S,T have grades (12,15),(12,17). The substitution and division take place in Q(v)[g,y], 2v²=1, not in a diagonal residue. In particular data whose reduction has H(y)=0 are not silently discarded.

A true g nulls both fixed y-Sylvesters P₁=Resᵧ(S,R), P₂=Resᵧ(T,R). For two bidegrees (a,b),(c,d) the g-degree of the fixed determinant is ≤ad+bc. At each proof place and both head embeddings its actual degrees **reach** the following caps, proving equality and providing a unit leading coefficient for the original pair. The displayed residue gcd is only a finite covering of possible lifts.

| front / reverse law | attained original g-degrees P₁,P₂ | squarefree common residue degree |
|---|---:|---:|
| star / star | 114,114 | 114 |
| star / arithmetic | 228,228 | 228 |
| arithmetic / star | 297,327 | 207 |
| arithmetic / arithmetic | 594,654 | 414 |

## Every actual finite lift and both chronological successor tests

Fix p=20353 or 25873 and extend its place to the hypothetical solution field. Both v embeddings are tested. The source denominators at the head reduce as units. The full g-degree ensures g is integral, and its reduction lies in the joint residue gcd, not only in a chosen irreducible factor. Every factor of that gcd is included, including components of high extension degree. On each component:
1. At least one of S,T,R retains its **original** y-degree with a unit leading coefficient, so a true y is integral. Their three-way residual gcd has degree one, and its unique root is used.
2. At that y one of the **original** C,F,G keeps full s-degree and is unit-leading, forcing the true fourth s integral. The three-way residual gcd is linear and covers all s; the star solution agrees with its original affine formula.
3. The recovered g is a unit; the four actual early clocks A,B,s,y are pairwise distinct at these places, H(s) is a unit, and the original genuine calibration denominator L(s)−ℓ(s)H(s) is a unit. These facts are **results of checking all finite lifts**, not preconditions placed on the original fifth. The recovered h values are hA,hB,H(s),0; the two original fifth readings are re-evaluated directly with the three strict predecessor taps.
4. The full physical K remains cubic (unit leading a), separable, and has no root at n,x. In rear star, the actual remaining normalized ordinary node is z=(−b/a−2(x−g))/g without choosing an order for the other two roots. In rear arithmetic the unit-leading cubic q forces w integral; the common residue q(W),q(2W) is linear, giving w, then z=(−b/a−(x−w)−(x−2w))/g. The third root is directly checked in both cases. L(y),L(z) and z−y are units.

If z is **sixth**, the four nonfirst predecessors are exactly A,B,s,y. Three scalar moments, the strict third-power moment from τ₄, and the h moment from A′h must make the true 5×5 augmented determinant zero. It is a unit on every lifted tuple. If z is **seventh**, the actual silent sixth introduces its own tap; it is not set to zero. Apply the [five-donor grade-five test with ordinary fifth anchor](../sdirk-eight-undetected-five-active-ordinary-cubic-fifth-eighth/README.md#two-chronological-tests-in-the-surviving-star-front) to these recovered finite data. That test does **not** use H(y)=0: it uses the three actual nonzero h pivots on A,B,s, L(y)≠0 at the ordinary fifth, and its nonzero four-donor obstruction at z. Both true front laws are retained and the third-to-second tap is their own m. On every component the sixth affine slope q₁, f(−q₀/q₁), the true h correction, and the coefficient of degree three of P for A′(Xh) are units. Each of four original brackets is divisible by the monic four-earlier-site mask from actual padded rows, giving the [paid cubics and fixed Sylvester implication](../sdirk-eight-undetected-five-active-ordinary-fourth-seventh-eighth/README.md#the-mask-squared-is-earned-over-the-original-field). The surviving 6×6 Sylvester rules out the shared physical silent-sixth clock. The only divisions needed in its integral coefficients were justified in the preceding steps. A characteristic-zero zero of the required sixth determinant or the seventh resultant cannot specialize to these units. Neither a complete tableau nor its original output weights have been assumed integral; the residue counts are not counts of characteristic-zero tableaux.

## Reproduction and scope

Run `python -Bu certify.py` and `python -Bu direct.py` with python-flint 0.9.0. At the separate split controls p=28921,38833, both signs and both laws, the latter:
* Reconstructs the full bivariate R up to scale **without the Legendre cross product**, using the three rank-one Hankel minors of the physical four-known-site mask (gy,x,x−w,x−d). It compares the squarefree g,y support of the two raw w-resultants. Any factorizations in this independent check are not used for the original-field transfer.
* Rebuilds the entire C,F,G arrays on a 5×4×5 grid of literal strict fourth/fifth taps with additional holdouts and independently recomputes the two y parents. At every diagonal component the direct four-known-site moments give a full remaining-gap polynomial of degree two (star) or one (arithmetic); the zeroth masked moment is coprime to it, and the next moment divided by that zeroth one is exactly g z, even for an irreducible star gap.
* Reconstructs each paid grade-five cubic by six distinct direct trials of the actual four-donor sixth and five-donor seventh physical rows, fitting four values of uncalibrated 6×6 determinants and holding out two others. The grade-four required h correction is also checked.

The [public module-first Lean certificate](../../lean/RKCert/ReviewedNative/SDIRK8UndetectedOrdinaryNoncubicFifthEighth.lean) checks 16 CRT/Bézout identities tying all common diagonal factors to the nonzero descendant products plus eight additional coprimality identities for the two divided outer reductions in arithmetic. Run `python stock.py LEAN EMPTY_DIRECTORY`. These are arithmetic certificates, not a Lean encoding of all tableau hypotheses.

Together with the separate fixed-cubic packet this excludes **ordinary fifth and eighth together** in the stated five-active sector. With the independently proved fourth/sixth and fourth/seventh exclusions and the prior silent-eighth result, the remaining five-active undetected candidate has ordinary support exactly **6,7,8,9,10**. This is a support reduction, not a whole-chart or stage-bound exclusion.
