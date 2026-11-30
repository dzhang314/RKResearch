# The ordinary fifth cannot be Gauss on either arithmetic opening

In the characteristic-zero [eight-distinct, reverse-silent, one-active-front affine-coprime chart](../sdirk-eight-one-front-coprime-full-clock-finite/README.md), assume the literal opening is arithmetic. Then the ordinary fifth has **nonzero cubic amplitude**, equivalently it is not a shifted quartic Gauss site. This includes either actual front slot, both root embeddings and both possible rear phases. No assumption of a Gaussian ordinary mass or equality of any two ordinary weights enters. It does not exclude a non-Gauss fifth in an arithmetic opening, a Gauss clock at another stage, or the unrestricted width-ten problem; the real interval remains 10–11.

The source assumptions are strict SDIRK order at least eight at ten stages, only the ordinarily silent first with nonzero quadratic defect, eight individual ordinary weights nonzero at eight distinct clocks, zero reverse read at the extra silent row, precisely one ordinary literal front, and a nonconstant affine denominator coprime to L(X)=1−20X+90X²−140X³+70X⁴. Write g for the nonzero diagonal and use normalized forward clocks.

## The true fifth clock gives a quartic and determines the actual fourth

Assume the ordinary fifth is at r=gy, L(r)=0. Its true h₅ vanishes, since its scaled cubic amplitude is L/q and its q is nonzero. In particular both pure-four calibrated reads τ₄ and Ah vanish there because each is an affine line times h on ordinary rows. Let A=2+2v, B=3+4v, 2v²=1, be the chronological arithmetic literal clocks. The normalized strict tap from third to second is m=(1+6v)/2, with h_A=(A−1)/2, h_B=(B−1−m)/2. This tap is generally nonzero: the two literal rows may **not** be exchanged. The actual fourth s has amplitude H(s), the original cubic from its true first-three-moment solve, and is distinct from A,B with H(s)≠0. Whichever literal is the ordinary anchor a, the paid factor H(s)(s−a) is nonzero.

Set h₅=0 in the two [literal fifth calibrations](../sdirk-eight-one-front-coprime-full-clock-finite/README.md#the-fourth-and-fifth-have-no-vertical-exceptional-fiber) and divide both by H(s)(s−a). The two resulting polynomials t(s,y) and w(s,y) have (y,s)-grades (4,1) and (3,1) and are exactly the same in either ordinary slot. This is a consequence of a zero required read, not a physical stage permutation. Let c₃ be the true X³ coefficient of H. The s term cancels from w−c₃t. Setting ξ=2v, ξ²=2, its monic normalization is

    P(y)=y⁴−(18+6ξ)y³+(132+78ξ)y²−(300+204ξ)y+120+84ξ.

The remaining required equation has the form t₀(y)+j(y)s=0, with deg j=3. The original field gcd(P,j)=1; P(0)≠0. Thus each possible y gives s=−t₀/j without a discarded fiber. Every candidate g is r/y for one of the four roots of the *monic* L/70. This licenses the finite 4-by-4 family without any sign or reality assumption. All three quantities y,r,s are integral at the proof places since P,L/70 are monic there and j is a unit on all four P roots.

## A root-pinned affine multiplier gives a second actual rear equation

On an ordinary site the true signed relation is bᵢhᵢ=wᵢP₁(cᵢ), for one nonzero affine P₁. In this chart each ordinary wᵢ is nonzero, by coprimality in the [eight-active reduction](../sdirk-eight-silent-one-eight-reverse-vanish/README.md). Thus h₅=0 forces P₁(r)=0. No value of b₅ is inferred. With x=1−g, c=x−gu at the penultimate, and d=x−g(2−u) on a star or x−2gu on arithmetic, all of r,x,c,d are distinct ordinary sites. Write k=1+2u−u². The true terminal and penultimate readings specify P₁, up to nonzero scale, as (X−c)kL(x)q(c)+(x−X)L(c)q(x). Use the physical affine q through the active literal a and actual fourth:

    q(X)=g[sH(s)L(ga)−a hₐL(gs)]+[hₐL(gs)−H(s)L(ga)]X.

It is not calibrated on the silent literal. The root r therefore requires

    (r−c)kL(x)q(c)+(x−r)L(c)q(x)=0.

After r is made a root of L, this contains u(r−c) exactly as a known divisor: at u=0 the two terminal anchors coincide; and L(c)/(c−r) is a polynomial in the monic Gauss algebra. Both divisors are nonzero at the physical rear, so the resulting degree-at-most-two equation is necessary. Independently the [full actual rear laws](../sdirk-eight-one-front-coprime-full-clock-finite/README.md#no-identically-zero-rear-law) give the star quadratic or arithmetic quintic after clearing the ordinary q denominators and the physical u(u−1)(u−2) or u², respectively.

At p=20297 and 20887 both head embeddings are retained. The monic Gauss quartic splits into four distinct roots at each place. Factor P over the finite field without selecting its rational roots; in every residue factor and at each Gaussian r, j(y), y, both determining ordinary anchor values, strict g, affine slope/pole, physical terminal q and q(r) are units. These tests cover 16 combinations per head embedding per slot per rear. The true rear and true second quadratic retain grades (2,2) or (5,2), and their padded resultant is a unit in every component. Accordingly a characteristic-zero common finite rear gap is impossible: the same fixed-grade resultant at algebraic y,r,s,g would have to vanish, contrary to its unit reduction. This does not reduce an unverified tableau or assume integrality of that unknown gap.

## Independent direct reconstruction

Run `python -Bu certify.py` and `python -Bu direct.py` with python-flint 0.9.0 and SymPy. The latter uses the actual three previous tap cardinal polynomials at a trial fourth and a zero fifth amplitude, interpolates the true fourth dependence from two fourth clocks and tests two held-out clocks. Instead of combining the general rear equation with a root condition, it deflates L(X)=(X−r)Lᵣ(X) first and uses both separate genuine weight ratios. The penultimate gives Lᵣ(c)q(x)−kLᵣ(x)q(c)=0. On a star the earlier one gives Lᵣ(d)q(x)−kLᵣ(x)q(d)=0; on arithmetic it gives H₃Lᵣ(d)q(x)+kJ₃Lᵣ(x)q(d)=0 with H₃=−2+u+4u²−u³ and J₃=4u³−12u²+3u+2. These reduce to the same exclusions at two other primes 30119,30137, both embeddings. The source removes u only from equations where its exact polynomial divisibility is verified and no real tests are used for transfer.

The [stock Lean module](../../lean/RKCert/ReviewedNative/SDIRK8OneFrontCoprimeArithmeticHeadZeroFifth.lean) proves 16 bounded finite Bézout unit receipts. Each checks the full four-point fifth polynomial against a product of the four Gauss resultants, their leading coefficients and paid guards on its irreducible components. Run `python -Bu stock.py LEAN EMPTY_DIRECTORY` to compile and consume the public module separately. The original true-row geometry and its characteristic-zero application are source proofs, not an end-to-end Lean tableau theorem.
