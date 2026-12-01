# Original real DIRK14 M6: no active zero between the fifth and sixth heads of the regular constant chart

**Exact conditional result.** Original real ordinary order-14 width 19, full E11 and M6 double gain E7→E8, (k,z)=(2,1), some nonzero numerical q pool, f5=3, constant forward factor, nonzero q coefficient of bw and zero e read of the genuine w². The genuine active head at numeric zero, if present, cannot occur between the fifth and sixth nonzero scalar sites. Earlier gaps have already been excluded. This result does not assume the seventh-clean chart; it leaves a zero after the sixth and all later placements to separate arguments.

Use the [seventh/no-zero and fourth-gap source](../dirk14-m6-two-reverse-one-forward-constant-seventh-nozero-fourth-gap/README.md) and its original flags. The first six nonzero scalar sites have fixed quintic head profile P=D/(x−a), with a the sole proper clean. Here and below gauge the nonzero head by scaling to this P. The chosen linear bank removes the true cubic mask by earliest raw pivots and keeps earliest actual class representatives; all tested rises are genuinely class constant. The first five nonzero head labels u,v,z,t,s are distinct and nonzero, with nonzero P values. We know there is no active numeric-zero head before the fifth by the earlier exact exclusions. We make no claim about individual ordinary weight signs.

## 1. The genuine fifth advance and the adjacent zero test

Let K₄ be the monic hull of u,v,z,t. Construct the unique anchored scalar polynomial W₅ of degree at most five that equals P at all five head labels. An exact polynomial multiple of it is

    W_hat = −s K₄(0) P(x) − P(0) K₄(x)(x−s).

Indeed their difference before anchoring vanishes on the five sites, the constant coefficient of W_hat is zero, and the proportionality −s K₄(0) is nonzero. Through the fifth head the scalar W₅ input agrees with head w on all actual retained donor coordinates (there is no active zero yet, and all clean-origin and masked inputs vanish). Thus its actual five advances equal those of w at the five sites. The genuine w advance lies in wP₁, while the compensated primitive error for degree five lies in wP₃ by true F6. Hence JW₅/P fits a polynomial in P₃ at the five actual head rows. Equivalently the determinant of columns P,xP,x²P,x³P,J W_hat there is zero. Denote its polynomial in s by F_raw.

Suppose a numeric-zero active head occurs after s and before the sixth nonzero scalar site. Use the actual anchored scalar p₆=x K₄(x)(x−s) of degree six. This input is identically zero through the zero head, including each earlier nonzero head, masked row and clock-zero copy. Its actual compensated primitive error is wQ₄ with Q₄ of degree at most four, by true F7. At the active zero its output and scalar primitive both vanish, forcing Q₄(0)=0. The five earlier head outputs of p₆ also vanish. Thus Jp₆/P fits the space xP₃ at the five nonzero heads, and the determinant with columns xP,x²P,x³P,x⁴P,Jp₆ is zero. Denote this polynomial in s by G_raw. There is no use here of any grade-eight scalar projection.

Both determinants have the universal exact factors s−u, s−v, s−z and s−t by repeated rows, even though the last column depends on s through the scalar input coefficients. All four factors are monic; their exact product divides over the original polynomial field. The quotients F,G have nominal degrees at most 5,6: in the first determinant J W_hat(s) has degree at most seven in s, its other evaluated values at most affine in s, and the other columns at the last row have degree at most eight; before dividing the bound is nine. For Jp₆, the corresponding degree is at most eight at s and the other columns can reach degree nine; the bound is ten. The actual s is distinct from the previous four clocks, so F(s)=G(s)=0 is necessary.

## 2. Valid integral reduction of the actual four-clock prefix

The earlier first-three gate gives r=v/u, H=1+r²−4r, g=−r(1+r), z=g u/H, and true F₁(r,u)=F₂(r,u)=0. Its exact polynomial resultant quotient R₀ removes only forbidden physical r factors. In each of the four verified split fields R₀ has its full degree 38, so normalize it monic with unit leading at a place over the chosen prime. The actual r is then integral, and F₁, whose exact u-leading coefficient is 429 r³(r−1)(2r²+r+2), similarly makes u integral since that coefficient is coprime to reduced R₀. These tests are checked again. The script also checks reduced R₀ coprime to the other literal ratio/denominator guards r, r−1, r+1, 2r−1, r−2, H, 5r²−14r+5, and 3r²−7r+3. In particular H is a unit and the true z is integral. Its exact relation can safely be reduced.

For the fourth clock t use the actual anchored degree-four W matching P on u,v,z,t. Put K₃=(x−u)(x−v)(x−z), M=K₃(x)(x−t), C=u v z t. The gauge

    W_hat4=C P(x)−M(C p_lead x+P(0))

is anchored, has degree at most four, and is C times W at a true nonzero fourth head. The leading terms of degree five cancel. The true fourth-head contact determinant A_raw of P,xP,J W_hat4 at u,v,t vanishes. Its degree in t is at most eight, since the scalar coefficients are at most quadratic in t. It has the two universal repeated-row factors t−u,t−v. On the **actual first-three fibre** it also vanishes at t=z: W_hat4 specialized there is still anchored and agrees with the same multiple of head w through the first three nonzero scalar rows, and its genuine F5 primitive error is affine times w. The true w advance is affine times w too, so the three reads are dependent. Thus the actual division by the monic K₃(t) is exact in the original coefficient field, with integral coefficients at the chosen place, and gives a degree-at-most-five polynomial A₀. The true distinct fourth t kills A₀. This is not a division by a hypothetical fourth/clean co-site.

## 3. Exhaustive residue-field tower and the padded determinant

For each prime the six roots of D reduce distinctly and leading 429 is a unit. Fix any one reduced a. Factor the exact reduced R₀ over that prime field and reconstruct its product; it is squarefree of degree 38 in these tested fields. Any residue of the actual r is represented by the generator in one such irreducible-factor field, up to conjugacy, which preserves all the fixed polynomial identities. For each factor field compute the univariate gcd of reduced F₁,F₂ in u. It has degree one in every component, so the true reduced u is its unique root in that field. The script checks that its u,v,z themselves are nonzero and distinct and have nonzero P values. These checks are on actual algebraic field components (not only r values in the prime field).

At each resulting component the polynomial A_raw computed by the simple gauge above divides exactly by K₃ and the reduced A₀ has degree five, the exact maximum. Thus its leading coefficient is a unit at the original place and the actual fourth t is integral in a further extension. The script verifies A₀ coprime to the product t K₃(t) P(t) in each component. Hence the fourth residue is nonzero, distinct from the first three, and has nonzero P value. Factor reduced A₀ over the component field, verify every irreducible factor and reconstruct the full product. Any actual fourth-clock residue is covered by one factor, up to the existing base-field embedding and conjugacy. Working in the quotient field by that irreducible factor gives all four earlier head values and all needed arithmetic. This additional split is finite and complete even if an A₀ factor has multiplicity; we do not count just numerical roots in the prime field.

Now compute the two padded degree-(5,6) Sylvester matrices for F,G over this field. The unstrip factors were exact monic factors in the original coefficient field, so division commutes with this reduction and does not discard an actual root. All coefficients before reduction involve only the already integral actual r,u,v,z,t, the fixed P coefficients, and small primitive denominators, all of which are units where inverted. The padded 11×11 matrix is nonsingular for every component, with an independently computed Euclidean gcd equal to a constant. If the actual real fifth s were a common root, the **original** padded determinant would vanish, even if its leading degree dropped at that parameter. This exact zero would reduce to the computed nonzero determinant. We do not need to reduce the unknown fifth s for this exclusion.

For later work the replay also verifies in every component that F attains its full degree five and is coprime to s times the earlier head hull times P(s), by evaluating at their known roots. Hence the actual fifth s is integral and a unit at these places, and all first five heads remain distinct and P-nonzero on reduction. These stronger unit checks are not needed to conclude the fifth/sixth gap contradiction.

## 4. Replay and scope

The fixed integer inputs are D and the two genuine compensated contact formulas. The replay factors and reconstructs each field polynomial, verifies its residue guards, compares a padded determinant with an independent Euclidean gcd, and checks total weighted coverage 38·5=190 at each fixed reduced a (multiplicities included). There are six a values for each of four split primes. The contact uses only actual F6 and F7 primitive caps.

~~~sh
bash replay.sh       # python-flint required
sha256sum -c SHA256SUMS
~~~

The earlier fourth/fifth gap was closed separately. The sixth/seventh gap and hence the remaining active-zero seventh-clean fork are not part of this result. No new Lean or unrestricted stage bound is claimed.
