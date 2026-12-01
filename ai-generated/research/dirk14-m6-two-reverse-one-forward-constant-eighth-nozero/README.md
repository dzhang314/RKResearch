# Original real DIRK14 M6: no eighth clean without an earlier active zero in the regular constant chart

**Exact conditional result.** Original real ordinary lower triangular order-14 RK width 19, full E11 and original M6 double gain E7→E8, (k,z)=(2,1), some nonzero numerical q pool, f5=3, constant forward factor, nonzero q coefficient of bw, and zero e read of the genuine w². The sole proper clean cannot be eighth among the nonzero compensated forward scalar sites **if no numeric-zero active head precedes it**. The earlier no-prior-zero guarantee reaches the seventh nonzero site; a zero in the subsequent gap remains a separate question here. This result does not exclude an eighth clean with that zero, a later clean, or a different original rank.

Use the [seventh-clean completion](../dirk14-m6-two-reverse-one-forward-constant-seventh-clean-complete/README.md) and its true lower flags. It gives at least seven distinct nonzero head labels in the compensated bank, with actual binary profile w=P(c) on heads and w=0 on cleans. Gauge P=D/(x−a), degree five, where a is the fixed proper clean. The original h mask and repeated raw copies enter only via the already paid causal first representative projection. No reading of a grade-eight pure scalar component is used here.

## 1. The literal seven-head tap pencil at the clean

At the candidate eighth proper clean a the seven earlier nonzero heads have clocks x_i and physical compensated taps α_i. No prior active zero is assumed in this part. Let K₇ be their monic hull. The true scalar primitive for anchored xf with deg f≤5 has zero pure error at the actual clean (degree up to six, output up to F7). Also every pure wQ with deg Q≤3 is an actual F6 input, so its true F7 output is zero at the clean. Therefore

    Σ α_i x_i f(x_i)=J[xf](a)−δ a f(a),   Σ α_i P(x_i) Q(x_i)=0,

where δ is its own diagonal. These equations include masked copies and the ordinary zero-clean register only as literal zero inputs. The no-active-zero guard is necessary for the full second equation without an additional zero-clock contribution. At f=P use the pure test Q=x to obtain δ a=J[xP](a)/P(a).

By Vandermonde the signed seven-node row α_i P(x_i) has form B(x_i)/K₇′(x_i) for some B∈P₂: this spans the three-dimensional annihilator of P₃. The scalar xf read therefore gives the same fixed functional L(f)=J[xf](a)−[J[xP](a)/P(a)]f(a) from the sixth and seventh proofs, represented by the weights x_i B(x_i)/[P(x_i)K₇′(x_i)]. At each of the five fixed roots b of P, let d_b=P′(b)L(cardinal_b), a nonzero fixed inverse-residue denominator, and U the fixed degree-at-most-four interpolant of −1/d_b. The leading-coefficient Lagrange identity on the twelve distinct roots of K₇P applies to x B(x) f(x), of degree at most eight. Interpolation gives

    K₇(b)=b B(b) U(b)   on the five fixed b,
    K₇=(C₀+C₁x+C₂x²)P+x B U

for three additional real coefficients; the quotient after subtracting x B U has degree at most two. At least one of the six coefficients is nonzero because K₇ is monic. Thus the six columns P,xP,x²P,xU,x²U,x³U have a zero determinant on the actual first six heads. This does not divide by any individual head tap, by U at an actual head, or by a head/clean clock difference.

## 2. Pair with a true sixth-head contact, with the sixth clock free

Write u,v,z,t,s for the five earlier actual heads, l for the sixth, and K₅ for the hull of the five. There is no active zero before the sixth, so the anchored degree-six scalar interpolation through the six P values matches the actual w input through the sixth physical prefix. The advance of w is affine times w (F4→F5), while the scalar primitive has genuine pure error wP₄ from F7. Thus its primitive divided by P on those six labels fits degree at most four. In the notation of the seventh-clean proof, define

    W₀=−P(0) x K₅(x),      W₁=P(0) K₅(x)−K₅(0)P(x),
    J₀=JW₀, J₁=JW₁,

and interpolate J₀/P and J₁/P on the first five labels by L₀,L₁ of degree at most four. The actual sixth head therefore kills

    A_raw(y)=J₀(y)+y J₁(y)−P(y)[L₀(y)+y L₁(y)].

It is exactly divisible by the monic K₅(y) by interpolation, and the quotient A has degree at most five (the naive degree bound before division is ten). At actual l the removed factor is nonzero. In this packet l is **not** the forced sixth from the seventh-gap contradiction; no equation D₀/D₁ for that clock is assumed.

Let B_raw(y) be the clean determinant with columns P,xP,x²P,xU,x²U,x³U at the first five labels and y as its sixth row. It has t-degree in its last argument y at most seven, and the exact five repeated-row factors K₅(y) divide it. Thus B=B_raw/K₅ is a polynomial of degree at most two. Its actual zero follows from §1 and l distinct from the first five. This repeated-row division is exact over the original field and commutes with any reduction because the divisor is monic.

## 3. Exact residue calculation with no assumption that l is integral

Use the validated first-five integral tower in the seventh-clean packet and its parents. At each of the four checked places:
- The actual r is integral since exact R₀ has full degree 38 with unit leading. The earlier u is integral by the F₁ leading-unit guard, and H is a unit, so the actual v,z are integral.
- At each irreducible r factor the unique compatible u in its residue field is the root of a linear gcd of F₁,F₂. The exact fourth-clock polynomial after removing the three earlier factors attains degree five with unit leading, covering all its residues by all verified irreducible factors. The choices are considered up to conjugacy, which preserves these fixed coefficient identities.
- In each such fourth-clock residue field, the actual fifth-head contact after removing its four earlier factors has degree five and a unit leading coefficient. Thus the true fifth s is integral. All first-five head values, P evaluations and differences reduce to units in every component, from the literal guard replays. The actual scalar interpolation involving K₅′(b) and P(b) therefore has integral coefficients. The five fixed inverse residue d_b for the clean pencil similarly remain units at every corresponding split choice a.

At each resulting fourth-clock field T the arithmetic works over its **full** fifth residue quotient S=T[s]/F₅(s) of dimension five, without selecting a convenient root or requiring the quotient to be a field. Construct A and B in S[y] by the two true equations above, and take the padded degree-(5,2) Sylvester matrix. A common actual l would make the original padded determinant zero, also if its two polynomials have lower actual degrees. We do not need to reduce an unknown l: under the paid original integrality of their coefficients that exact zero would reduce to zero at every actual choice of the first-five residues.

The replay instead finds the Sylvester matrix invertible over S by expanding multiplication by each entry into its matrix on the five basis vectors 1,s,…,s⁴ over T. Invertibility of this 35×35 matrix means the S-linear map S⁷→S⁷ is bijective, so its determinant is a unit (a bijective S-linear map has an S-linear inverse). Every specialization to an algebraic residue root of the real first-five profile therefore has a nonzero determinant. This contradicts the original common-root implication. No rank fact about a real nonlocal high grade or residue third root selection is imported.

The finite tower exhausts all 190 fourth-prefix residue degrees with multiplicity (38·5), per fixed a per prime. The size-five fifth quotient is complete at every such component. The script independently reconstructs the factor products, checks every guarded inverse by multiplication, and verifies full block rank by exact Gaussian elimination over the fourth-clock fields. All six fixed a are covered at each of the four primes.

~~~sh
bash replay.sh       # python-flint required
sha256sum -c SHA256SUMS
~~~

This proves only no-active-zero eighth timing in the regular constant chart (no change of global stage interval). No new Lean theorem is claimed.
