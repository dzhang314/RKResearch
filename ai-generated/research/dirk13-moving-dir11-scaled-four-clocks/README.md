# Two exact scale fibers for the moving DIRK11 prefix and four appended clocks

Keep the first thirteen matrix rows of a real D360 moving DIRK11 tableau up to a common scale a and append arbitrary DIRK rows at no more than four distinct abscissae. All output weights may be redesigned and signed. If the extension attains order thirteen, there are just two possible scales. At each scale the appended abscissae are exactly the four distinct real roots of a uniquely determined quartic; none is zero or one. The stage histories of this same prefix force the terminal abscissa to be one in any literal seventeen-stage order-thirteen continuation, which neither quartic permits. Thus **no seventeen-stage continuation of this form works**, even in C(2). The unrestricted real stage bound remains 17–18.

## Five genuinely paid orthogonality conditions

Write c=A1 and use coordinatewise products. In the [unit-scale proof](../dirk13-moving-dir11-frozen-five-clocks/README.md), the old bands of E=3Ac²−c³, AE, and F=A(c·AE) have forest grades 3, 4, and 6. Their old entries under the new common scale are their original entries times a³, a⁴, and a⁶. The hypothesis a≠0 preserves all five distinct ghost abscissae and the nonzero dirty value of E. If a=0 the old abscissae coalesce at 0 and the entire scalar rule has at most five distinct abscissae; exactness of the squared nodal polynomial contradicts positivity.

Let P be the monic product of the new distinct abscissae, padded by factors X to degree four if necessary. On the thirteen old rows put v_i=b_i P(c_i), where b denotes the redesigned weights. The actual order read v·E=0 forces its dirty reading zero. The five actual tests v·cʲAE=0, j=0,…,4, kill its individual ghost readings because the old AE ghost values are nonzero and the five labels are distinct. These tests cost at most 4+4+4=12 forest grades, as required. Thus only the seven originally weighted coordinates can contribute to v. No division by any redesigned b_i or P(c_i) is used.

On the original weighted coordinates F is a nonzero multiple of f_a(c) in the old theorem, where f_a(X)=a⁶f(X/a), f=Xπ and π is the monic degree-five orthogonal polynomial for X dX on [0,1]. The three F tests against P(X)Xʲ, j=0,1,2, are paid through grade 12. It follows by exact scalar moments (every suffix evaluation vanishes) that ∫P f_a Xʲ=0 for j=0,1,2. If S_a is the monic nodal polynomial of the seven old weighted abscissae, the same scalar exactness gives ∫P S_a=∫P X S_a=0. All these integrals are from zero to one.

Write S=S₅+μS₄ before scaling, where S_j=X(X−1) times the monic shifted Jacobi polynomial of degree j for weight X(1−X). The [moving seven-node formula](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md) gives μ=(7/22)J₅(z)/J₄(z) in the original Jacobi normalization; the degree-360 z cannot solve the nonzero rational degree-five numerator of 1+22μ/5. The exact identity 5S₄−22S₅=22(1−X)f becomes
`S_a=(1+22μ/5) S₅,a+(22μ/5)(a−X) f_a`.
Thus the five orthogonality tests can use f_a, Xf_a, X²f_a, S₅,a, XS₅,a independently of the dirty parameter or orientation.

## Exact scale and clock certificates

The matrix M of the above scalar rows against 1,X,…,X⁴ satisfies
`det M = a⁶(a−1)⁹ Q(a)/1853648349225380086579200`, where

    Q(a)=3146a⁶−10296a⁵+14157a⁴−10472a³+4410a²−1008a+98.

At a=1 the Xf test alone is impossible, since XP and π are monic of degree five and differ by degree at most four, so ∫P X f=∫Xπ²>0. Otherwise Q(a)=0. Exact Sturm counts give exactly two real roots in the intervals in the table.

Let B be the first four rows and first four columns of M, D=det B, and D_j its determinant with column j replaced by minus column five of those four rows (j=0,…,3). Then the unique monic P satisfies `D P(X)=D X⁴+Σ D_j Xʲ`. Both 4×4 minors on columns 0–3 and 1–4 are nonzero at every root of Q; the second forbids P(0)=0. The numerator D+ΣD_j is also nonzero, so P(1)≠0. For all three modular checks the replay uses the integral coefficient versions of f and S₅ before integrating (multiply their rows by 55440 and 95040 respectively), a common nonzero scaling of all these minors. The remainders modulo Q reduced mod 101 are respectively `[45,73,59,77,4,16]`, `[92,26,21,38,95,45]`, `[35,93,85,34,54,56]` in ascending degree. Their gcds with Q are one mod 101, whose degree is preserved. Hence Q has no common characteristic-zero root with any numerator: Q can be made monic over the localization at 101, a common root would be integral over that localization, and reduction would contradict the Bézout identities.

| Scale a | Four disjoint intervals for the real roots of P |
|---|---|
| (0.410, 0.411) | (0.529, 0.530), (0.711, 0.712), (0.872, 0.873), (0.974, 0.975) |
| (0.672, 0.673) | (−1.413, −1.412), (0.756, 0.757), (0.887, 0.888), (0.977, 0.978) |

The exact replay uses narrower rational isolating boxes for a, and interval sign changes of the division-free numerator on each quartic box; quartic degree exhausts the roots. It follows even without a priori distinctness that precisely four nonzero new abscissae would be required.

## The seven-column prefix obstruction at seventeen stages

The same old prefix already contains seven independent genuine pure columns through forest grade seven:

    E,  AE, c·AE, c²·AE, c³·AE,  F, c·F.

To verify independence even with arbitrary new rows, restrict to the thirteen old rows. The first five vanish on the originally weighted rows. On those rows F is nonzero, vanishes at the origin, and the old genuinely paid five moments separate the six distinct nonorigin abscissae. In particular its restriction cannot have only one nonzero coordinate (the old physical weight there is nonzero and the constant moment vanishes). The same remains true after multiplying old F by a⁶ and all old clocks by a≠0. Consequently F and c·F are independent modulo the first five. At the five old distinct ghost abscissae the four clock multiples of AE have full Vandermonde rank since every original ghost entry of AE is nonzero and the scale preserves this. Finally E is nonzero at the old dirty coordinate and zero on all the ghosts. So dim F₇≥7.

The original first physical row is truly zero, before and after scaling. If an evaluated scalar polynomial H(c) of degree ≤6 belongs to F₇, then H(0)=0 at this row. Pair it with H(c)/c, understood as polynomial evaluation of H(X)/X of degree ≤5, so the total grade is ≤12. Orthogonality gives ∫ H(X)²/X=0, and positivity forces H=0. This separates the seven polynomial dimensions as well: if H(c)=0 the same argument applies. Therefore dim E₇≥14, and the three strict native increases from grade seven to ten force E₁₀ to be the whole physical space in a seventeen-stage method. These increases are the [general rooted cut lemma](../../lower-bounds/characteristic-zero/dirk_orders12_through15_short_native_lower_endpoints_from_grade_six_20261123.md), not a stage-order simplification assumption.

Full E₁₀ kills both true reverse primitive residuals D₁,D₂ by their paid integration-by-parts tests. The last physical weight is nonzero: otherwise trim that row to contradict the unrestricted lower bound of seventeen stages. On that physical coordinate the two reverse equations make the actual diagonal equal to 1−c_s and to (1−c_s)/2 unless the latter is zero. Hence c_s=1. The last abscissa in a 13+4 continuation must be a root of P, which we proved cannot be one. This argument covers either value of the forward stage-order defect. No result is claimed for arbitrary prefixes or for extensions with more than four rows but only four distinct appended clocks.

Run `python3 -B replay.py` with SymPy for the exact rational identities and real isolation, and `lean ScaledFour.lean` for the three modular Bézout receipts. The latter are separate from the tableau derivation and interval computation.
