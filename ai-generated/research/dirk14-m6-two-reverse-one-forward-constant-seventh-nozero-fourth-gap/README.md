# Original real DIRK14 M6: a guarded seventh-clean exclusion and no active zero in the fourth/fifth gap

**Two exact scoped results.** Work in the original real ordinary order-14 lower triangular width-19, full-E11 M6 gain with (k,z)=(2,1), nonzero numerical q pool, f5=3, constant forward factor, nonzero q coefficient of bw, and zero e read of the genuine w². (i) A seventh proper clean is impossible if no active numeric-zero head precedes it in the actual forward chronology; (ii) an active numeric-zero head cannot occur in the gap after the fourth and before the fifth nonzero scalar site. This latter result has no seventh-clean premise. The first six nonzero scalar sites are actual heads by the preceding sources; part (i) does **not** dispose of a numeric-zero head in the gaps after fifth or sixth, nor of a later clean or any other original M6 cell.

Use the [exact sixth-clean proof](../dirk14-m6-two-reverse-one-forward-constant-sixth-clean-exclusion/README.md), with its actual earlier mask compensation, fixed P=D/(x−a), and inverse-residue polynomial U of degree at most four. The sole proper clean has fixed clock a, a root of D; pure errors already paid on true F7 vanish there. The first three nonzero head clocks u,v,z are distinct, r=v/u, H=1+r²−4r, g=−r(1+r), z=g u/H, with H nonzero. Genuine F₁,F₂ vanish there; the exact previous R₀ eliminant removes only the actual forbidden r values 0,1,1/2,2. The first four head clocks u,v,z,t are distinct nonzero clocks, all with nonzero P values. The [fifth-clean proof](../dirk14-m6-two-reverse-one-forward-constant-fifth-clean-exclusion/README.md) already excludes an active zero before that fourth head. No ordinary individual weight sign, and no deletion of a physical repeated copy, is assumed here.

## 1. Independently paid fourth head contact, with t not forced by a fifth clean

For the first four actual heads let W be the anchored polynomial of degree at most four matching P at their clocks. On the causal prefix through t it agrees with the head input w: all earlier retained registers are these actual heads, a clean zero with w=0, or masked coordinates, and there is no prior active zero. On these heads the exact advances of W and w therefore agree. The genuine F4→F5 w advance has form w times an affine polynomial, and the actual scalar W primitive error is also w times an affine polynomial (total true grade five). Thus the three-column determinant P,xP,JW at u,v,t is zero. This is the same true contact used before, here without assuming the fifth-clean forced t.

Use x for the integration variable and define actual polynomials

    M=(x−u)(x−ru)(H x−g u)(x−t),    C=M(0)=r g u³ t,
    W_hat=C H P(x) − M(C p_lead x+ H P(0)),

where p_lead is the exact degree-five coefficient of P. The degree-five terms cancel, and for the guarded labels W_hat is C H times W. The determinant A₄ of P,xP,JW_hat at u,ru,t, constructed without divisions, is therefore zero. It vanishes universally at t=u and t=ru by repeated rows. Divide **exactly** by the monic product (t−u)(t−ru) to obtain A; no division by a potentially co-sited clean clock is made. Its degree in t is at most six: W_hat's x coefficients are at most quadratic in t, so J W_hat(t) has t degree at most seven, P(t) contributes at most five, and the determinant expansion has t degree at most eight before division. The actual t is distinct from both first head clocks, so it is a root of A.

## 2. Seventh proper clean without an earlier active zero

At the candidate clean there are six earlier nonzero head labels x_i with actual taps α_i. In this part no active zero occurred earlier; masked and ordinary clean-origin scalar inputs are zero on the anchored scalar tests, and masked and ordinary clean-origin head inputs are zero on all of the pure head tests here. Let K₆ be the monic hull of the six head labels.

Use the actual degree-six scalar input x f, deg f≤5, at the clean, and the actual F6 inputs wQ, deg Q≤3. As in the sixth proof the clean diagonal δ satisfies δ a=J[xP](a)/P(a), by f=P and the pure xw mate. The actual scalar difference is the same fixed functional L(f)=J[xf](a)−δ a f(a). The pure reads now give the full four moment conditions Σ α_i P(x_i) Q(x_i)=0. The weighted row is therefore (A₀+B₀ x_i)/K₆′(x_i) by the simple six-site Vandermonde kernel. The scalar xf has an extra factor x_i in its residues. Applying the leading Lagrange read on the simple roots of K₆P to x(A₀+B₀x)f, of degree at most seven, shows for each fixed root b of P

    K₆(b)=b(A₀+B₀ b) U(b),

with the same fixed U as the sixth proof. Indeed the nonzero inverse residue denominator is d_b=P′(b)L(cardinal_b), and U(b)=−1/d_b. Thus the difference K₆−x(A₀+B₀ x)U is divisible by P and its quotient has degree at most one:

    K₆=(C₀+D₀x)P + x(A₀+B₀x)U.

At least one coefficient is nonzero because K₆ is monic. Evaluating the four columns P,xP,xU,x²U at the first four actual heads gives a zero determinant. This does not divide by U, by the clean pivot, or by a head/clean clock difference.

Clear the z row of this determinant homogeneously by H⁶, so it is polynomial in r,u,t. Call its result B_raw. This is universally divisible by the three repeated-row factors (t−u)(t−ru)(H t−g u). The third factor is justified over the original coefficient field by substitution t=g u/H. It is primitive as a polynomial in t: H and g u are relatively prime since H and g share no root. The three linear factors are distinct irreducible polynomials in the coefficient-polynomial domain, so their product divides. The exact quotient B has t degree at most three. Since no earlier head label equals t, the actual branch gives B=0.

## 3. Independently, no active zero between fourth and fifth

This part does not assume a seventh clean or absence of a later zero. If a numeric-zero active head occurred after t and before the fifth nonzero site, apply the true degree-five scalar input p=x M. Its input is identically zero through that zero row, and its genuine primitive fits Jp+wQ₃ by F6. The four earlier head outputs are zero through their pivots also because the input is a hull; thus Q₃(ρ)=−Jp(ρ)/P(ρ) on u,v,z,t. At numeric zero Jp vanishes, but its head is nonzero, so Q₃(0)=0. Equivalently the four columns Jp,xP,x²P,x³P on u,v,z,t are dependent.

Clear the z row by H⁸ in this determinant. The same universal three repeated-row factors divide its polynomial, for the same repeated-row polynomial identity (the polynomial p has common coefficients for all four evaluations). Call the exact quotient C_gap. Its t degree is at most six: p is affine in t, Jp(t) has degree at most seven, and where Jp occurs in a different row an extra degree at most one combines with a t-row degree at most eight. Before removing the three factors the t degree is at most nine. The actual distinct head t would therefore kill C_gap as well as the true A.

## 4. Exact guarded field reduction for both nested tests

The input R₀ is the exact universal degree-at-most-38 original-field quotient certified in the fifth-clean proof. The only removed r factors are those already forbidden literally. For each fixed omitted a, at each of the four checked split primes, its reduction has the full degree 38, so the original leading coefficient is a unit at every corresponding place. This makes any actual algebraic r of the fibre integral by monic normalization. This time u may also safely be reduced: the exact u-leading coefficient of genuine F₁ is

    429 r³(r−1)(2r²+r+2),

and the reduced R₀ is coprime to that polynomial at every fixed a. Hence this coefficient is a unit at the actual r under every corresponding extended place, and F₁ proves u integral. We never need to reduce an unknown actual t or assume its leading tap is a unit.

All exact determinant coefficients above are integral at these places. The only fixed inverses are grid differences, small primitive denominators and the thirty inverse residue d_b guards, which reduce nonzero at every prime in the replay. Dividing out the two repeated factors for A is monic; for B and C_gap the third factor H t−g u is integral and has an integral unit leading monomial coefficient, when taking t-first then u then r order (its t coefficient H has top monomial r² with coefficient 1). Thus exact quotient coefficients remain integral, with no loss if H happens to reduce to zero at the actual r.

Use the padded exact resultants in t for (A,B) and (A,C_gap), of degree pairs (6,3) and (6,6). The respective degree maxima are proved above and attained after reducing **every** fixed omitted a, so the finite resultants are the reductions of the same exact padded determinants. An actual common t annihilates the corresponding exact t resultant T at r,u, even if its degrees drop at those coordinates. Reduce r,u now, which is legitimate by the preceding leading-unit argument. Then the reduced F₁ and T have an actual common finite residue in u at the reduced r. Consequently their further resultant in u vanishes at the reduced r, independent of the choice to pad or use the actual polynomial degrees of T in the finite field. But the replay proves in each of the 24 residue fibres that each further resultant is coprime to the reduced R₀. This contradicts the actual r root, in both sections 2 and 3. The diagnostic higher degrees printed/checked by the replay are not additional assumptions about integral roots.

## 5. Reproduce and remaining scope

The nested exact finite polynomials are computed by FLINT. For each pair the script also verifies its gcd independently by stdlib Euclidean division and evaluates both resultant levels at four independent full-degree scalar test points, checking their values by the Euclidean scalar resultant formula. This is an independent arithmetic audit of the contacts, not a claim of a full second interpolation of the large nested polynomials.

~~~sh
bash replay.sh       # python-flint required
sha256sum -c SHA256SUMS
~~~

The earlier active zero before fourth and the fourth/fifth gap are now closed. A seventh clean that follows an active zero after the fifth or sixth nonzero head still needs a proof; a later proper clean remains open as well. No new Lean or unrestricted width claim is made.
