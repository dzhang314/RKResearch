# No real ten-stage tableau on the whole mixed-quintic, quadratic-reverse silent-eighth star front

In the strict ten-stage SDIRK8 chart with one quadratic defect at the ordinarily and reversely silent first row, nine distinct later clocks, and an actually reverse-live ordinarily silent eighth, the **star** head cannot have a quadratic reverse numerator and a genuine mixed quintic shape. This includes both coprime and shared-numerator cases. The proof works over every characteristic-zero field by passage to its algebraic closure. The real strict stage interval is still **10–11**: the arithmetic head with regular fifth cross, other placements, and other support/defect patterns are not excluded by this proof.

The last obstruction is that every root of a previously necessary degree-135 diagonal divisor is either a forbidden physical coordinate or a projective intersection at infinity. The proof *constructs* the extraneous factors and their multiplicities over the original number field. It does not discard a candidate because a nonzero amplitude, gap, or denominator happens to reduce to zero.

## Exact parents, ranks, and what has to be exhausted

Use the [physical five-row pencil and its actual guard ledger](../sdirk-eight-silent-eighth-star-four-gauss-contacts/README.md), the [true sixth shape row and lifted cuts](../sdirk-eight-silent-eighth-entire-star-finite/README.md), and the [monic ordinary weight row, exact net factorization, and degree-135 cap](../sdirk-eight-silent-eighth-star-monic-nodal-component/README.md). These hypotheses include the nonzero actual fourth and fifth amplitudes. The [other star fifth, including its singular branches, was completely excluded](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-regular/CUBIC-STAR-EXACT-COVERAGE.md). In the remaining noncubic phase, \(g=\gamma\ne0\), \(a=gA,b=gB,q=gs,v=gy\) are the actual clocks 2–5, \(A=2+2t,B=2-2t,2t^2=1,y=(3s-1)/2\). The rear pegs are \(x=1-g,c=x-gu\), with \(u^3-4u^2-u+2=0\), \(k=1+2u-u^2\). Work over \(K=\mathbb Q(t,u)\). The three shape basis polynomials are \((X\ell_4,-\ell_4,\ell_3)\); a genuine monic shape is \(S=(X-\rho)\ell_4+\eta\ell_3\), \(\eta\ne0\). The four original shape rows are \(W_0,\ldots,W_3\), the actual fifth profile and signed fifth are \(W_4,W_5\), and the **monic** four-early-weight row is \(W_6\).

The previous work excludes the entire \((9,3)\) factor of the lifted clock net. Write \(B_*(g,s)\) for its remaining \((22,12)\) factor and \(J_*(g,s)\) for the \((44,21)\) static coefficient determinant. Define \(m_{ijk}=\det(W_i,W_j,W_k)\), now **raw**. With fixed (padded) Sylvesters put
\[
 Z=\operatorname{Res}_z(m_{046},m_{346}),\qquad
 T=\operatorname{Res}_z(m_{012},m_{013}),\qquad
 H=\operatorname{Res}_s(B_*,J_*),\quad
 R=\operatorname{Res}_s(B_*,Z),\quad L=\operatorname{Res}_s(B_*,T).
\]
The \(z\)-degree pairs are \((1,2),(3,4)\); the fixed \(s\)-degrees for \(Z,T\) are respectively **122,161**. Each actual star diagonal is a common finite root of \(H,R,L\), including specialized leading losses, because its *same* fourth and ratio give common roots of the successive fixed determinants. The previous proof finds \(\deg H=990\) and \(\deg\gcd_K(H,R,L)\le135\); both residue places retain the full primary degree, and the joint quotient's dimension can only increase after specialization.

## All 135 degrees, accounted for in characteristic zero

The following is the monic joint gcd, up to its irrelevant scale:
\[
 \boxed{\quad g^{28} G_{39}(g) G_{30}(g) G_{12}(g) P_9(g)^2 P_4(g)^2 .\quad}
\]
The five named positive-degree factors are squarefree, pairwise coprime, and prime to \(g\), as verified by univariate Euclid over \(K\). The table explains why the factors occur and why none can describe a true tableau.

| Factor | Contribution | Reason it is nonphysical |
| :--- | ---: | :--- |
| \(g\) | 28 | The strict diagonal is nonzero. |
| \(G_{39}\) | 39 | The unique possible fourth forces the forbidden vanishing of the fifth amplitude slope. |
| \(G_{30}\) | 30 | The static fifth and monic ordinary row force a shape zero at ordinary nonhole \(a\). |
| \(G_{12}\) | 12 | The unique possible fourth has its forbidden zero amplitude. |
| \(P_9\) | 18 | Both exact fourth roots make the already-paid physical head-graph pivot zero; the other factor is impossible. |
| \(P_4\) | 8 | A double common intersection at fourth-clock infinity; it has no real diagonal, or even a common finite fourth over its full field algebra. |

The lower bound from this product is 135 and equals the independently established upper bound. It suffices to prove each original-field multiplicity and exclude the factors. The argument below does both; a multiplicity at infinity is not counted as a real stage.

### 1. The strict diagonal origin contributes 28

For \(H\), take its original \(33\times33\) Sylvester matrix over the power-series ring \(K[[g]]\), initially truncated modulo \(g^{12}\). Inside a working block use **only a pivot with nonzero constant coefficient**. Its inverse computed by doubling precision is checked by multiplication at the current precision. Invertible row/column operations remove this one unit without changing determinant valuation. If no unit entry remains, every entry is divisible by \(g\); divide the whole block entrywise and reduce precision by one, extracting one power per row from the determinant. The successive exact block sizes are
\[
               4,4,4,4,3,3,2,2,1,1 .
\]
The sum is 28; positive precision remains. This certifies \(g^{28}\mid H\) in \(K[g]\), without treating a nonunit power-series pivot as invertible. For \(R,L\), the raw \(g\)-valuations of \(m_{046},m_{346},m_{012},m_{013}\) are \(4,7,4,4\). The actual \(z\)-resultant homogeneities and the outer first degree twelve force at least \(12(2\cdot4+7)\) and \(12(4\cdot4+3\cdot4)\) powers respectively, more than 28. The true \(g\ne0\) comes from strictness, not from any reduction.

### 2. The two head-zero fields and the lost-fourth field

Put \(e(X)=(X\ell_4(X),-\ell_4(X),\ell_3(X))\). For \(w=s,y\), let \(C_w\) be the exact quotient
\[
 \frac{\det(e(a),e(b),e(gw))}
 {t\,g^3(w-A)(w-B)} .
\]
These are rational polynomials of bidegree \((9,3)\); the code checks each division. The symbols \(E=4E_A\) and \(H_4(s)\) are the [actual noncubic fifth slope and true fourth amplitude](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth). The original-field \(\operatorname{Res}_s(C_s,E)\) is a single irreducible rational degree-39 polynomial up to scale: this defines \(G_{39}\). The factorization of \(\operatorname{Res}_s(C_s,C_y)\) is \(g^9\) times simple rational factors of degrees 30, 9, and 6; the degree-30 factor defines \(G_{30}\). The degree-nine rational factor here is **not** the terminal \(P_9\) below. Define \(G_{12}\) as the **second**, lost-fourth factor \(G_1\) of the [fifth-row rank-zero ledger](../sdirk-eight-silent-eighth-star-unique-shape-rank/README.md#exactly-two-candidate-fields-for-total-fifth-row-loss), not the previously excluded \(G_0\).

For \(G_{39},G_{30}\) the respective joint gcd in \((\mathbb Q[g]/G)[s]\) of \((C_s,E)\) or \((C_s,C_y)\) is exactly \(s-s_G(g)\); for \(G_{12}\) take the previously computed \(s_G\). At these known fourths the exact source evaluates \(B_*=J_*=0\), and **all four raw minors** in \(Z,T\) vanish at \(z=0\). Thus every root of each squarefree \(G\) contributes to all three required projectors. The unphysical ratio zero here witnesses the factor, not an actual tableau.

Under \(G(g)=0\), do not infer that a physical fourth must be the displayed false one without proof. Exact division yields \(B_*=(s-s_G)B_{11}\) in the entire \(G\)-algebra. The fixed resultant \(\operatorname{Res}_s(B_{11},J_*)\) is a unit of that algebra. For each of the three cases the checker verifies full degrees 11,21 and a Bézout identity against **all** of \(G\) at each of \((1129,203,238),(1783,79,191)\); the degree of \(G\) does not fall. Therefore the characteristic-zero outer resultant is nonzero and no other finite fourth can occur on any component, allowing for intersections of the coefficient fields.

On \(G_{39}\), \(E(g,s_G)=0\) exactly, impossible on the true star since \(E_A=E_\tau\) here and simultaneous slope loss is excluded. On \(G_{12}\), \(H_4(s_G)=0\) exactly. For \(G_{30}\), the shape \(v_H=e(a)\times e(b)\) is nonzero at a physical point since \(a\ne b\) and \(\ell_4(a)\ell_4(b)\ne0\) by [the two real head-contact exclusions, also proved over characteristic zero](../sdirk-eight-silent-eighth-star-four-gauss-contacts/README.md). By the defining two head cubics it vanishes when evaluated at all four early pegs, in the sense \(e(e_i)\cdot v_H=0\). Thus it kills both \(W_4\) (its three-head interpolant is zero too) and \(W_6\) (the four actual monic input values are zero). At the forced fourth, the **first coordinate** of \(W_4\times W_6\) is a unit in the whole \(G_{30}\)-algebra, checked independently of the other coordinates. Hence these two rows have rank two, and any true shape would be proportional to \(v_H\), forcing \(S(a)=0\). The original ordinary signed-read nonhole has \(S(a)\ne0\). This argument does not presume rank two of the static pair off this field.

### 3. The terminal affine law, with both forbidden fourths retained

Let \(L_\ell(Y)\) be the affine interpolant of \(\ell_4(gA)/h_a,\ell_4(gB)/h_b\) at \(A,B\), and \(\widehat L(X)=g L_\ell(X/g)\), a polynomial expression. Normalize to monic in \(g\)
\[
       P_9(g)\ \propto\ k\widehat L(c)\ell_4(x)-2\widehat L(x)\ell_4(c).
\]
Write \(D(s)\) for the [true nonzero head-graph pivot](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth), not the ordinary nodal polynomial. In \((K[g]/P_9)[s]\) its quadratic leading coefficient is an exact unit, and its monic normalization \(D_2\) has unit discriminant. Both distinct roots must be retained. Source division gives \(B_*=D_2B_{10}\) and \(D_2\mid J_*\). Put \(\Delta=g^2(B-A)(s-A)(s-B)H_4(s)\). At
\[
        z_0=\Delta\widehat L(x)/(g\ell_4(x))
\]
all four original minors in \(Z,T\) vanish modulo \((P_9,D_2)\); the displayed denominator is checked to be a unit of the entire ninth-degree algebra. One explanation for these spurious zeros is that at \(D=0\) the early Legendre values themselves admit the affine two-head profile. The proof uses exact remainder identities for the raw minors. It does not evaluate an actual ratio at a singular source location.

There are two *distinct* common fourths over every root of \(P_9\), in each of the three fixed \(s\)-Sylvesters for \(H,R,L\). The two Vandermonde evaluation vectors are independent; every determinant consequently vanishes to order at least two in \(g\) at that root, even if other nodes or leading coefficients also specialize. Equivalently, the order of a determinant over a local polynomial ring is at least the corank of its reduction. This proves \(P_9^2\) divides all three characteristic-zero projectors.

For an actual solution, \(D\ne0\) would instead require \(B_{10}=0\), along with \(J_*=Z=0\). The resultant of \(B_{10}\) and \(J_*+Z\) is a **unit** in the entire ninth-degree algebra. In both independent places \(B_{10}\) has degree ten with a leading unit on the whole algebra. Reduce the sum's coefficients modulo \(P_9\); the fixed bound 122 is preserved by multiplying a shorter resultant by the required power of that leading coefficient. The full \(P_9\) has gcd one with the result. Thus no physical fourth off the forbidden pivot zeros exists.

### 4. The last field is an infinity intersection, not a finite fourth

The exact \(g\)-gcd of the leading \(s\)-coefficients of \(B_*,J_*\) is \(g^3P_4\), where
\[
 P_4=g^4-\tfrac12g^3+\tfrac3{28}g^2-\tfrac1{84}g+\tfrac1{1680}.
\]
It has **no real root**: \(1680P_4=1680(g-1/8)^4+(45/2)(g-11/72)^2+149/2304\). For the characteristic-zero result, reduction modulo \(P_4\) removes one actual leading term from each clock polynomial. Their remaining **11 and 20** degree \(s\)-parents have unit resultant in the entire \(P_4\) algebra at both places, with the full reduced formal degrees. Hence they have no common finite fourth even over the algebraic closure.

For the double multiplicity of \(H\), work modulo \(P_4^2\) in the reciprocal fourth coordinate \(h=1/s\). Write \(b_j=[s^j]B_*\), \(j_i=[s^i]J_*\). The source checks that \(b_{11}\) is a unit modulo \(P_4^2\). The element \(h_0=-b_{12}/b_{11}\) there is divisible by \(P_4\), so \(h_0^2=0\), and **both** exact identities \(b_{12}+b_{11}h_0=j_{21}+j_{20}h_0=0\) hold in that quotient. Thus the two reversed polynomials have a common root over \(K[g]/P_4^2\). Their monomial evaluation vector has a unit coordinate, so the fixed Sylvester determinant vanishes over this ring (column operations give a zero column). Reversing both fixed-degree polynomials changes their resultant at most by sign; hence \(P_4^2\mid H\).

For \(R,L\) the exact coefficient-degree upper bounds of the respective inner \(z\)-Sylvesters are only 112 and 101 in \(s\), by the maximum weight of a determinant term using the literal coefficient supports. Their formal outer bounds remain 122 and 161. Hence both projectors contain at least two additional powers of \([s^{12}]B_*\), not a formally canceled leading coefficient. Since \(P_4\mid [s^{12}]B_*\), this proves \(P_4^2\mid R,L\).

## Real and independent reproduction

The three rational finite fields of degrees 39, 30 and 12 have respectively **15, 12 and 12 real diagonal roots**. [Exact Sturm counts, squarefreeness and disjoint strict rational brackets](real-replay.txt) confirm these are actual real alternatives, not vacuous complex eliminations. The brackets locate the named roots; the full surrounding intervals are not excluded. The degree-nine case is eliminated without choosing an ordering, and the degree-four case also has the explicit positive-square proof above.

With python-flint 0.9.0, run `python3 closure.py`, `python3 direct.py`, and `python3 real_roots.py`. The [original-field checker](exact-replay.txt) and the real-root checker accept the customary `--graph PATH` and `--vectors`. The [independent direct 1783 replay](independent-replay.txt) starts from 52 diagonals × 50 literal physical fourth clocks with held-out interpolation checks, constructs the complete degree-135 gcd independently, and checks its equality to the displayed divisor coefficient by coefficient. On the degree-30 branch it separately removes the known zero ratio from the two original raw terminal minors and verifies the remaining cofactors are incompatible. Neither program treats an absent finite-field tableau as a characteristic-zero exclusion.

The [six complete finite Bézout gates, all 39 real bracket signs, positive quartic coefficient identity, and the divisor-degree census](../../lean/RKCert/ReviewedNative/SDIRK8EntireStarClosed.lean) compile with only Init on [four stock Lean releases](portable-replay.txt). The physical reductions, exact characteristic-zero divisibility and valuations, and stars-to-global-stage scope remain mathematical/source proofs rather than an end-to-end Lean SDIRK8 theorem.
