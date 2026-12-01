# The six outer opening clocks are distinct

Over every characteristic-zero field, in any strict common-diagonal, lower triangular ordinary order-at-least-eight tableau of width at most ten, the clocks at the first three and last three chronological stages are **six distinct field elements**. No feasibility assertion or change of the real minimum 10–11 follows. Full-width, individual nonzero weights and defects, and an actual nine-edge chain are consequences of the preceding [shape](../sdirk-eight-width-ten-full-active-chain/README.md) and [all-dirty](../sdirk-eight-depth-nine-finitely-many-tableaux/README.md) results, not additional restrictions.

## The five possible new contacts

The actual normalized openings are
```
t_f(k)=γ(1+ku),     t_r(k)=1−γ(1+kv),       k=0,1,2.
z_f(k)=Z_k(u),       z_r(k)=λ Z_k(v),
Z(s)=(1,β,−βj/k₀),   β=1+2s−s², k₀=4s−β(2−s), j=4s³−12s²+3s+2.
```
The [true end formulas](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md) and [full-chain guards](../sdirk-eight-depth-nine-finitely-many-tableaux/README.md) give γλ≠0; s, s−1, s−2, β, k₀, j are nonzero at each end, and u≠v. Hence each triple separately already has distinct clocks. The [previous midpoint packet](../sdirk-eight-depth-nine-regular-half-diagonal-impossible/README.md) rules out contact (0,0), which would give γ=1/2. Fix a contact t_f(i)=t_r(j)=C, and put D=2+i u+j v=1/γ. Reflection interchanges the two end triples; its true normalized defect ratios are allowed to change. Applying the same necessity in the reversed orientation leaves five ordered types i≤j besides (0,0). No comparison of an individual original output weight with its reversed counterpart is involved.

At a contact the two physical defect values Z_i(u), λZ_j(v) differ: [physical pairs are all distinct](../sdirk-eight-depth-nine-finitely-many-tableaux/README.md). The true even Legendre equation is L(t)=z(A(t)+Bz), with deg A≤2 and L(t)=70t⁴−140t³+90t²−20t+1. The difference of the two true equations, or the product of their two roots, gives
```
K=L(C)/(Z_i(u)Z_j(v)),              λ B=−K.
```
This deduction also works without assuming L(C) or B nonzero (subtract, use distinct defects, substitute). Interpolate D_f,D_r through *locally normalized* Z on the two triples, and P_f,P_r through L(t)/Z on them; all four have degree ≤2 in the same physical clock. On their own three nodes,
```
P_f=A+B D_f,                 P_r=λ A+Bλ² D_r.
```
These are polynomial identities. Consequently P_r−K D_f=λ(P_f−K D_r). At t=C both sides vanish identically before imposing a rank condition. Divide each quadratic polynomial by t−C and take the coefficient determinant of the two remaining linear forms: E=0. This necessary equation is valid even when either form vanishes or loses its linear coefficient. The primary evaluator uses y=(t−C)/γ, Legendre D⁴L((1+i u+y)/D), and the exact Lagrange differences of the interpolants on y=(k−i)u or (j−k)v. The alternate path reconstructs E by the actual calibrated quartic cofactors. With the notation h_f,h_r,q₀,q₂ in the [quartic pencil](../sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/README.md), h_f q₂ Z_i(u)Z_j(v)+h_r q₀ L(C)=0. No fourth-site division is needed in forming either E or the second equation S.

S is the [true clock cofactor Segre equation](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md), not a projected coincidence of unrelated minors. Its original γ-degree is exactly 42. Substitute γ=1/D in S,E, clearing powers of D. Divide **only** exact powers of the above one-end units, D, u−v and numerical content. For i=j both primitive equations are symmetric; take σ=u+v, π=uv by exact polynomial descent with no discriminant division. For i≠j let x=u,y=v; for i=j let x=σ,y=π. Write M_d(x) for an irreducible polynomial of degree d, different in each row. Up to nonzero scalars the *full padded* y-resultants are:

| (i,j) | bidegrees S; E | original resultant |
|---|---|---|
| (0,1) | (18,60); (7,16) | (x−2)¹²(2x²−6x+3)³ M₆₉₀ |
| (0,2) | (18,60); (7,16) | (x−2)¹²(2x²−6x+3)³ M₆₉₀ |
| (1,1) | (60,18); (17,8) | (x−4) M₆₂₃ |
| (1,2) | (60,60); (16,16) | (x−2)¹²(2x²−6x+3)³ M₁₂₁₂ |
| (2,2) | (60,18); (17,8) | M₆₂₄ |

A finite common y gives a root of this original x-resultant, including leading-coefficient drops. The two boundary factors in asymmetric roles are not discarded en bloc: x=2 is a paid opening exclusion; in ℚ[x]/(2x²−6x+3) the specialized original y-degrees are **57 and 15** and the monic gcd is 1, for all three asymmetric roles. Thus the quadratic factors encode only projective boundary, not a physical finite y. Independently two split reductions retain exactly 57,15 with gcd 1. For (1,1), at original σ=4 the finite π-gcd is exactly π−4; the two actual ratios would both be 2. The remaining M_d are irreducible over ℚ: every proper factor would contribute its degree as a subset sum in every full-degree, squarefree finite factorization; the complete recorded subset-degree intersections are {0,d}. The primary path computes and factors the integer resultants. The literal path completely rebuilds the five primitive integer resultants by CRT: for y-degrees m,n each coefficient of the Sylvester determinant has absolute value at most ||S||₁ⁿ||E||₁ᵐ: on the unit circle apply the row Hadamard bound pointwise, then Cauchy’s coefficient formula. The x-degree cap is min(n degₓ S+m degₓ E, n deg S+m deg E−mn); the latter uses the fixed weight mn in leading-order determinant terms. Center the coefficients only once the product exceeds twice their proven bound. The two constructions compare hashes of the complete coefficient arrays, not just degrees.

## Original fields and two complete residue places per role

Identify the field of any chosen original x with ℚ[X]/M_d by its named generator. A simple root x₀ of its full-degree reduction gives a place of that same number field; extend the place to an algebraic closure and, if necessary, an overfield carrying the physical tableau. At the listed place both S(x₀,y) and E(x₀,y) retain their full displayed y-degree. In particular S has unit leading coefficient, so every y of an actual common finite solution is integral there (the equation gives a monic polynomial after localization). The residue gcd is monic linear, forcing the listed y₀. For i=j both ordered roots are integral via the monic X²−σX+π; all relevant residual arguments use its **whole quadratic algebra**, including both roots, whether it is irreducible or split. For i≠j they are already the named x and y. For both types, D and all one-end guards are checked units at every actual tested residue, separately from characteristic-zero nonvanishing.

| (i,j) | (p,x₀,y₀): true forward fourth residual norm |
|---|---|
| (0,1) | (1013,726,502): 1; (1021,622,209): 47 |
| (0,2) | (1009,402,789): 681; (1021,298,494): 530 |
| (1,1) | (1009,349,501): 421; (1013,885,867): 337 |
| (1,2) | (1009,662,53): 572; (1019,726,957): 153 |
| (2,2) | (1031,261,287): 943; (1033,999,469): 97 |

The calibrated clock and quartic leading cofactors and the quartic second cofactor are separately units at each place, earning the *actual* ordinary fourth dimensionless clock X=J₁/(γJ₀) and coefficient B=q₂/q₁ there. The necessary [original fourth-row cubic](../sdirk-eight-depth-nine-finitely-many-tableaux/README.md#once-the-ratios-are-fixed-there-are-at-most-three-ordered-fourth-clock-pairs) then evaluates to a unit (norms above). At asymmetric roles the printed norm is the square of a base-field element embedded as a constant in a split quadratic ring; no extra assumption on the two ratio labels is made. At symmetric roles it is the actual norm in the ordered-root algebra. Thus the contradiction applies to **every original embedding**, not only the listed numerical residues. For (2,2) the tempting p=1021,σ=332 loses both π-leading terms; it is not used. A separate literal check at the ten good places rebuilds the paid rooted clock rows and actual fourth-stage tap adjugates, and applies a different fourth-stage compatibility wedge. It also checks the two original pole boundary images for every asymmetric role. These wedge numbers need not equal the tabulated residuals.

**Reproduction** (python-flint 0.9.0 and SymPy): `python3 -Bu certify.py`; `python3 -Bu direct.py`; `python3 -Bu kernel.py`. Allow a few minutes for each of the two full integer reconstructions, particularly role (1,2). `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` compiles the [portable module](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineSixOuterClocks.lean) and a separate public consumer on stock Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The five finite degree intersections and ten finite norm identities are checked by the kernel; the order-condition, geometry, true-field transfer and integer reconstruction are source proofs. This packet follows the original rank-three and midpoint packets, and does not assume distinctness of any additional middle clock.
