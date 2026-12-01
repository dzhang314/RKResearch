# At depth nine both physical initial step ratios avoid 1 and 2

For a lower triangular tableau over any characteristic-zero field with ordinary order at least eight, common nonzero diagonal g, at most ten stages and exact active dependency depth nine, neither the ordinary nor the unnormalized signed reverse first step ratio can be 1 or 2. In particular, the **original**, unmodified middle clock carrier has full rank on both sides by the [exact rank classification](../sdirk-eight-depth-nine-middle-rank-exact/README.md). This excludes the singly and doubly vertical faces; it does not exclude the regular depth-nine families, nor change the unrestricted strict real interval 10–11.

## Three actual pencil equations and their full original elimination

Choose either orientation with a proposed vertical ratio u=1 or 2 as input. Write x for its selected clock variable, H_u for its grade-two accelerator, and let v be the other true ratio. The ten stages form a single consecutive live chain. Use the [adapted four-input/row theorem](../sdirk-eight-depth-nine-middle-rank-exact/README.md). On input take the genuine grade-three columns NH_u and P_u(C)z, where P_u(x)=(x−g)(x−g(1+u))(x−g(1+2u)) and z is the actual starting column. The third selected clock is 2g or g, so P_u actually kills all first four stages. The opposite rows are the transposes of MH_v and either P_v(Y)z' for vertical v or (Y−aI)H_v for nonvertical v, with M the reversed strict operator, Y=I−C and a the true *other orientation's* third clock (height 3, numbering from 0). The three observed matrices B,K,T are 8! times the pairings with I,C,N in the middle. In physical coordinates the middle overlap consists of selected stages 4,5. Thus B has two invertible restrictions, K represents the diagonal middle clocks, and T represents the strict 2-by-2 matrix with the single consecutive edge 4→5. Without dividing by B or by any eigenvalue gap we have
```
E₀=det(T)=0,
E₁=[s]det(B+sT)=0,
E₂=[s]det(K+sT)=0.
```
The scalar entries are computed on the two divided-power profiles φ_s, with J−gI for N or M and x for C (opposite variable is 1−x). They cost no more than 3+1+3=7. These are not free equations of unrelated numerical pencils.

* **Both ends vertical.** All entries depend only on g. For (u,v)=(1,1),(1,2),(2,1),(2,2) the three original univariate degrees are always 12,11,11, and their complete rational gcds are g²,g³,g³,g⁴ respectively, up to nonzero rational factors. Strictness excludes each case.
* **Only u vertical.** The three E_i are polynomials over ℤ[g,v], each genuinely *linear* in the unknown a, because a appears in a single row of each determinant. Form the three full pairwise a-resultants P_01,P_02,P_12. At any genuine finite a every P vanishes, including if all three specialized linear leading coefficients are zero. Their exact common gcd in ℚ[g,v] is
```
g^(2u+2) v³ (v−1)² (v−2).
```
Only the shown nonzero factors are removed: g is strict, the opposite first ratio v is nonzero by the genuine consecutive feed, and v=1,2 was handled separately. Call the integral normalized quotients H₀,H₁,H₂. Their (g,v)-bidegrees are (16,6),(17,6),(16,6) at u=1, and (14,6),(15,6),(14,6) at u=2. Taking the three pairwise full v-resultants (in lexicographic pair order) gives g-degrees 174,168,168 or 150,144,144 respectively. The complete primitive rational gcd is g²⁴ f₉₆(g) or g¹⁸ f₈₄(g), each f primitive irreducible of the indicated degree, with exponent exactly one. All original coefficients of these two fields are stored in [controls.json](controls.json). Leading coefficients are not assumed nonzero at an unknown physical diagonal: a finite common ratio gives a nonzero monomial vector annihilated by the padded Sylvester matrix even when degrees drop. In particular no singular ratio or simultaneous lost last-clock slope was omitted before finding these fields.

## Extend complete places, then recover all remaining middle clocks

For each irreducible f, the following are separate complete proof places; either row for that field suffices. The fifth-stage clock below is x₄ in the *nonvertical* direction, and x₅ its next clock. All scalars in the table after the first two columns are residues. The square controls are reported up to the fixed sign convention of `physical.py`.

|u|degree|p|g|v|a|x₄|x₅|square residual|ordinary nodal integral|
|:--|:--|:--|:--|:--|:--|:--|:--|:--|:--|
|1|96|67|41|43|18|37|45|9|16|
|1|96|71|68|17|54|61|69|52|51|
|2|84|67|2|34|35|46|16|55|22|
|2|84|71|61|4|56|47|13|12|50|

At each g, f keeps its full degree and has the specified simple root mod p, so it defines a degree-one place on the abstract field ℚ[g]/f (e.g. invert its leading coefficient and lift the root p-adically). Transport that place to the actual embedded diagonal field and extend its valuation to a putative tableau field. It is not claimed that an arbitrary tableau coordinate is integral. The original H₀ keeps v-degree **six** with unit leading coefficient here. Every possible finite v is therefore integral, and the complete reduced gcd of H₀,H₁,H₂ is linear with the one listed v. Then the original E₀ keeps a-degree **one** and the complete gcd of the three E_i is linear; a is integral, with the one listed value. This localizes at no unproved physical pole. It treats the full original number field and every possible real or other characteristic-zero embedding, not just a numerical representative.

Write W=T₁₁≠0, o=T₁₂/W and r=T₂₁/W. The nonzero true W is the live three-consecutive-edge product between the heads. Subtract o times the first input column from the second and r times the first output row from the second. This kills the selected height-4 coefficient of the adapted second input and the selected height-5 coefficient of the second output, respectively. The singleton projections give the *ordered*, unnormalized clock reads in opposite coordinates:
```
x₄=1−(K₁₂−oK₁₁)/(B₁₂−oB₁₁),
x₅=1−(K₂₁−rK₁₁)/(B₂₁−rB₁₁).
```
W, det B and both denominators are units at every counted place. In particular the clocks are integral, and no arbitrary assignment of the two middle roots or distinct-clock assumption enters.

## Genuine five-row reconstruction on the nonvertical side, including silent weights

Work now in this nonvertical orientation, whose first five clocks are g,g(1+v),g(1+2v),a,x₄. For signed inputs let z₀,…,z₄ denote their original individual weights in this order. Forward z consists of ones. We normalize only after showing each starting entry in this local prefix is nonzero. The original source and its first neighbor are live by D₁ and the nonzero adjacent tap. At row 2 the actual H₂=0 gives
```
k (M²z)₂=2s t² z₂,     t=gv,   s=3v−2,   β=1+2v−v²,   k=4v−β(2−v).
```
The two consecutive taps ensure (M²z)₂≠0. The constants k,s,t are units at the proof places and in the original fields. Thus z₂≠0, and in normalized strict coefficients Mᵢⱼ z_j/z_i the true row-2 tap from row 1 equals 2ts/k. This does not assert all tableau entries or all weights integral.

For row 3 and then row 4 let h be its clock minus g, h_j the previous shifts, Y_j the already reconstructed strict readings (M h)_j in the normalized coordinates, d_j=g²/2+g h_j−h_j²/2+Y_j. For now use homogeneous unknowns m_j=M_ij z_j and the *unknown* new starting coordinate z_i. The row sum and two original grade-three laws give
```
Σ m_j = h z_i,
Σ m_j (2h_j²−Y_j−h h_j) = 0,
Σ m_j (h h_j−β d_j) = −h(g²/2+g h−h²/2) z_i.
```
At row 3 these are a square system in all three m_j. At row 4 add the genuine spectral ratio at that **physical row**: (x₄−a)H₄=r (MH)₄, where r=T₂₁/W is the ratio in this opposite input orientation. Here (MH)₄=M₄₃H₃ as H starts at the live singleton 3, and H₃/z₃ is known from the just-reconstructed row. The fourth scalar row can be written
```
Σ m_j [2k(x₄−a) h_j + 1_{j=3} r H₃/z₃]
       = 2s(x₄−a)(h−t)h z₄.
```
Both square matrices have unit determinants at every listed place. In succession, if a new z_i were zero they would force every m_j=0; the consecutive tap from the immediately preceding live z_(i−1) contradicts this. Thus z₃,z₄≠0 in the actual field, and the two normalized row systems have unique integral solutions. This earns the local normalization even if the tableau has other silent weights. H₃/z₃ and the normalized last consecutive taps are also verified units.

With these true five normalized rows let A#=M#+gI, C# their actual clock matrix, d#=A#c−c²/2 and R#=C#A#−A#C#−(A#)². Form the original five columns
```
R#1,  R#c,  R#c²,  R#(M#²1),  d#² .
```
The first four are independent on rows 0–3 in every listed residue. On the fifth row the last column is not in their span, yielding the displayed nonzero residues. N²d, CNd and the **shifted Legendre** degree-four control do give zero residuals; no exclusion uses these zero controls. The independent route gives a nonzero 5-by-5 determinant at each place. The whole true degree-two input space is spanned by those first four *input* columns before R# (saturation gives dimension four and their prefix independence follows also from the R# minor).

* If the nonvertical side is ordinary, d² is in the true ordinary F₄=R E₂. Restricting to five rows contradicts the separating minor.
* If it is signed and B_w d≠0, with B_w=diag(original weights), the [weight-sensitive mirror lemma](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md) gives B_w d=αd′, α≠0 and B_w(d²)/α² in signed Z₄=R'W₂. On the five nonzero individual weights just proved, normalizing each coordinate by its own weight transports this vector to precisely (d#)². The same minor contradicts that membership; no unconditional rule squaring signed rows is used.
* Finally if it is signed and B_w d=0, the vertical end is ordinary. Its first three actual defects are g²[1/2+j(u−u²/2)] for j=0,1,2 by the original singleton row-2 tap. All three are nonzero at u=1 and u=2. Their three individual weights vanish. The other seven ordinary clocks are
```
q,  1−x₅,  1−x₄,  1−a,  1−g(1+2v),  1−g(1+v),  1−g,
```
with q=2g if u=1 and q=g if u=2. Their product nodal polynomial has degree seven and must have ordinary integral zero, even with further silent weights or repeated clocks. The table gives its nonzero integral on each complete place; p>8 keeps all the needed denominators invertible. No fourth weight is presumed zero. These cases exhaust both assignments of the vertical orientation.

## Reproducibility

Using python-flint 0.9.0 run `python3 -Bu certify.py`, `python3 -Bu kernel.py`, and separately `python3 -Bu direct.py`. The primary computes all original projections and reconstructs the four complete number-field places. The literal replay rebuilds the pencil from the actual rooted factorial words, evaluates each linear last-clock equation at 0 and 1, and reconstructs all three diagonal resultants from 199 or 175 consecutive full-degree specializations. The bounds 198=6·(16+17), 174=6·(14+15) hold over the originals. It then reconstructs the true five stages by perturbing each physical tap in the original two grade-three identities and the true head ratio; ordinary permutation minors and an independent elementary-symmetric seven-clock integral all separate. No physical parameter is ruled out because of a residue census alone. `kernel.py` verifies the published 1013 strict cofactor Bézout controls, separating rows and seven actual nodal integrals against the [stock Init source](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineNoVerticalEnds.lean). `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` compiles it and a distinct external consumer; all four tested releases succeed. The graph-to-field transfer is a source proof, not an end-to-end native HasOrder theorem.
