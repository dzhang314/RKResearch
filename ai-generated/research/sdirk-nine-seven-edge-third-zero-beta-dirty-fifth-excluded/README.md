# The third singleton forces a source-only ordinary defect and fixes the fifth pair's sum

Over any characteristic-zero field, suppose a strict SDIRK tableau of ordinary order at least nine has at most thirteen stages, exact active dependency depth seven, ordinary cubic pure rank two and its incoming singleton at height three. **The ordinary quadratic defect is zero at every stage except the actual source.** In the normalized convention below it is exactly half the source coordinate vector. The sum of the two fifth-height shifts is a nonconstant ratio of affine polynomials in the sum of the two second-height shifts, with a physically nonzero denominator. Neither sum is asserted to be constant. The section with this one dirty source is not excluded, nor is any other depth, rank or singleton position. The unrestricted real 13–14 interval is unchanged.

The [nonzero-parameter exclusion](../sdirk-nine-seven-edge-ordinary-third-regular-excluded/README.md) gives β=0. The [dirty-fourth exclusion](../sdirk-nine-seven-edge-third-zero-beta-dirty-fourth-excluded/README.md) shows that only the source and at most one fifth can be dirty. That proof obtains d²=d/2, Hd=0 and individually nonzero R₃ at each fourth, R₂ at each fifth in the all-on chart. For slack start ℓ=2 the [earlier fifth proof](../sdirk-nine-seven-edge-second-slack-third-source-only-fifth-sum/README.md) supplies the same support and live readings; its single free second clock moves on a line of the full two-parameter pencil below. An earlier slack start is impossible at ordinary rank two. Original RK weights are neither equated nor presumed nonzero.

## Build a fourth-grade feature that vanishes through height four

Write N=A/γ−I, h=N1, H=diag(h), Fⱼ=Nʲ1, Rⱼ=bᵀNʲ and d=F₂−L₂(h). Lⱼ(X) denotes the scalar model of Fⱼ for the shifted variable X=cᵢ/γ−1; μⱼ denotes the scalar functional for Rⱼ. Put T=1/γ=7q+2, λ=μ₇(1)≠0, c=3q and a=4q. Here c is the actual third shift; a is a known fourth marked mean and need not be occupied. The first shifts are 1±√2; the two second shifts are x,y. Set s=x+y, p=xy, G=X²−2X−1 and U=G(X)(X²−sX+p). The source is the only dirty stage through height four, with d_source=1/2. R₄d=0 gives R₄,source=0. Hence μ₄(U)=R₄,c U(c) and λ=R₄,c F₃,c give **U(c)=wF₃,c** with w=μ₄(U)/λ. Neither U(c) nor w is inverted, so c=x or y is retained.

Choose j and C so that, with J₁(X)=−w+j(X−c),
$$
 k(X)=U(X)+J_1(X)L_3(X)+C L_4(X),\qquad \mu_3(k)=\mu_3(Xk)=0 .
$$
The columns of this two-by-two system are (μ₃((X−c)L₃),μ₃(X(X−c)L₃)) and (λ,aλ). The latter entries are the original longest-path quantities μ₃(L₄),μ₃(XL₄). Its determinant is a unit in the original degree-eight diagonal field K=ℚ(q), independently of s,p. Thus k depends linearly on U. The actual ordinary feature with scalar model k is
$$
 K_0=U(H)\mathbf{1}+J_1(H)F_3+C F_4-2U(0)d .
$$
It vanishes at the source by its last term, at both firsts and both seconds because U,F₃,F₄ vanish there, and at the third singleton by U(c)=wF₃,c and F₄,c=0. Only the two fourths can contribute to R₃K₀ or R₃HK₀. Their shifts differ and their individual R₃ readings are nonzero. Thus the two zero moments imply **K₀ vanishes at both fourths**. This argument does not ask for seven distinct clocks or a nonzero reading at any stage earlier than the singleton.

## Two independent marks forbid a dirty fifth

Evaluate μ₂(k),μ₂(Xk),μ₂(X²k) on U=G,XG,X²G as the input basis of the construction. The exact original-field result is
$$
 \begin{pmatrix}0&0&0\\0&A&B\\0&C_1&D\end{pmatrix},
 \qquad AD-BC_1\ne0 .
$$
Consequently on the true U those three readings are 0, B−sA, D−sC₁. The last two cannot both vanish for any s over any extension of K. This identity holds in both free head parameters; it is not extrapolated from a line with one second fixed. For instance the lower block at the simple place 191:q138 is ((117,162),(120,67)), with determinant 50. The primary calculation constructs the determinant inverse in K, not just at that place.

Suppose one fifth f is dirty. The source and f then both have d=1/2, and all other d entries vanish. R₂d=0 and R₂,f≠0 force R₂,source=−R₂,f≠0. For every actual ordinary feature v of grade at most four, R₂(d⊙v)=0 by rooted order (2+2+4≤8). Thus v_f=v_source. In particular K₀,f=K₀,source=0. Only the other fifth could contribute to R₂K₀, and its weighted K₀ entry must vanish because μ₂(k)=0. Multiplying this term by h or h² gives zero again, contradicting the impossibility of simultaneous vanishing just proved. No fifth abscissa or individual output weight was divided by.

The source alone is dirty. For the two true fifth shifts e,f, the vector (H−e)(H−f)K₀ vanishes on the whole support of R₂. Its grade-six scalar test gives D−sC₁=(e+f)(B−sA), since μ₂(k)=0. Hence **B−sA≠0** by the nonzero determinant and
$$
 e+f=\frac{D-sC_1}{B-sA}.
$$
The two individual R₂-weighted K₀ readings are (B−sA)/(e−f) and its negative, by their zeroth and first marks. This is not a sign or equality claim for the physical b weights.

## Replays

`python3 -Bu certify.py` reconstructs all three independent input columns, checks the Gram entries directly by normalized repeated primitives and inverts the nonzero determinant over ℚ[q]/D₈ (python-flint 0.9). `python3 -Bu direct.py` independently uses literal eight-row strict matrices with both second-to-third taps live, checks the clean fourth quadratic readings and reconstructs K₀ and its three marked readings by row operations at two split places. The five fixtures at each include a second or a fourth coinciding with c and a fourth coinciding with a first or second; these are not claimed to be whole tableaux. `python3 -Bu kernel.py` checks six finite determinant/unit receipts; `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks their fresh public imports. The physical proof, original-field computation and finite Lean receipts are separate.
