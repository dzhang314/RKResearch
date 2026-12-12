# Low rank-nineteen last double: the four-dimensional fifth has a single-clock cubic

## Exact scope

Take an original real width-twenty order-fourteen DIRK tableau with (e6,e7,e8,e9,e10,e11,e12)=(12,14,15,16,17,19,20). Assume M3=L+R ξ with a two-dimensional clock-invariant local core L, ξ perpendicular to L, and support M7 equal to R0=support L union support ξ. Assume f5=4. This is the exact equal-support two-local-line cell, not the strict support case or any general rank-window bound.

In that cell the original cubic pure line F3 is invariant under the clock, is exactly F4 intersect K for the rank-two mask K of the equal-support reduction, and is supported on the clock of the first nonzero physical stage. In particular it is disjoint from the active ξ raws, and that first nonzero physical stage lies in a genuine unweighted ghost class of K. There is one further useful identification: the one-dimensional projected fourth trace is itself the generator for the successive affine, quadratic and cubic projected pure traces. This does not exclude the cell.

## Proof and the ambient quotient

The exact cyclic-regular ingress §1 and shared forward facts of the equal-support proof §1 give original C(2), literal zero first row, f3=1, f6=5, f7=6, and the actual clock advances CF_j subset F_(j+1). The equal-support proof §2 gives the invariant K subset F5 of rank two, f4=2, and exactly one visible fourth direction modulo K. Thus F4 intersect K has rank one. It also excludes an invariant line in the two-dimensional quotient V=F5/K, via the preimage rank-three invariant mask argument. The f5=4 single exit gives F6=F5+CF5, and the common forward rank argument gives F7=F6+CF6.

Precisely, C induces an operator C_bar on the ambient space R^20/K because CK subset K. Define V as the image of F5 in that ambient quotient. No assertion C_bar V subset V is made. An invariant line in V means a line contained in V which is invariant under the ambient operator. Its full preimage is an invariant rank-three subspace contained in F5, exactly the premise of the canonical obstruction. This is the “invariant line in its actual clock exit” forbidden in §2.

If F3 were not in K, its image would be the entire one-dimensional image of F4. Since CF3 subset F4, this image would be invariant under C_bar, contrary to the preceding no-invariant-line result. Therefore F3 is the one-dimensional F4 intersect K. Because C preserves K, the inclusion CF3 subset F4 gives CF3 subset F4 intersect K = F3. Thus every nonzero vector of F3 is a C eigenvector, and its nonzero entries all occur at one numerical clock.

The actual cubic defect g=A c^{elementwise 2}−c^{elementwise 3}/3 generates F3. For completeness, let i be the first physical raw with c_i nonzero (such a raw is required by the ordinary first scalar moment). C(2) is the original equation A c=c^{elementwise 2}/2. All earlier c entries are zero, so at i this equation gives a_ii=c_i/2; then g_i=(c_i/2)c_i²−c_i³/3=c_i³/6 is nonzero. It follows that the eigenclock is c_i. By the construction of K (off-R0 axes and unweighted indicators of disjoint core groups), every mask is zero on the active ξ raws and is entirely ordinarily unweighted in the normalized physical mask sense (for a group, its ordinary pool is zero, not necessarily each raw b_i). Since g_i is nonzero, i is in one of those genuine mask classes. The formula for g identifies a defect, not a new scalar-order assumption.

Finally take h in F4 outside K, and its nonzero image h_bar. The images h_bar,C_bar h_bar both lie in V by the true clock advance. They are independent, since dependence would make the h_bar line invariant in V. Thus V is h_bar times the affine clock polynomials. The stated C advances and equalities give the projected F6 and F7 traces as h_bar times the quadratic and cubic polynomials, respectively. This is a statement in the ambient quotient by invariant K, not a claim that C acts internally on F5.

## Scope limits

The f5=4 ranks do **not** establish F5=F4+CF4. In fact the invariant cubic just proved forces F4+CF4 to have dimension at most three: write F4=F3+R h, and use CF3 subset F3. An actual extra fifth direction is still possible; a final contradiction would require eliminating it by an additional argument. The f5=3 formula F5=F4+CF4 from the separate low-rank ingress cannot be imported. No arithmetic, Lean, or unrestricted change (real DIRK14 remains 20–21).

## Exact direct inputs (relative to ai-generated/research)

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-last-double-two-local-lines-equal-support	bb8f8be010d3689f8ce4641c4782e97cc6dafe868a794778020045cea2ce6c4b
dirk14-width-twenty-low-nineteen-last-double-cyclic-regular-complete	8eec7beef03faadcbb5294b9b4f7ca0ec0f9d57c170f0faeddb931fa410961ec

The first pin's §2 supplies K, its invariant-line obstruction and the one visible fourth; the second pin's §1 supplies the common literal f3 and F6-to-F7 steps. The ambient C advance is the original clock primitive law, used in both pins. The f5=4 F5-to-F6 single exit is the common actual E6=E5+CE5 cited and used in the equal-support §2.
