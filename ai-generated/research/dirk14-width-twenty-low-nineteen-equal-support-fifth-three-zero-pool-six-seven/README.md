# Low rank-nineteen last double: exclude six and seven zero-pooled signed labels

## Scope and conclusion

Take an original real width-twenty order-fourteen DIRK tableau with genuine ranks
(e6,e7,e8,e9,e10,e11,e12) = (12,14,15,16,17,19,20), M3 = L + R ξ, L a two-dimensional clock-invariant local core, and ξ orthogonal to L. Suppose the support of M7 is exactly R0 = supp L ∪ supp ξ, and f5 = 3. Let S = supp ξ and n be the number of distinct numerical clocks among S. “Zero signed pools” means the sum of the entries of ξ at each numerical clock is zero. This is not an assumption about the ordinary output weights b.

In this zero-signed-pool cell, n=6 and n=7 are impossible. A separate count at the end shows the only remaining zero-signed-pool possibility is n=8, a live fourth signed mark on every active clock, and at most one active clock where the E6 trace has rank three. The n=8 possibility, live ξ pools, and the unrestricted real bound 20–21 are not decided here.

**Proof idea.** First find a nonzero fourth-grade vector that vanishes on the signed support. This lowers the maximum rank of the restriction. With six clocks, the local ranks already exceed that maximum. With seven, the signed square condition forces the fourth-grade values to be constant on each clock; the ordinary quadrature then rules the case out. A final count leaves only the eight-clock case described above.

## 1. Exact rank and a nonzero fourth vector invisible on ξ

Use P_j for the polynomials of degree at most j. The pinned equal-support reduction gives
M4 = L + ξP_1(C) and B7 = L + ξP_4(C) ⊂ M7 with rank seven. The signed ξ moments vanish through degree ten and n≥6, also in the all-zero-pool case. Every raw outside R0 is ordinarily unweighted; the literal first raw belongs to R0 and has clock zero and zero value on F_j. The common forward ranks give f4=2, f6=5, f7=6, the original clock advances, E10 = Σ_{j=0}^4 C^jE6, and, specifically at f5=3, F5=F4+CF4. In this case the actual E5=E4+CE4 and E6=E5+CE5+R z for some z∈F6 follow from the same direct scalar splits and §3's one-extra-sixth structure. The equal-support reduction excludes both a clock-local representative of M7/B7 and an E5 trace on S confined to P_5(c).

Write S_s for the actual ξ-active subset at clock s; ξ_s is the restriction of ξ to that set, zero-extended as a vector on all twenty raws. Each ξ_s is perpendicular to L by invariance under C and the spectral projectors onto individual clocks. In particular ξ_s is nonzero and not in L. Every clock-local vector in M3 is in L: otherwise projecting its ξ component to another active clock would require a nonzero vector proportional to ξ_t to lie in L, contradicting orthogonality. Therefore every clock-local relation on the actual E6 trace is in L, since that relation kills every C^jE6 and hence E10. For a subset of one physical clock the trace annihilator is exactly the part of L supported within that subset, not all the L directions of its numerical clock.

Pointwise multiplication by any genuine E4 vector preserves L. To see this, split L into its clock-local parts. A product of one such row with an E4 vector lies in M7 by the 4+6=10 pairing, and is clock-local. It lies in B7 because the extra direction in M7/B7 has no local representative. Its ξ-polynomial component is zero by orthogonality at the at-least-five other active clocks (degree at most four), so it is in L. In particular every ξ-times-E4 product is perpendicular to L.

Thus the E4 trace on S equals P_4(c)+R u|_S for some actual u∈F4 whose ξ product escapes B7; if there were no escape, E4+CE4 would have a fifth trace confined to P_5(c), already excluded. There is exactly one such escape direction, since dim M7/B7 = 1. In particular
    M7 = L + ξP_4(C) + R (ξ ⊙ u).
The same pairing justifies ξ ⊙ u ∈ M7. Every occurrence of multiplication by ξ here is pointwise on the original physical raws.

There is a nonzero f∈F4 with ξ⊙f∈B7 by f4=2. By perpendicularity to L, f has scalar trace P(c) on S with deg P≤4. Its ordinary mark b⊙f=ξ T(c)+ℓ has deg T≤1 and ℓ∈L (true M4). Let B(x) be the nodal product of all clocks supporting L; it has degree at most two since L has dimension two. Then pointwise on the full physical tableau,
    b_i B(c_i) P(c_i) = ξ_i B(c_i) T(c_i).
On S use the ordinary mark and Bℓ=0. On R0 minus S the hull B vanishes. Outside R0 both b_i and ξ_i are zero. Multiply by B(c_i)P(c_i) and sum. The signed side vanishes by moments up to degree 2 deg B + deg T + deg P ≤ 9. The ordinary side is ∫_0^1 (BP)^2 by quadrature through degree at most 12. Real positivity forces P=0. Thus a nonzero actual F4 vector, and hence F7 and E6 vector, vanishes on all active ξ raws.

Define k_S = dim(L ∩ R^S), where R^S is the coordinate subspace supported in S. The exact annihilator of the E6 trace on S is M7 ∩ R^S. In the displayed M7 decomposition the ξ terms are supported on S; the L component must separately be supported there. Those ξ terms have rank six (five scalar clock powers and the paid escape) and are perpendicular to L. Consequently
    dim(E6|S) = |S| − k_S − 6.                    (1)
This subtracts only the core relation rank actually supported inside S, even if a same-clock physical subgroup extends to rows with ξ_i=0.

## 2. The exact six/seven-label census

Assume first n≤7 and all numerical ξ pools vanish, so ξ_s paired with the constant equals zero. Since u has grade four, ξ paired with C^j u is zero for 0≤j≤6 (the order-ten adjoint pairing), giving ∑_s s^j ⟨ξ_s,u⟩=0. Vandermonde on the n distinct clocks yields ⟨ξ_s,u⟩=0 for every s. The local E5 trace on S_s lies in span(1,u) by E5=E4+CE4. Thus all ξ_s kill E5 and CE5. Every ξ_s must pair nontrivially with z: otherwise it is a local E6 relation, hence in L, impossible. This also ensures that the one extra sixth direction is genuinely required in this branch.

Let n_u be the number of active clocks where u varies on S_s, and let k_s count the L relations supported in S_s. The E6 trace there is precisely span(1,u,z), of rank 2 plus the indicator that u varies. Indeed z is independent from 1,u by ξ_s, and all three lifts are genuine E6 vectors. Thus
    |S| = 2n + n_u + k_S,
because L ∩ R^S splits into its separate numerical clock pieces. Globally, on S the genuine E6 trace is P_6(c) + span(u,Cu,C²u,z). The scalar rank is n, since n≤7. Modulo functions constant on each S_s, the u-polynomial span has rank min(3,n_u), by evaluation on the varying clocks. The vector z adds exactly one rank even modulo constants and all u-polynomial vectors by the nonzero ξ_s evaluations. Therefore its rank is n+min(3,n_u)+1. Comparing to (1) gives
    n + n_u − min(3,n_u) = 7.                    (2)

At n=6, (2) forces n_u=4. The four genuine F7 vectors u,Cu,C²u,C³u then give four independent active variations, after quotient by functions constant on each S_s. Additionally z,Cz in F7 give two independent directions modulo those four: applying the ξ_s rows kills the scalars and those four, and gives (a+b s)⟨ξ_s,z⟩, so all six clocks with nonzero ⟨ξ_s,z⟩ force a=b=0. This would give active F7 variation rank at least six. But f7=6 and the nonzero f from §1 vanishes on S, so its active variation rank is at most five. Contradiction.

At n=7, (2) gives n_u≤3. The genuine square u⊙u has grade at most eight, so the ξ pairing with C^j(u⊙u), j=0,1,2, vanishes. At a nonvarying clock its ξ contribution is zero by the zero signed pool. Vandermonde on the at-most-three varying clocks now shows ⟨ξ_s,u⊙u⟩=0 separately at every varying clock.

Here is the exact local consequence, for any clock with these three moment zeros and local rank three. Split S_s by actual equal values of u. Its local E6 annihilator is L ∩ R^{S_s}. This space is invariant under coordinate multiplication by u, as proved in §1; applying its finite polynomial projectors onto individual values of u splits it over those subgroups. Thus its orthogonal complement, the local E6 trace itself, splits over these separate groups, and the subgroup trace ranks sum to three. Each subgroup rank is at least one because the unit is present, so there are at most three distinct u-values. The three moment zeros against 1,u,u² imply that each subgroup has zero summed ξ weight by Vandermonde on those values. But a rank-one subgroup has only the unit trace, so all coordinate differences in it are L relations; by ξ⊥L the active ξ entries are then equal and nonzero, so its sum cannot be zero. Every subgroup must have rank at least two. If u varied there would be at least two groups and rank at least four. Contradiction. Thus n_u=0.

## 3. Seven nonvarying signed classes: ordinary zero pools and the literal origin

It remains at n=7 to exclude the nonvarying u. Let u_s be its one value on S_s. Group all R0 physical indices by the exact pair (numerical clock, u value); use only this grouping for the following ordinary pool computation, not for an RK row compression. The core L splits over the groups by its original C invariance and its proved multiplication invariance by u. Each component kills the unit and therefore sums to zero on its group. For every active s, the one group at (s,u_s) contains all its ξ-active raws; call it the dirty group at that clock. There can also be groups entirely disjoint from S: each is contained in the support of L and has a nonzero component of L, so there are at most two of these other groups. Components are disjoint, even if two groups share a numerical clock.

Sum the genuine ordinary row identity b⊙u = ξ T1(c)+ℓ, with ℓ∈L, on each dirty group. The signed pool is zero and the ℓ contribution has zero sum. Thus u_s times that dirty group's ordinary pool is zero. This uses the full group, not a partial subset of its ξ-active members. The signed row ξ⊙u is genuinely the extra M7 direction and has no clock-local representative. On S, u is now constant at each clock; if it were zero except at at most one clock this extra row would itself be local or zero, impossible. Therefore u_s is nonzero at at least two active clocks, and there are at most five nonzero dirty ordinary pools.

The total ordinary quadrature must have at least seven distinct clocks with nonzero numerical pool: otherwise its nodal product squared has degree at most twelve, quadrature zero, and strictly positive integral. All off-R0 weights are zero. The five possible dirty pools and at-most-two other groups therefore must all be nonzero at seven different clocks. This counting does not identify a zero dirty pool with a zero raw ordinary weight or with a zero total numerical pool; coincidence of two nonzero constituent group pools would reduce the total support count and is ruled out here. The seven ordinary pooled clocks are the Gaussian grid, since their nodal hull is monic degree seven orthogonal to P_6 by exactness through degree thirteen. Equivalently it is the appropriate multiple of shifted L_7, so it does not include zero.

The two non-dirty groups with nonzero ordinary pools spend both core dimensions; hence every raw in R0 minus S is in one of them. Both their clocks belong to the Gaussian support and are nonzero. The literal first raw is in R0 at zero, and so lies in S. Its u-value is zero by purity, and its dirty ordinary pool is zero because no Gaussian clock is zero and there is no non-dirty group at zero. There are only two dirty zero pools, one now known to have u_s=0. Thus u can be nonzero at at most one active clock, contradicting the nonlocal escape. No sign assumption on individual signed or ordinary weights was used.

## 4. Separate necessary reduction for n≥8

Without assuming ⟨ξ_s,u⟩=0 in advance, each S_s still has E6 rank at least two (a nonzero ξ_s has zero pool, so kills the constant, but cannot be a local E6 relation). Its rank is at most three by span(1,u,z). Denote the count of rank-three active clocks by n_3. Then the separate local annihilator ranks give |S|=2n+n_3+k_S. The nonzero F4 vector invisible on S bounds dim(E6|S) by e6−1=11. By (1), 2n+n_3−6≤11. This rules out n≥9 and gives n_3≤1 at n=8.

If all ⟨ξ_s,u⟩ were zero at n=8, the same local span argument of §2 gives n_u=n_3≤1. The square moment test and subgroup argument then show no variation. The trace is at most eight scalar class values plus one z direction, of dimension at most nine, contradicting the exact rank ten by (1) when n_3=0. Finally the sequence ⟨ξ_s,u⟩ annihilates powers through six on the eight distinct clocks, so it is either identically zero or nonzero in all eight coordinates (the usual barycentric Vandermonde null line). The only remaining zero-ξ-pool case is n=8 with the genuine fourth mark live at each active clock and n_3≤1.

No arithmetic, exact finite-field test, or new globally excluded stage width is used.

## Immutable upstream pins (relative to ai-generated/research)

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-last-double-two-local-lines-equal-support	bb8f8be010d3689f8ce4641c4782e97cc6dafe868a794778020045cea2ce6c4b
dirk14-width-twenty-low-nineteen-last-double-cyclic-regular-complete	8eec7beef03faadcbb5294b9b4f7ca0ec0f9d57c170f0faeddb931fa410961ec

The equal-support §1 gives bands, degree-ten signed moments, active-label lower bound, local relation ingress, original literal anchor and ordinary-zero exterior; §3 supplies the genuine fifth clock step, extra sixth direction, and exclusions of localized extra and scalar fifth trace. The cyclic regular §1 supplies the original forward grades and true clock growth common to these ranks. Ordinary marks and scalar quadrature above spend only the stated rooted degree pairings.
