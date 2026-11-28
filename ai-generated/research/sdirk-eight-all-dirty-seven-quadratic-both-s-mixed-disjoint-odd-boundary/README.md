# Mixed-count disjoint \((2,1)\): no centered or antipodal doubled labels

Use the [mixed-count disjoint chart](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-rank/README.md) over a characteristic-zero field. Its actual forward prefix is S,D,D and its actual opposite end observes the third doubled label, together with another singleton. The previous packets allow \(\lambda\ne1\) and \(\Delta\ne0\). This packet excludes any actual doubled clock at the center, or any actual oppositely placed pair of doubled clocks. Equivalently, the true affine \(F_*\) in the centered coordinate cannot be odd. No such center or parity assumption is made about the remaining generic chart.

## Why these are exactly the odd-affine boundary

Use \(y=x-1\), literal endpoints \(0,H\), and centered coordinate \(w=y-H/2\). The three true doubled labels in original coordinates are \(p,q,r\), two observed in SDD and one in the genuine opposite orientation. Their paid relation \(L_3(d)=F_*(d)L_4(d)\), \(L_4(d)\ne0\), holds at each. A centered D forces the centered intercept of \(F_*\) to vanish. Two opposite D labels also force it to vanish: use the oddness of \(L_3\), evenness of \(L_4\), and add their two equations. These deductions use no ordering.

Conversely, if \(F_*\) is odd, then \(L_3-F_*L_4\) is an odd polynomial of genuine degree five. Away from its forced center root, it has at most two opposite sign-orbits of distinct roots, since dividing by \(w\) leaves a quadratic in \(w^2\). Each of the three distinct physical D labels is a root. If none is centered, two of the three must be an opposite pair. This counting even retains repeated roots of the graph factor and does not presume a split graph or reflection of the tableau.

## Six literal surfaces, no missing rank or phase

The six surfaces are
\[
 H=2p,\quad H=2q,\quad r=H/2,\quad H=p+q,\quad r=H-p,\quad r=H-q .
\]
At the forward end use \(p=u,q=2u\) or \(p=u,q=2-u\), with \(u\) the true second offset and their actual paid defects. The three rear laws are A2,A3,star as in the [regular frame](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-rank/README.md#actual-clocks-and-exact-cubic-graph), retaining both literal orders in the star law. Hence these surfaces specialize all six actual law pairs, giving 36 cases. A candidate may be in more than one surface; no disjointness premise is used.

The actual scalar rows are \(M(r)=0\), the reverse S graph equation, and the two \(\beta\)-cleared reverse reads
\[
 \Delta J_r-J_q\Delta_r=\Delta J_t-J_q\Delta_t=0 .
\]
All their original denominators are audited in the regular frame. After specializing one of the six surfaces, first check the true guard polynomials. Arithmetic \(p\) centered always repeats \(q=H\), and reverse A2 with \(r\) centered gives \(t=0\); these account for five identically impossible cases. Every other guard remains a genuine condition, not a generic nonvanishing assertion. Only factors of those true guards are removed. For the three surfaces fixing \(H\), project the remaining equations in \(r\); for the other three project in \(H\). Each output is a *univariate* polynomial in \(u\).

All 15 admissible cases fixing \(H\) have unit univariate projection gcd. The 16 admissible cases fixing \(r\) give 56 exact irreducible \(u\)-fields in total. Each exact remaining-coordinate gcd is supported on one true impossible condition: \(H=0\), \(H+2=0\), or \(L_4(p)=0\). The last is impossible at a genuine D by the coprimality of the consecutive Legendre polynomials. The replay checks the group of every removal; it retains degree drops, clock collisions, and all coefficients of the true scalar rows. This is exact characteristic-zero field arithmetic, not modular filtering.

Run `SYMPY_GROUND_TYPES=flint python check_odd_boundary.py` with SymPy 1.14 and python-flint 0.8. The [native scalar companion](../../lean/RKCert/Research/SDIRKEightDirtySevenBothSingletonMixedDisjointOddBoundary.lean) verifies the opposite-anchor intercept and ratio-difference identities. The full tableau argument and exact projection census are not native Lean. This does not exclude the generic mixed-count disjoint chart or change the numerical stage interval.
