# At most 3,102 guarded clock quadruples in the aligned nineteen-stage chart

**Theorem.** For the real nineteen-stage full-spread one-adjoint-escape ERK12 chart with head lengths \((2,3)\), there are at most **3,102 distinct inlets** \((z,r,t,x)=(c_6/c_3,c_8/c_3,c_3,c_{10}/c_3)\). The same bound holds for the sum of the degrees of the distinct conjugacy orbits of complex solutions of the [earlier guarded necessary system](../erk12-late-surplus-two-three-sparse-inlet-census/README.md). This improves 5,972; no specific inlet or full tableau is asserted to exist. The count is in characteristic zero, not a count of residue classes.

## Count zeros along the clock curve instead of in four-dimensional space

The [three primitive clock covers](../erk12-late-surplus-two-three-projective-inlet-reduction/README.md) show that every guarded inlet lies on the projective closure of a single rationally irreducible graph, with function field \(K=\mathbb Q(z,r)=\mathbb Q(z,t)=\mathbb Q(z,x)\). Its three pairwise equations have bidegrees \((135,85),(81,85),(175,85)\) in the base and the indicated clock. On the normalization of the complete graph the four coordinate maps to the projective line therefore have degrees
\[
       (\deg z,\deg r,\deg t,\deg x)=(85,135,81,175).
\]
The [true moment polynomial](../erk12-late-surplus-two-three-sparse-inlet-census/README.md) \(G=(-q_0+8q_1-88q_2)/t^2\) vanishes at every guarded solution of that four-polynomial system and is nonzero on the generic clock curve. Separately homogenize it in all four coordinates. Its multidegree \((18,10,6,4)\) gives a section on the normalized curve with zero divisor of degree
\[
                    18(85)+10(135)+6(81)+4(175)=4,066.
\]
Geometric branches are counted with their multiplicities; rationally conjugate components, if present after base change, are all included. Normalization surjects onto the graph, so each distinct guarded affine zero requires at least one divisor zero. The smaller bound comes from zeros that are necessarily *not* guarded inlets.

## The five compulsory boundary contributions

| Base point | Branches charged | Minimum multiplicity contribution |
|---|---|---:|
| \(z=\infty\) | \(r\) has a pole | 140 |
| \(z=0\) | all | 476 |
| \(z=2\) | all | 168 |
| \(z=3\) | \(r=4\) | 140 |
| \(z=5/3\) | \(r=0\) | 40 |

At \((z,r)=(3,4)\), the regular-inlet quantities \(D(r)\) and \(\mathcal Q(r)\) both vanish. Since \(z\ne2\), the zero of \(D\) is \(r\), and the [excluded formal-root factor](../erk12-late-surplus-two-three-formal-root-exclusion/README.md) \(G_2\) vanishes as well. At \(5/3\) only the explicitly forbidden clock \(r=0\) is charged. None of the five terms presupposes that the entire fibre over 3 or over \(5/3\) is impossible.

Here is how to verify the multiplicities without a parametrization of a singular branch. Normalize its valuation \(v\) by \(v(z-z_0)=1\) at a finite base, or \(v(z)=-1\) at infinity; let \(e\) be the ramification index of the base map there. For a polynomial written after translating the base and any finite clock centres, its valuation is at least the minimum of the monomial valuations. Passing from the affine polynomial to its homogenized section adds \(-\sum_i d_i\min(0,v(y_i))\), where \(y_i=z,r,t,x\) and \(d_i\) are its multidegrees. A *constant* translation of a clock does not change this pole correction. Multiply by \(e\) to recover the integer divisor order.

The three pairwise Newton polygons give the possible valuations of each clock separately. A lower-edge horizontal length counts geometric branches with their base ramification multiplicities. For any clock centre \(b\), count positive valuations of \(y-b\) in that category; different finite centres are disjoint. The replay does **not** assume the three separate lists of roots are matched up in any specified way.

At infinity the \(r\)-polygon has length 35 at valuation \(-1\) and length 50 at valuation zero. For every permitted pair of other valuations, the support of \(G\) gives a correction of at least four on the first category, contributing 140. At \(z=2\), the 20 branches counted with multiplicity near \(r=0\) contribute at least two each; the 32 near \(r=2\) contribute at least four each. The analogous single categories at \((3,4)\) and \((5/3,0)\) contribute \(35\cdot4\) and \(20\cdot2\).

At \(z=0\) the short certificate below encodes all 30 possible combinations. For each branch, the normalized lower bound from its monomial support is **at least the sum of its three listed entries**. Individual entries may be negative; their sum is a valid lower bound, and the final weighted total is independent of how the categories match.

| Clock | Categories | Ramification counts | Entries |
|---|---|---|---|
| \(r\) | \(v(r)=1,\ v(r-2)=1,\ v(r-5/2)=1\) | \(45,5,35\) | \(2,-4,0\) |
| \(t\) | \(v(t)=-1,-3/5,-1/2,-2/5,0\) | \(6,25,12,30,12\) | \(8/5,0,-2/5,-4/5,-12/5\) |
| \(x\) | \(v(x)=1,0\) | \(40,45\) | \(32/5,22/5\) |

The three weighted totals are 70, \(-48\) and 454, hence 476. All entries, supports, and polygons are rational or integral; the replay checks each displayed lower bound by direct finite enumeration, not numerical optimization. The five disjoint fibres therefore account for at least 964 zeros not available to the guarded system, leaving at most \(4,066-964=3,102\). The unrestricted nineteen-versus-twenty question remains open.

Run `python3 check.py` with the dependencies of the two pinned inputs (SymPy, python-flint, NumPy, and SciPy). This certificate uses no floating-point computation for its root bound and is not a native Lean theorem.
