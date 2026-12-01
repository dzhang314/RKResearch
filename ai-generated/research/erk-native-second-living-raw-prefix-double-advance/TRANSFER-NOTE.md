# What the two-raw theorem forces in exact-eight and how it generalizes

## Exact-eight audit (written corollary)

Assume exactly eight internal original raw stages (those with zero output weight, after discarding physical origin), with exactly six before the first nonzero living stage i. Let j be the first living stage at the second distinct nonzero clock; write x=c_i and y=c_j. Assume all true grade-six pure defects vanish on original living stages. This does not require the original last-active axis.

The checked two-raw theorem gives u,v with i<u<v<j and b_u=b_v=0. The six originals before i are disjoint from u,v, so these exhaust all eight internal zeros. In particular the only raw stages between i and j are u and v, even if there are other living stages at clock zero or x, and even if original b_0=0.

Let g be the true grade-three marker lifted from the exact first receiver. Its scalar polynomial P is κ X(X²−xX+x²/5) with κ≠0, and its only nonzero original pre-i coordinate is the latest raw r, where g_r=1 and c_r=x. Set w=(C−xI)g and D=(X−x)P. Every original predecessor of j outside {u,v} has w=0: before i this follows from r at x; at every intervening living stage it follows from the model and clock 0 or x. The strict first advance Aw has zero at every original raw predecessor through u, while (Aw)_v=A_vu w_u. It has zero at all original living predecessors of j by the paid primitive JD(0)=JD(x)=0.

Thus the actual grade-six double primitive gives the precise identity
```
A(j,v) A(v,u) (c_u−x) g_u = κ y³ (y−x)³ / 30 ≠ 0.
```
The nonzero coefficients form the genuine path u→v→j. No direct tap A(j,u) is forced by this argument. This factorization corollary is a written audit, not a separate Lean endpoint in the packet.

## General even-order pattern (written template)

Fix q≥2 over a characteristic-zero field, and write J for the primitive with zero constant. Suppose that all genuine grade-2q pure defects vanish at every living original stage. Take the first living nonzero receiver x with exactly 3q−3 earlier internal raw stages; all earlier living clock-zero stages are exact origin copies. Normalize and collapse only those copies. The strict exact 2q-order prefix has width 3q−2, saturates the even midpoint budget, and its final nonzero weight has clock one. The numerical grade-q rank is 2q, so `reverse_capacity_terminal` applies with j=q and n=q−2. The genuine terminal coordinate therefore lifts to an original grade-q marker g supported on a single pre-receiver raw coordinate at x. The tracked integration against the original final raw is nonzero.

Write P for the anchored degree-at-most-q model of g. The q exact moment comparisons at the first receiver are (J(X^k P))(x)=x^k A(i,r), 0≤k≤q−1. Hence D=(X−x)P has zero moments through q−2 at x and D(0)=D(x)=0. Every J^m D(x)=0 for 1≤m≤q−1, because the iterated integral is the integral of D against (x−X)^(m−1)/(m−1)!, a polynomial within the paid degree. Set H=J^(q−1)D. It is nonzero, degree at most 2q, and vanishes with multiplicity at least q at both 0 and x. Therefore H is a nonzero multiple of X^q(X−x)^q, without choosing or approximating any Jacobi zeros.

The physical vector w=(C−xI)g is zero before the first receiver; the values of all A^m w, m≤q−1, at earlier living clock-0/x predecessors of the second receiver are zero by their true model primitives and the common live purity premise. A nonzero paid value H(y) at the first occurrence of a second distinct nonzero living clock y requires a strictly increasing raw chain of q−1 predecessors between the two receivers. Thus the q=3 conclusion above is exactly the first nontrivial double-advance case. The q-general template has not been separately checked in Lean.

Public prerequisites: `RKCert.ReviewedNative.ERKUniform.erk_even_midpoint_floor`, `RKCert.ReviewedNative.TerminalCapacity.reverse_capacity_terminal`, and the full original-prefix copy theorem in the sibling marker packet. These concern the actual predecessor tableau after exact chronological profile preservation, not a new assumption of ordinary order on a deleted matrix.
