# Positive scalar quadrature satisfying the two-hidden degree-fourteen cut condition

There exists a positive nine-node, endpoint-containing quadrature on [0,1], exact through degree 13, for which the scalar compatibility determinant below vanishes. The first three interior nodes are measured and the other four are virtual. Neither a physical lower-triangular matrix nor order 14 follows from this statement.

## Rule and certified branch

Let J_n denote the monic orthogonal polynomial for x(1-x) dx on [0,1]. Use the endpoints and the roots of J_7+βJ_5. Reflection about 1/2 gives the middle root and the upper three from the lower three. On the common closed parameter interval [0.0495244890,0.0495244894], the three distinct lower roots have sign-changing disjoint brackets (0.057,0.069), (0.189,0.204), (0.361,0.381). Degree seven thus makes all seven roots real and simple, with no exchanges. Cardinal integration gives the nine weights, each strictly positive on this whole interval by outward-rounded bounds. The nine-node hull x(x−1)(J_7+βJ_5) integrates to zero against every polynomial of degree at most four by orthogonality; polynomial division therefore proves degree 13 exactly. The small residual check in the replay is only a checksum.

Write m for the three *smallest* interior nodes, with their quadrature masses ω_m, P for the monic hull of the other four interior nodes z, and M_0 for the monic hull of 0 and the m's. Define

    L_j(S) = Σ_m ω_m(1−m)^(1+j) P(m) ∫₀ᵐ M_0(x)S(x)dx.

On this declared branch the three-by-three matrix has rows

    (L_0(1), L_0(X), L_0(X²)),
    (L_0(X), L_0(X²), L_0(X³)),
    (L_1(1), L_1(X), L_1(X²)).

Its determinant has opposite, strictly separated signs at the two rational parameter endpoints. The intermediate value theorem gives a true crossing on this single branch. An additional one-dimensional interval Newton contraction isolates a root β≈0.049524489181559 with nonzero derivative. Neither the derivative claim nor the quoted quadrature weights refer to any of the other choices of measured nodes. The first two rows are independent at the isolated root (see the minor in expected.txt). Thus the last lies in their span: it is an actual scalar compatibility, not three zero functionals.

## What is still necessary for the physical inlet

For six distinct early rough nodes with monic hull B_6 and an affine pole divisor Q, the needed functional is ν(S)=Σ_{B_6(u)=0} Q(u)M_0(u)S(u)/(P(u)B_6'(u)). Assume all poles are simple and distinct and no required denominator or mark vanishes. For deg S≤3 the sum of finite simple residues of Q M_0 S/(P B_6) is zero (numerator degree at most 8, denominator degree 10). Thus ν is also the negative sum of the four residues at z. On the chart ν and L_0 are nonzero and the first cut requires them proportional. Evaluate on the four cardinal cubics h_z(X)=P(X)/((X−z)P'(z)): all k_z=L_0(h_z) are nonzero by the replay. Consequently the required four B_6(z) are proportional to −Q(z) M_0(z)/(P'(z) k_z). The printed multipliers exclude Q and the common free scalar.

Given the first three rough nodes, divide these four prescribed values by their monic hull at z; interpolation then gives, up to scale, the only possible remaining hull. A degree drop, a multiple/nonreal root, a collision, or a forbidden pole does not produce three legal new rough nodes. Even a clean real cubic still has to satisfy the genuine lower-triangular inlet equations in some physical order. This packet does not claim those equations, a DIRK tableau, or any change of stage bounds.

Replay: run python certificate.py with python-flint and its SHA-pinned parent packet as a sibling, retaining its dependency layout. Compare expected.txt. The prior packet proves why the cut companions occur; it is not needed as a premise for the new quadrature's existence.
