# A true simple-pole mark needs thirteen nonzero pooled sites; an unaligned tilt needs fourteen

This is a necessary condition on a particular graded shape of a DIRK tableau of order fourteen, not on all tableaux of that order. It does **not** assume cardinal formulas for the physical weights, a scalar quadrature, an arrangement of rows in time, positivity, or an already chosen construction. It explains why adding an apparently free parameter to a causal inlet with thirteen rough abscissae cannot work globally.

Consider the genuine zero-model Butcher weight vector g of grade at most six, and a genuine zero-model linear combination of contexts of cost at most three realizing the row bᵀdiag(g). The grade of a tree vector is its tree size minus one. On rough coordinates let g=P(c)/Q(c), with deg P≤4, Q(X)=X−t, P(t)≠0, and no rough site at the pole. If a genuine zero-model vector f of grade at most four is also specified, suppose f=M(c)g on roughs, with M affine. The output-weighted mark vanishes on all other coordinates: measured stages may have g=0, hidden stages may have b=0. Neither their abscissae nor whether they coincide with rough abscissae matter.

Pool all rough indices with the same abscissa u and put μᵤ=Σ_{cᵢ=u} bᵢgᵢ over that group. Discard zero pools. Assume at least one nonzero pool remains. Individual nonzero weights can cancel completely in a shared pool; if all pools vanish there is no claim. Write n for the number of distinct remaining abscissae and G(X)=∏ᵤ(X−u).

The following original-model conditions suffice:

    Σ μᵤ uʲ=0  (0≤j≤10),       Σ μᵤ g(u)=0,       Σ μᵤ f(u)²=0.         (1)

The first equations pair the cost-three zero row with clock powers, spending at most 3+10+1=14 vertices. The second pairs it with the true grade-six g, costing at most ten vertices. The last pairs it with the entrywise square of f, costing at most 3+8+1=12 vertices. Measured coordinates at the same abscissae carry zero mark and do not enter these mixed expressions. The algebraic consequence of (1) holds over any field; in the RK application one must of course have the specified graded combinations and order conditions over that field.

## Recover the weights rather than assume them

If n≤11, the first n scalar moments and ordinary interpolation already give μ=0, contrary to the nonzero-pool assumption. For n≥12 define L of degree <n by L(u)=μᵤG′(u). Polynomial partial fractions give

    L(X)/G(X)=Σᵤ μᵤ/(X−u).

The Laurent expansion at infinity starts in degree at most −12 by (1), so deg L≤n−12. Also L is not zero. For every polynomial A of degree <n and every t not among these sites, the same partial-fraction identity evaluated at t gives

    Σᵤ A(u)/[(u−t)G′(u)]=−A(t)/G(t).

Apply this with A=LP, of degree at most n−8. The second equation of (1) gives L(t)P(t)=0, hence Q divides L. Write L=QH. This already rules out n=12 and proves n≥13, without needing f. At n=13, H must be a nonzero constant κ. The actual pooled row weights are forced to μᵤ=κQ(u)/G′(u). Consequently the sum of the original rough output weights in that pool is κQ(u)²/[P(u)G′(u)], since g(u)≠0 on a nonzero pool. This is an individual weight formula only when the rough coordinate is not repeated.

For the final equation of (1), use A=H M²P². Its degree is at most (n−13)+2+8=n−3<n. Thus

    Σᵤ μᵤ f(u)²=−H(t)M(t)²P(t)²/G(t).

If M(t)≠0, then Q divides H and Q² divides L. Hence n≥14. In particular, at thirteen nonzero pooled roughs, M(t)=0: any true affine tilt is a scalar multiple of Q, and a monic tilt X−η has η=t. At fourteen sites an unaligned tilt forces μᵤ=κQ(u)²/G′(u). There is no assertion that a tableau attains either cutoff.

## Exact check of the sharp scalar distinction

replay.py verifies all eleven clock moments and both mixed moments over ℚ on distinct rational sites. At thirteen, an aligned mark pays all thirteen equations; an unaligned mark violates the last by the exactly predicted pole residue. At fourteen an unaligned mark can pay just this moment subsystem. The latter witness is intentionally a moment example, not a Runge–Kutta method. The underlying interpolation proof does not depend on these numerical choices.
