# A compulsory bad prime for the real nineteen-stage aligned inlet

**Theorem.** Take the real nineteen-stage ERK12 full-spread one-adjoint-escape chart with head lengths \((2,3)\). No possible algebraic inlet \((z,r,t,x)=(c_6/c_3,c_8/c_3,c_3,c_{10}/c_3)\) has good reduction, in the precise sense below, at **any place of its clock field above 65,537**. The calculation excludes the guarded equations over the *entire algebraic closure* of the residue field, not just rational residues or unramified reductions.

**What the result does not prove.** A nonzero algebraic number can be nonintegral at the chosen place or can reduce to zero there. No global conclusion about the existence of a real nineteen-stage method follows until the excluded bad-reduction alternatives are eliminated. In particular the [characteristic-zero bound of 5,972 inlet quadruples](../erk12-late-surplus-two-three-sparse-inlet-census/README.md) is not replaced by zero.

## The open conditions being tested

Let \(k=\overline{\mathbb F}_{65537}\). Use the same *integer* polynomials \(A_2,f_r,Z_q,R_3,M_{135},G_2\) as in the [regular inlet](../erk12-late-surplus-two-three-finite-inlet/README.md) and [formal-root exclusion](../erk12-late-surplus-two-three-formal-root-exclusion/README.md), reduced to \(k\). Put \(P=3z^2-15z+20\) and write \(D(Y)\) and \(\mathcal Q(Y)\) for the regular-inlet affine and quadratic polynomials. Their explicit scalar multiples used in the replay are
\[
\begin{aligned}
 5P D(Y)&=P(3+z+r)-5(z^2-7z+12)-5(z-2)^2Y,\\
 \mathcal Q(Y)&=(-18z^3+66z^2-60z)+(9z^3-21z^2-8z+20)Y-2(3z^2-9z+4)Y^2 .
\end{aligned}
\]
The second row uses the primitive polynomial normalization, up to a nonzero numerical scale. By **good reduction** we mean the four inlet coordinates are integral and their reductions obey all these open conditions:

* \(t\ne0\); \(0,1,2,z,r,x\) are pairwise distinct; \(P\ne0\).
* \(G_2(z,r),\mathcal Q(r),D(r),D(x)\) are nonzero.
* \(f_r(z,r,T)\) and \(A_2(z,r,X)\) are not identically zero in the indicated indeterminates. Equivalently at least one coefficient of each survives. The characteristic-zero assertions follow from the distinct-anchor and regularity arguments in [the inlet proof, §4](../erk12-late-surplus-two-three-finite-inlet/README.md#4-why-algebraicity-here-gives-actual-finiteness).

In characteristic zero these are necessary conditions; good reduction asks that they *remain* true. It does **not** ask that \(M_{135}(z,\cdot)\) be squarefree or retain its full degree at the given point; nor does it impose generic subresultant leaders, or require that the quadratic or sextic coefficient of the normalized scalar shape remain a unit.

The equations are \(A_2=f_r=Z_q=0\) and the three minors \(q_0=q_1=q_2=0\) of the [true reflected moments](../erk12-late-surplus-two-three-scale-free-charge-shape/README.md), with consecutive powers \(t^{6-i}\) as in the sparse census. The two polynomial consequences used for projection are
\[
 G=\frac{-q_0+8q_1-88q_2}{t^2},\qquad
 H=\frac{-3q_0+19q_1-154q_2}{t}.
\]
All divisions are exact before specializing, with \(t\ne0\) on the inlet. Both polynomials have multidegrees at most \((18,10,6,4)\). Original rational coefficients in the reflected moments have denominators prime to 65,537.

## Why two full image equations include special fibres

The replay verifies the original resultants again in this characteristic: \(\operatorname{Res}_x(A_2,Z_q)=R_3\) and \(\operatorname{Res}_t(f_r,R_3)\) is a nonzero constant times \(z^{25}(z-2)^{10}r^5G_2^5M_{135}\). The coefficients of \(M_{135}\), viewed as a polynomial in \(r\), have no common root in \(z\). Over \(k(z)\) use the entire algebra \(E=k(z)[r]/(M_{135})\), of rank 85. There is no assumption that the reduction of the characteristic-zero irreducible curve remains irreducible. The generic polynomial is squarefree, witnessed at a regular full-degree specialization. Generically the original pairs \((f_r,R_3)\) in \(t\) and \((A_2,Z_q)\) in \(x\) have linear gcds in every component. Indeed the two identically vanishing resultants force common roots on the preceding component, while a full-degree specialization with invertible division pivots and linear gcd across the entire separable rank-85 algebra gives the upper bound one. This provides the unique generic \(t,x\) in \(E\), without selecting an ordering of its factors.

Any component of the affine zero set of the three original inlet equations that meets the open conditions has dimension at least one (three equations in four variables). Its map to \(M_{135}\) has finite fibres on the open set because both \(f_r\) and \(A_2\) are nonzero polynomials there. No vertical component of \(M_{135}\) exists. Consequently such a component must dominate a component of the \(z\)-line cover just described and is generically one of its graphs, including when the point under test is on a ramified or degree-dropping fibre.

For \(B=G\) or \(H\), compute the full characteristic polynomial \(\det(V-B\mid E)\) over \(k(z)\). Clear denominators and divide the common coefficient factor to get the primitive image polynomial in \(k[z,V]\). It vanishes identically on every generic graph, and therefore at every finite guarded point of that graph's closure. If \(G=H=0\), **both primitive image polynomials vanish at \(V=0\)**. Using only the reduced rational function \(\operatorname{Norm}(B)\) would not justify this conclusion: a zero on one branch can cancel a pole on another branch above the same \(z\).

## Why the finite interpolation is an identity

For each nonconstant component, the total pole order of \(B\) on its normalized complete curve equals the degree of the map to the \(B\)-line. The sum of these orders over all components is at most **7,528**. To see this, impose the generic equation \(B=\lambda\) on the three defining equations; a generic \(\lambda\) avoids the finitely many boundary points. Multihomogeneous Bézout with the four multidegrees in the sparse census bounds the degree, including multiplicities. A component on which \(B\) is constant has no poles; generically \(t,x\) belong to the rank-85 algebra without an additional cover. The argument works in this characteristic. For each coefficient of the monic characteristic polynomial, its pole order at any point of the \(z\)-line is at most the sum of the pole orders of \(B\) above that point: it is an elementary symmetric function of the local conjugates. Ramification indices cancel in summing their valuations, so the global degree of each reduced rational coefficient, including its pole at infinity, is at most 7,528.

The replay evaluates at 12,997 regular \(z\)-fibres. There, for monic \(M\), traces are computed by the coefficient of \(r^{84}\) in \(B^j M'(r)\bmod M\); Newton's identities recover all 85 nonleading characteristic coefficients. Proposals for common denominators use the evaluations at \(V=0,1,2\). Such proposals alone prove nothing about the other coefficients. For **every** coefficient the replay interpolates a polynomial numerator and verifies it on *all* remaining fibres. The maximum numerator/image degrees are 3,406 and 3,429, and denominator degrees are 1,776 and 1,806. Cross-multiplication with a true rational coefficient therefore has degree at most \(7528+3429<12997\); equality at that many distinct good fibres proves the rational identities. A gcd of all 86 coefficients verifies primitivity. No symbolic characteristic-zero eliminant is assumed to have these modular degrees.

## All original fibres surviving the projection are empty

The gcd of the two primitive zero sections has degree 1,890 but just **251 distinct geometric roots**, grouped into twenty irreducible finite fields. Its squarefree layers, as (degree, multiplicity), are
```
(1,80), (1,288), (1,290), (2,60), (3,24), (3,30), (3,140), (7,10), (230,2).
```
For each irreducible factor work over the full field \(k_0=\mathbb F_{65537}[z]/h\), even when \(\deg h=218\). Take the squarefree part of the *actual specialized* \(M_{135}\) in \(r\) and remove precisely the explicit closed guards. Compute gcds in \(t,x\) over the resulting reduced \(r\)-algebra; whenever a coefficient cannot be inverted because it is a zero divisor, split off its gcd and retain both factors. Only \(t=0\) and the listed clock or factor collisions are removed. All linear-clock branches are tested with the original three moment minors, whose common \(r\)-gcd is then constant. Three exceptional fields, covering seven \(z\) values, leave a quintic \(t\)-gcd on one \(r\) value each. The guarded original \(x\)-quadratic there leaves just one eligible \(x\); its original \(Z_q\) and moment equations have no common root with the scale quintic. Thus none of the 251 residues yields a solution on the stated open set, not even after extending the residue field.

Run `python3 check.py` with SymPy and python-flint. The replay rebuilds the original inputs and both images; it needs neither a cached coefficient array nor numerical approximations. This is exact computer-assisted algebra over one finite characteristic, with a characteristic-zero necessary consequence, not a native Lean theorem or a new unrestricted stage bound.
