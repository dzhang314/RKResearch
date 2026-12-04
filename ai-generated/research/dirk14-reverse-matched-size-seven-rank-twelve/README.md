# Matching the first two forward stages and the final seven reverse stages on the same real quadrature

There is a real twenty-stage DIRK method of exact order twelve with fourteen distinct nonzero marked abscissae for which the true Butcher-weight vectors through size seven span **twelve**, not thirteen, dimensions, while the seven terminal compatibility conditions of the reverse construction and scalar exactness through degree thirteen still hold. The preceding [reverse-matched construction](../dirk14-reverse-matched-fourteen-real-sites/README.md) paid all seven terminal conditions but had a thirteenth size-seven direction. Here the new forward condition is attained by varying a parameter on the same actual quadrature family. No order-thirteen or order-fourteen bound follows from this result.

## A single necessary and sufficient forward condition

Retain the first six original rows of the preceding six-row construction, its rank-nine space through size six, and its notation. In particular, on every nonzero-weight site the first seven inputs
\[
 E\coloneqq(\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf c^{\odot4},\mathbf h,\mathbf f),\qquad
 \mathbf h\coloneqq A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3,\quad\mathbf f\coloneqq A\mathbf h,
 \tag{1}
\]
have prescribed outputs. Write \(E_i\) for the row of seven evaluations at stage \(i\) and \((AE)_i\) for its row of outputs. The first six prescribed rows equal their actual values, including at both zero-weight sites. At any proposed seventh marked site where the first seven rows of \(E\) are independent, solving for its row of \(A\) uniquely realizes (1).

The other two size-six inputs are \(q_1=\mathbf c^{\odot5}\) and \(q_2=\mathbf c\odot\mathbf f\). To keep the size-seven span small, prescribe
\[
 (Aq_j)_i = I_j(c_i)+f_i p_j(c_i)\quad\text{on weighted stages},\qquad
 I_1(x)\coloneqq x^6/6,\quad I_2(x)\coloneqq0 .
 \tag{2}
\]
The quadratic \(p_j\) is fixed by the already executed third, fifth and seventh marked rows; the two remaining old rows of zero weight keep their actual outputs. Those old entries can be represented using \(h,h^2\), which span the two dead coordinates. Formula (2) agrees also at the unmarked old rows at 0 and \(s\), by the original six-row quadrature.

For \(j=1,2\), let \(a_j\) be the seven coefficients giving \(q_j=Ea_j\) on the first seven stages. Define the two discrepancies at the proposed eighth site by
\[
 e_j\coloneqq(q_j)_8-E_8a_j,\qquad
 v_j\coloneqq I_j(c_8)+f_8p_j(c_8)-(AE)_8a_j .
 \tag{3}
\]
By lower triangularity an eighth row realizing the seven basic outputs must satisfy \(v_j=a_{88}e_j\). Conversely if \(e_1\ne0\) and \(e_1v_2-e_2v_1=0\), take \(a_{88}=v_1/e_1\) and use the seven old columns to realize the seven basic outputs; (2) follows for both. From stage nine onward the first nine rows of \((E,q_1,q_2)\) are independent, so no subsequent row carries another condition on these two outputs.

## A finite, separated, real zero

Promote the common gain on the three original terminal values of \(H\) to a variable, retaining the fixed last-stage normalization in the preceding packet. Add the proposed seventh and eighth marked abscissae as unknowns; their marks are the actual values \(f_i=F(c_i)/L(c_i)\). Together with the preceding four scalar equations, impose the marked quadratic at both sites (in unscaled coordinates) and (3)'s determinant with the physical marks. The new consecutive row abscissae are approximately \(2.037573672389\) and \(.987597135940\), at gain \(.915288303417076\). Abscissae outside the unit interval and signed weights are allowed.

On the radius-\(10^{-150}\) box the outward Jacobian contraction has center displacement \(<1.52\,10^{-224}\) and Lipschitz constant \(<3.75\,10^{-110}\); the central seven-variable determinant is in \((-4.431,-4.430)10^{22}\). The first six equations are nonsingular with respect to the six variables other than gain. Taking the Schur complement gives the derivative of the forward determinant **along the actual constrained family**, in \((-.003942,-.003941)\); this is not a sign change across a colliding node or an infinite weight. At the solution \(e_1<-.01549,e_2<-.01963\). The other three marked roots are isolated by real sign changes of the degree-fourteen polynomial after its eleven known distinct roots have been removed. Separation of all fourteen marked clocks exceeds .00265 and the individual marked weights have magnitude greater than \(1.93\,10^{-16}\).

The same residue argument and the same terminal primitive interpolation as in the preceding packet give the thirty-two scalar and marked moment identities and the seven terminal conditions. These terminal restrictions are properties of this geometry; by themselves they do not supply order thirteen. The rank reductions are properties of the actual constructed tableau.

## Why all of size seven is covered

The through-six span is \(P_5+fP_1+\operatorname{span}(h)\), of dimension nine. Its basis consists of the seven columns (1) and the two remaining inputs in (2). Their unary outputs now lie in
\[
 P_6+fP_2+\operatorname{span}(h,h^2).
 \tag{4}
\]
Every product of smaller branches through size seven lies there as well: both \(c\) and all its powers act by a scalar on the support of \(h\); the first possible \(h f\) and \(f^2\) require sizes eight and nine, respectively. Conversely every displayed column is a linear combination of actual weight vectors in the stated grade. The first-nine-coordinate determinant for size six is in \((8.750,8.751)10^{-11}\); the first-twelve-coordinate determinant for (4) is in \((7.403,7.404)10^{-22}\). Thus this is equality, not just ansatz dimension.

Apply the same five complete adjoints, then the six size-six and three size-seven adjoint restrictions as in the preceding order-twelve proof. In the size-seven repair use the first twelve independent columns, not thirteen. Each correction is lower triangular and preserves the earlier profiles and moment conditions: the base outputs on size six have exact scalar and marked moments through their needed degrees by (2) and the thirty-two scalar identities, and the targets vanish on the already paid space. Therefore the same large-branch induction proves all ordinary order-twelve conditions exactly. The code independently checks all 7,813 original tree residuals, the projection of all actual vectors through size seven, the strict triangular *support* of each repair (the final matrix is lower triangular), and the first two original marks. A size-thirteen tree with five singleton children and one child bearing six leaves has residual in \((-1.390,-1.389)10^{-7}\).

Run replay7.py with Python and python-flint. The unmodified preceding packet is located by its manifest; method7.construct returns the actual tableau in interval form. This is an algebraic proof and outward interval replay, not a native Lean certificate.
