# Exact Runge–Kutta order with a prescribed common diagonal

**Current refinements:** [small-order classification over rings](COMMON-DIAGONAL-CLASSIFICATION.md) proves the sharp universal five-stage bound at order four and exact three/four-stage criterion whenever the Jacobson quotient is absolutely flat. It also records ordinary SDIRK root-membership conditions and the even-order generic improvement. The six-stage construction below is historical. [Exact tree equivalence](EXACT-TREE-EQUIVALENCE.md) treats full-series realization separately from order conditions.

**Theorem.** Let \(R\) be a nonzero commutative ring with identity, \(p\geq 1\), and \(\gamma\in R\) prescribed. There is a lower triangular Runge–Kutta tableau over \(R\) with every diagonal entry equal to \(\gamma\) and with exact order \(p\) if and only if \(p!\) is a unit of \(R\). The construction below uses at most \(p(p+3)/2\) stages. In particular, it gives a genuine SDIRK with a prescribed common **unit** diagonal when \(\gamma\in R^\times\). The same algebra works for \(\gamma=0\), when the tableau is explicit. The stage count is an upper bound, not a minimum.

Write \(\lvert t\rvert\) for the vertex count of a rooted tree \(t=[t_1]\#\cdots\#[t_r]\), and put
\[
F(t)\coloneqq\prod_{\nu=1}^r t_\nu!,\qquad t!=\lvert t\rvert F(t).
\]
The leaf has factorial and forest factorial both equal to \(1\). Equivalently, \(t!\) is the product of the subtree sizes over all vertices, and \(F(t)\) excludes the root. The raw stage columns obey
\[
\boldsymbol{\Phi}_{\bullet}(A)=\mathbf 1,\qquad
\boldsymbol{\Phi}_{[t_1]\#\cdots\#[t_r]}(A)
 =\bigodot_{\nu=1}^r A\boldsymbol{\Phi}_{t_\nu}(A),
\]
 Order at least \(p\) means \(t!\,(\mathbf b\cdot\boldsymbol{\Phi}_t(A))=1\) whenever \(\lvert t\rvert\leq p\). The \(p\)-vertex tall tree has factorial \(p!\), so its condition already makes \(p!\) a unit. This proves necessity.

## 1. Interpolation and a common diagonal

Assume \(p!\) is a unit. Every integer from \(1\) to \(p\) is then a unit. For \(1\leq m\leq p\), evaluation at \(0,1,\ldots,m-1\) is an isomorphism from \(R[X]_{<m}\) to \(R^m\): the Vandermonde determinant is a product of unit differences, even when \(R\) has zero divisors. Denote the inverse interpolation map by \(P_m\). On polynomials of degree below \(p\) define the zero-constant formal primitive \(\mathcal I\) by
\[
\mathcal I(X^k)=\frac{X^{k+1}}{k+1}.
\]
All divisions used here are by units.

Take layers \(\ell=0,\ldots,p-1\), with \(\ell+1\) stages in layer \(\ell\), indexed by \(i=0,\ldots,\ell\). For \(\ell\geq 1\) and \(v\in R^\ell\), set
\[
(E_\ell v)_i=P_\ell(v)(i),\qquad
(K_\ell v)_i=(\mathcal I P_\ell(v))(i),\qquad 0\leq i\leq\ell.
\]
Use the common diagonal \(\gamma\) on every stage. The only off-diagonal block into layer \(\ell\) is \(K_\ell-\gamma E_\ell\) from layer \(\ell-1\). Thus the tableau \(A_0\) is lower triangular in layer order, with
\[
(A_0 v)_0=\gamma v_0,\qquad
(A_0 v)_\ell=\gamma v_\ell+(K_\ell-\gamma E_\ell)v_{\ell-1}.
\]
Here \(v_\ell\) denotes the entire vector on layer \(\ell\). Give only the last layer output weights: its weight vector \(\mathbf w\in R^p\) satisfies
\[
\mathbf w\cdot v=(\mathcal I P_p(v))(1).
\]

## 2. Exactness of the paid tree columns

For a tree of size at most \(p\), let \(f_t(X)=X^{\lvert t\rvert-1}/F(t)\). The tree factorial relation gives
\[
\mathcal I f_{t_\nu}=\frac{X^{\lvert t_\nu\rvert}}{t_\nu!},
\qquad
\prod_{\nu=1}^r\mathcal I f_{t_\nu}=f_t .
\]
We claim that whenever \(\lvert t\rvert\leq\ell+1\), the raw column of \(t\) on layer \(\ell\) is the vector of samples \(f_t(i)\), \(0\leq i\leq\ell\).

Induct on tree height, simultaneously for the eligible layers. The leaf is constant \(1\). In a nonleaf tree each child has smaller height, so its samples on the **same** layer are already known: the diagonal term does not create a circular induction. Also \(\lvert t_\nu\rvert\leq\lvert t\rvert-1\leq\ell\), so the preceding layer has exact child samples and enough nodes to interpolate \(f_{t_\nu}\), whose degree is below \(\ell\). The same-layer \(\gamma\) term and the resampled \(-\gamma E_\ell\) term therefore cancel exactly. The action of \(A_0\) on the child, on this layer, gives the samples of \(\mathcal I f_{t_\nu}\). Multiplying the child samples proves the claim.

On the last layer every tree through order \(p\) is covered. With \(\mathbf b_0\) the full output vector supported on that layer,
\[
\mathbf b_0\cdot\boldsymbol{\Phi}_t(A_0)=(\mathcal I f_t)(1)=\frac1{t!}.
\]
This proves order at least \(p\) with \(p(p+1)/2\) stages.

## 3. An exact next-tall correction without new inverses

Let \(A_{\mathrm{path}}=\gamma I+S\) on stages \(0,\ldots,p\), where \(S\) has \(1\) on the adjacent subdiagonal and zero elsewhere. At root position \(i\), an expansion of the raw tree column chooses, on each edge, either a stay (factor \(\gamma\)) or a step back by one (factor \(1\)). A choice contributes exactly when no root-to-vertex path takes more than \(i\) steps. Thus once \(i\) is at least the tree height, the boundary at stage \(0\) has no effect: all edge choices contribute with the same weights regardless of \(i\).

Let \(\tau_{p+1}\) be the \((p+1)\)-vertex tall tree. Both positions \(p-1,p\) are past the boundary for every tree through order \(p\). For \(\tau_{p+1}\), only the choice taking a step on all \(p\) edges is new at position \(p\), and its weight is \(1\). Hence
\[
(\mathbf e_p-\mathbf e_{p-1})\cdot\boldsymbol{\Phi}_t(A_{\mathrm{path}})
=\begin{cases}
0,&\lvert t\rvert\leq p,\\
1,&t=\tau_{p+1}.
\end{cases}
\]
Append this block and give it output vector \(-\rho(\mathbf e_p-\mathbf e_{p-1})\), where \(\rho=\mathbf b_0\cdot\boldsymbol{\Phi}_{\tau_{p+1}}(A_0)\). In the combined tableau, the paid outputs remain unchanged and \(\mathbf b\cdot\boldsymbol{\Phi}_{\tau_{p+1}}(A)=0\). The next denominator-cleared tall condition thus fails by \(-1\), even if \((p+1)!\) is a nonunit. No new inverse was used.

The first stage of each block is a pure \(\gamma\) stage, with no off-diagonal entries in its row. Each has the same tree values \(\gamma^{\lvert t\rvert-1}\). They may be replaced by one first stage: keep its diagonal equal to \(\gamma\), redirect references, and sum the two output weights. Induction on the tree recursion preserves all other stage values and all raw outputs. This gives the stated \(p(p+1)/2+p=p(p+3)/2\) bound.

## Remarks on coefficient rings and width

All coefficients belong to \(R\) using only the inverses supplied by \(p!\). In particular, taking \(\gamma=1\) gives a common unit diagonal over \(\mathbb Z[1/p!]\), and the proof works after any base change to a nonzero ring. In positive characteristic \(N\), an integer \(a\) represents a unit exactly when \(\gcd(a,N)=1\): Bézout gives the inverse in that case; otherwise \(a\) annihilates the nonzero scalar \(N/\gcd(a,N)\). Thus the criterion is that \(p\) be smaller than the least prime divisor of \(N\).

Over the universal ring itself the uncorrected construction already has exact order for \(p\geq2\): the order-\((p+1)\) bush reads the samples of \(X^p\), so over \(\mathbb Q\) its normalized error is
\[
-(p+1)\int_0^1 \prod_{j=0}^{p-1}(X-j)\,dX\ne0 .
\]
The integrand has constant nonzero sign on \(0<X<1\); the error is an element of \(\mathbb Z[1/p!]\) by its original paid-width expression. This does not by itself prove failure in positive characteristic. The path correction gives one witness valid uniformly over all the stated rings and all prescribed diagonals.

The [Euler extrapolation bounds](EULER-EXTRAPOLATION.md) are smaller when no common diagonal is prescribed: \(1+p(p-1)/2\) stages for ERK with merged origins and \(p(p+1)/2\) for DIRK with variable unit diagonal. Here the extra flexibility is an arbitrarily prescribed **single** diagonal value, not an improved minimum stage count.

## Exact minimum at order three

Over every nonzero commutative unital ring with 6 invertible, the minimum
number of stages for exact order three and prescribed common diagonal
\(\gamma\) is two if \(\gamma^2-\gamma+1/6=0\), and three otherwise.
The same holds for order at least three.

For two stages, write the subdiagonal as \(u\). Consistency and the first
moment give \(b_2u=1/2-\gamma\), so the chain weight is
\(\gamma^2+2\gamma b_2u=\gamma-\gamma^2\).
Consequently order three requires the displayed quadratic. Conversely,
take \(u=1-2\gamma\) and both weights equal to \(1/2\).
The four conditions through order three follow by substitution.
The cleared next-chain defect is, up to sign, \(4\gamma-1\), a unit
because \((4\gamma-1)(3-4\gamma)=-1/3\) under the quadratic.
One stage is impossible: consistency and the first moment force
\(b_1=1,\gamma=1/2\), violating the third bush condition.

For three stages set
\[
u=2/3,\quad w=6(\gamma^2-\gamma+1/6),\quad
v\in\{2\gamma,2/3-2\gamma\},
\]
\[
A=\begin{pmatrix}\gamma&0&0\\u&\gamma&0\\v-w&w&\gamma\end{pmatrix},
\qquad
b_3=1/4,\quad b_2=(1/2-\gamma-v/4)/u,\quad b_1=1-b_2-b_3.
\]
Both choices have shifted first and second quadrature moments
\(m_1=1/2-\gamma\), \(m_2=1/3-\gamma+\gamma^2\), since
\(v(v-u)/4=m_2-um_1\). The chain weight is
\(\gamma-\gamma^2+uw/4=1/6\).
Thus both constructions satisfy order three, even with coincident clocks.

If both had order four, their common denominator \((1-\gamma z)^3\)
and numerator degree at most three would force
\(P(\gamma)=1-12\gamma+36\gamma^2-24\gamma^3=0\).
Their third quadrature moments differ by
\(\gamma(\gamma-1/3)(4\gamma-2/3)\).
Reduce modulo a maximal ideal; the latter expression forces
\(\gamma\in\{0,1/3,1/6\}\), but the corresponding values of \(P\)
are \(1,1/9,-1/9\), all nonzero in characteristic other than 2 or 3.
Thus at least one construction has exact order three. Over a local
ring at least one construction has a unit fourth-grade defect.
This proof uses only inverses of 2 and 3 and is not a Lean certificate.

## Prescribed common diagonal at order four

### Six-stage exact-order-four construction for every prescribed common diagonal

The following elementary construction reduces it to six over every nonzero commutative unital ring R with 24 invertible and every prescribed gamma (including nonzero nonunit diagonals). It is not a claim of sharpness or of an improved unrestricted real minimum.

Use six clocks c_i=gamma+i−1, i=1,...,6. Fix b5=B, b6=1, where B is either 1 or 2. Determine b1,...,b4 uniquely by the four quadrature equations b^T c^k=1/(k+1), k=0,1,2,3. The first four clocks have pairwise differences 1,2,3 up to sign; the Vandermonde determinant is a unit. Powers of c here are entrywise.

All diagonal elements of A are gamma. For the first four rows the only off-diagonal entries are a21=1, a31=a32=1, a41=3. Then F=Ac on those rows has values
F_i=gamma²+2gamma(i−1)+delta_(i,3).

Determine F5,F6 with the two equations b5 F5+F6=1/6−sum_(i<=4)b_i F_i and b5 c5 F5+c6 F6=1/8−sum_(i<=4)b_i c_i F_i. The determinant B(c6−c5)=B is a unit. Realize F5 by setting a52=d=F5−gamma²−8gamma and a51=4−d. All other earlier entries in row five are zero.

Now set a65=0 and solve for a61,...,a64 using four linear equations:
- sum_j a6j=5 (row sum);
- sum_j a6j c_j=F6−gamma c6 (the prescribed F6);
- sum_j a6j c_j²=1/12−sum_(i<=5)b_i (Ac²)_i−gamma c6²;
- sum_j a6j F_j=1/24−sum_(i<=5)b_i (AF)_i−gamma F6.
All sums on the left have j=1,...,4. The coefficient matrix has rows 1,c,c²,F restricted to the first four clocks. Subtract a combination of the first two rows from F to get (0,0,1,0), and translate the other rows to clocks 0,1,2,3. Its determinant is up to sign 6, a unit. The right sides involve only already-known row entries. Thus the constructed method satisfies the complete eight rooted order conditions through grade four, with coefficients in Z[1/24][gamma].

**Exact order without more stages.** Construct both variants B=1 and B=2. They share the clocks and b6=1. Let Q(X)=product_(i=1)^4(X−c_i), a monic degree-four polynomial. Subtract the two quadratures: all moments through degree three vanish, hence the difference in the fourth moment equals the difference in Q evaluations. Only b5 changes outside the first four clocks, by 1. Consequently the fourth-moment difference is Q(c5)=4!=24. If both variants had order five, their denominator-cleared bush differences would force 5*24=0, so 5=0 in R. But then neither fifth-order bush equation 5 b^T c^4=1 can hold in a nonzero ring. Hence at least one variant has exact order four. In a local ring choose the variant that fails modulo its maximal ideal for a unit failure certificate. No assumptions on invertibility of 5 are needed.

**Independent replay.** Implemented modular Gaussian elimination and direct evaluations of all eight order conditions for both B choices at every gamma over F_5,F_7,F_11,F_13,F_17,F_19,F_23,F_29,F_31. All 310 tableaux (155 field/diagonal cases) passed grades 1–4; in each case at least one of the two variants failed the grade-five bush. Written proof and exact modular checks, not Lean formalization.

### Exact classification and unique tableau of the three-stage prescribed-diagonal order-four case over rings

The ordinary real minimum is already 3. I established the exact criterion over every nonzero commutative unital ring R with 24 invertible: a three-stage common-diagonal tableau of order at least 4 exists if and only if

P(gamma)=1−12gamma+36gamma²−24gamma³=0.

If it exists, it is unique as an ordered tableau, is exactly order 4 with a unit grade-five chain defect, and its clocks form an arithmetic progression with unit spacing. This handles nilpotent coefficients and arbitrary positive characteristic admissible for p=4, not just real or algebraically closed fields.

**Proof.** The stability denominator of any such three-stage method is (1−gamma z)^3 and numerator degree at most 3. The grade-four chain condition forces the equation P=0. Put h=gamma²−gamma+1/6, H=24h, U=1−4gamma. Both h and U are units: in a residue field, h=0 would give P=4gamma−1, which could not vanish since h(1/4)=−1/48 is a unit; and P(1/4)=−1/8 is a unit. An element that survives in every residue field of a commutative unital ring is a unit.

Write the lower triangle as a21=u, a31=v−w, a32=w, so c=(gamma,gamma+u,gamma+v). In the following, shifted moments m_k equal the integral of (x−gamma)^k from zero to one, interpreted algebraically. In particular m1=1/2−gamma, m2=1/3−gamma+gamma², m3=1/4−gamma+3gamma²/2−gamma³.

The grade-three chain condition gives b3 u w=h. The grade-four equations b^T CAc=1/8 and b^T A c²=1/12, using the quadrature conditions and P=0, respectively give h v=U/12 and h u=U/24. For example Ac=gamma² 1+2gamma(c−gamma 1)+(0,0,uw)^T; for Ac² the baseline on a clock gamma+x is gamma³+3gamma²x+gamma x² and the last-stage correction is uw(2gamma+u). The displayed identities follow by substitution. Thus u=U/H and v=2u, both forced; u is a unit. The first two shifted quadrature moments uniquely fix b, since the sites 0,u,2u have unit differences.

The explicit unique tableau is

u=U/H, v=2u, w=U,
b3=1/(24u²),
b2=(1/2−gamma−2u b3)/u,
b1=1−b2−b3,
A=[[gamma,0,0],[u,gamma,0],[2u−U,U,gamma]].

To verify sufficiency, reduce the identities m2−u m1=1/12 and m3−3u m2+2u² m1=0 modulo P. These establish all four quadrature conditions, including the cubic moment of the three equally spaced clocks. Exact polynomial verification: with M1=1−2gamma, M2=2−6gamma+6gamma², M3=1−4gamma+6gamma²−4gamma³, the polynomial H M2−3U M1−H/2 has zero remainder upon division by P, as does 3H² M3−6UH M2+12U² M1. The three non-bush equations used above hold by construction; the remaining grade-four chain equation is equivalent to P=0 by the stability numerator degree bound and the lower-order chain equations. Also b3 u w=h is satisfied since U=24hu.

**Exactness.** The cleared grade-five chain defect is up to sign Q=1−15gamma+60gamma²−60gamma³. This expression follows by multiplying the formal stability series by its denominator and clearing denominators at degree five, requiring no inverse of 5. Modulo P, Q=−(3/2)(1−10gamma+20gamma²). In a residue field of characteristic 5, the latter quadratic is 1. In all other admissible residue characteristics, imposing the quadratic and P=0 reduces P to (6gamma−1)/5, forcing gamma=1/6, where the quadratic is −1/9, a contradiction. Therefore Q is a unit over R. Two-stage order four is impossible by the preceding order-three classification and its unit grade-four chain defect. Hence this proves exact minimum 3 precisely on the cubic locus. Away from it the prescribed-diagonal minimum is at least 4, with the latest six-stage uniform construction giving an upper bound of 6.

**Independent replay.** Tested every root of P over all 43 primes from 5 through 199 (45 roots across 15 of the fields). Explicit tableau passed all eight grade-one to grade-four conditions and failed the grade-five cleared chain in every case. The two stated polynomial identities were independently reduced to zero by exact integer-coefficient long division, whose only divisions are by factors of 24. Written proof and exact arithmetic, not Lean certification.


