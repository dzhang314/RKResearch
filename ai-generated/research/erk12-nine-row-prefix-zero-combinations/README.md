# Two tree combinations exclude a ten-stage completion of the nine-row ERK12 prefix

**Result.** Fix any nonzero real dilation ρ of the nine-row forward part of the [twenty-stage ERK12 construction](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md). In **every** nineteen-stage real explicit completion of order twelve, at least one of the ten subsequent stages must have
\[
 c_i\notin\{\rho/2,\rho\},\qquad (A C^2\mathbf1)_i\ne c_i^3/3 .
\]
Here \(\mathbf c=A\mathbf1\) and \(C=\operatorname{diag}(\mathbf c)\). In particular, a completion retaining all weight vectors through size four on these stages is impossible if those vectors were nominal there. No assumption is made on the weights, the strict incoming coefficients, the chronological order of the new abscissae, the number of distinct abscissae, or the location of repeated ones.

The proof reduces this family to the [strict ten-row argument](../erk12-f9-three-contact-direct-topology-veto/README.md), equations (1), (2) and §§2–5. It does **not** identify the two forward tableaux in those constructions. The earlier argument first uses a different physical rank-eight prefix to derive the equations. Here two explicit linear combinations of trees give exactly those equations without its prefix assumptions.

## 1. Eliminate the first nine stages

For a tree of size \(n\), its Butcher weight vector has nominal polynomial \(nX^{n-1}/t!\). A linear combination inherits the corresponding linear combination of polynomials. Order twelve says that the weighted sum of the vector equals the integral of its nominal polynomial on \([0,1]\), whenever all trees used have size at most twelve. Extension applies \(A\) and integrates the polynomial from zero; taking the rooted sum with the two-vertex tree applies \(C\) and multiplies by \(X\). Each operation adds one vertex.

We want a vector zero on the first nine rows, and equal to its nominal polynomial evaluated at each remaining abscissa. Then the same two operations can never use any coefficient connecting the first nine rows to the last ten.

Put
\[
 K(X)\coloneqq X(X-\rho/2)(X-\rho),\qquad
 Q(X)\coloneqq (X-\rho/3)(X-2\rho/3).
 \tag{1}
\]
The two combinations are
\[
 \begin{aligned}
 \mathbf h&\coloneqq (C-\tfrac{\rho}2 I)(C-\rho I)
   \big[\mathbf c+\tfrac{27}{\rho^2}(AC^2\mathbf1-\tfrac13 C^3\mathbf1)\big],\\
 \mathbf v&\coloneqq K(C)Q(C)\mathbf1 .
 \end{aligned}\tag{2}
\]
Their nominal polynomials are \(K,KQ\); every term has size at most six. Indeed \(AC^2\mathbf1\) is the extension of the three-vertex bush and has nominal polynomial \(X^3/3\). Even after two more leaves the size is only six. In both combinations every immediate child has size at most three.

The normalized first nine abscissae, divided by ρ, are \(0,1/3,2/3,1/3,1,1/2,1,1,1/2\). Hence \(\mathbf v\) vanishes there. So does \(\mathbf h\): at the first four stages
\[
 (AC^2\mathbf1)_i-c_i^3/3=-\rho^2 c_i/27 .
\]
This follows just from the leading four rows, whose nonempty strict coefficients before dilation are \(1/3\), \((0,2/3)\), and \((1/12,1/3,-1/12)\). The two outer factors dispose of every other prefix coordinate. Thus even the entries in prefix rows 5–9 need only give the indicated abscissae, not their remaining order properties.

Suppose the asserted failure never occurs. On the ten suffix coordinates, the combinations in (2) now equal their nominal polynomials evaluated there. No other stage conditions have been used. This is more general than prescribing the exact weight vectors through size five, or even through size four.

## 2. All required degrees at the correct cost

Let \(E\) evaluate at the ten suffix abscissae, \(B\) be the strict suffix block of \(A\), and \(\boldsymbol\lambda\) the ten suffix weights. A tree combination with physical vector \((\mathbf0,E f)\) and nominal polynomial \(f\) remains zero in the prefix after extension or addition of a leaf. Its suffix becomes \(BE f\) or \(E(Xf)\), respectively. The nominal result is \(Jf\) or \(Xf\), where
\[
                 (Jf)(x)\coloneqq \int_0^x f(u)\,du .\tag{3}
\]
Only the leaf operation is used to enlarge the initial polynomial space. Through size six we have \(K\langle1,Q\rangle\). For \(7\le n\le12\) we have all \(K\mathcal P_{n-4}\), where \(\mathcal P_d\) means polynomials of degree at most \(d\). Indeed divide by the monic \(Q\); the quotient has degree at most \(n-6\), and the remainder is affine. Thus the combinations needed are \(\mathbf h,C\mathbf h,\mathbf v,\ldots,C^{n-6}\mathbf v\). In particular there is no cost of seven at the size-six boundary. Equivalently \((2X/\rho-1)^2=4Q(X)/\rho^2+1/9\), so the size-six space agrees exactly with that of the twenty-row construction.

Taking the output for \(n=12\) proves that the suffix quadrature integrates \(K\mathcal P_8\) exactly. The difference from the continuous integral on \(\mathcal P_{11}\) therefore factors through the degree-two remainder modulo \(K\). Equivalently, it is supported at the three distinct contacts \(0,\rho/2,\rho\) by interpolation. **Only this scalar statement is needed.** It neither assumes nor infers that every individual off-contact forward weight vanishes. With at most three noncontact groups of nonzero net mass, the effective rule would have at most six sites. Five or fewer contradict the square of the nodal polynomial. Six would include zero, and \(X\) times the five other squared nodal factors gives the same contradiction in degree eleven. Thus at least four noncontact groups have nonzero net mass.

## 3. The same two hypotheses as the strict ten-row argument

Write \(T=1-X\) for the reflected coordinate. Reverse the suffix indexing so that \(M=B^{\mathsf T}\), in that indexing, is strictly lower triangular. Start a word \(w\) at \(\boldsymbol\lambda\), applying either \(M\) or multiplication by the reflected clock diagonal; write \(\mathbf W_w\) for the result. Its continuous counterpart \(f_w(T)\) starts at 1 and uses integration from zero in \(T\) or multiplication by \(T\). The reflected multiplication on a vector is the identity minus leaf addition, so it costs at most one vertex.

Pairing a tree combination from §2 with the word, in reverse order on the tree side, gives
\[
 \mathbf W_w^{\mathsf T}E f=\int_0^1 f(X) f_w(1-X)\,dX
 \quad
 \begin{cases}
 f\in K\mathcal P_{8-j}, & j=|w|\le5,\\
 f\in K\langle1,Q\rangle, & j=6 .
 \end{cases}\tag{4}
\]
Indeed the size budget is \(12-j\) before the word. Continuous transposition of \(J\) integrates from \(X\) to 1, hence from 0 to \(T\) after reflection. Discrete transposition never changes the original strict chronology. Thus (4) is an ordinary pairing of weight vectors with linear functionals obtained from tree templates.

**Lower moments.** Subtract scalar quadrature from (4) for \(j\le5\). Let \(\boldsymbol\delta_w\) denote the difference between \(\mathbf W_w\) and the componentwise product of \(\boldsymbol\lambda\) with \(f_w(T)\) evaluated there. Pool these coordinates by the \(m\) distinct noncontact reflected abscissae \(u_i\) using \(U\); discard contact rows only in this pooling map. Put
\[
 N(T)\coloneqq\prod_{i=1}^{m}(T-u_i),\qquad l\coloneqq 10-m .
 \tag{5}
\]
The vector with entries \(K(1-u_i)(U\boldsymbol\delta_w)_i\) annihilates every polynomial through degree \(8-j\). Lagrange interpolation gives
\[
 K(1-u_i)(U\boldsymbol\delta_w)_i=q_w(u_i)/N'(u_i),\qquad
 \deg q_w\le m-2-(8-j)=j-l .
 \tag{6}
\]
For a negative bound this means zero. This is equation (1) of the cited argument. No raw weight or repeated difference has been divided out.

**Two final functionals.** For \(h\in K\langle1,Q\rangle\), let \(\ell_h\) interpolate \(Jh\) at the three contacts in degree at most two. Then \(Jh-\ell_h\in K\mathcal P_3\). For \(j\le5\), (4) applies both to this polynomial and to \(h\) with one extra primitive. Subtraction yields
\[
 \boldsymbol\eta_h\coloneqq M^{\mathsf T}Eh-E(Jh-\ell_h),\qquad
 \boldsymbol\eta_h^{\mathsf T}\mathbf W_w
      =\int_0^1\ell_h(X) f_w(1-X)\,dX .
 \tag{7}
\]
These are exactly the two independent-input instances of equation (2) there. At \(j=5\) the costs are \(7+5=12\) and \(6+1+5=12\), respectively. Taking pure reflected powers and subtracting also shows that \(\boldsymbol\eta_h\) annihilates every \(\boldsymbol\delta_w\). There is no assumption that the two continuous primitive means are independent.

## 4. Where the earlier proof applies

The rest is an invocation of the [strict ten-row exclusion, §§2–5](../erk12-f9-three-contact-direct-topology-veto/README.md#2-degree-six-high-rigidity-also-at-rank-one-means), not an invocation of its rank-eight prefix or of a claim that a different full tableau can literally be folded. Its inputs after §1 are the actual strict matrix and its actual words, the signed scalar rule, (6), (7), and two independent size-six polynomials of degree at most five vanishing at the three contacts. All were just proved.

The key check for transferring its smaller-tail arguments is that a nonzero \(h\) cannot have \(\boldsymbol\eta_h=E(Kp)\) for \(\deg p\le3\). Otherwise (7) on pure powers and degree-eleven quadrature make \(Kp-\ell_h\) orthogonal to \(\mathcal P_5\). It vanishes at zero and has degree at most six, so testing against its quotient by \(X\) proves it zero. Then \(\ell_h=0\), whence \(Jh\) has a double zero at each contact, i.e. \(Jh\) is a nonzero multiple of \(K^2\). At the first noncontact suffix row in **primal** order, \(BEh=0\) by strictness but \(Jh\ne0\), contradicting \(\boldsymbol\eta_h=0\). An extra polynomial coefficient or one common free coordinate in the representations of both functionals is removed by a nonzero linear combination. This is why the earlier proof needs no independence of the means.

Its case split is on \(m\), not on the chronological locations of particular contacts. Compared with the four-contact nine-row auxiliary proofs, holding \(l\) fixed adds one group and subtracts one degree from the contact polynomial. The relative bound \(j-l\) is unchanged. The interpolation degree for a grouped functional divided by \(K\) rises by one and the physical degree is unchanged. The positivity tests involving \(K^2\) have smaller degree; the strict chronological arguments have at least as many distinct labels available.

* \(m=10\): §3 and the [distinct argument](../erk12-f10-nine-distinct-ideal-veto/README.md).
* \(m=9\): §4 and the [one-loss argument](../erk12-f10-eight-label-two-mean-veto/README.md).
* \(m=8\): §4, [two-loss filtration](../erk12-f10-seven-label-true-filtration/README.md) and [single hidden direction](../erk12-f10-seven-label-single-hidden-veto/README.md).
* \(m=7,6\): §4 and [strict growth and three successive moments](../erk12-f10-six-and-five-label-closures/README.md).
* \(m=5\): the same rank argument leaves either the [rank sequence \(1,2,3,4\)](../erk12-f10-four-label-clock-staircase-veto/README.md) or the full five-dimensional pooling kernel. In the latter case the two functionals descend to five groups, hence are of the form \(E(Kp)\) with \(\deg p\le4\); cancel the top coefficient as above.
* \(m=4\): §5. Equation (6) implies that all deviations pool to zero. The restriction of (7) to the six-dimensional pooling kernel has rank two by the preceding degree-six argument. The deviations through five thus span at most four dimensions, forcing the same impossible rank sequence by strict growth. Smaller \(m\) contradicts the scalar rule.

This proves the scoped obstruction using those cited written strict-row arguments. It is not a new general nineteen-stage exclusion. A different prefix, or a suffix in which the displayed third-degree primitive fails away from \(\rho/2,\rho\), is not excluded. The two vector identities and the word reduction before positivity also make sense over commutative rings with \(12!\) and ρ invertible. The cited positivity argument is over the reals.

## Reproduction and scope

Run `python3 -B verify.py` with SymPy. The independent check uses the literal rational prefix of [the earlier forward profile file](../erk12-twenty-f9-r4-radau-eleven/profiles.py), the unnormalized tree recursion, symbolic ρ, monic quotient bases, and exact checks of the continuous transposition budgets. It checks the new reduction, not the older case split. This is a written argument with exact arithmetic, not a Lean theorem.

The prior [distinct-site map](../erk12-fixed-prefix-distinct-scope-map-and-dead-rho/README.md) is subsumed as a nonexistence statement for this fixed prefix and nominal profile scope; its additional necessary conditions, eliminants, and historical coefficient evidence are not claimed as consequences. The two input combinations also apply when the third contact carries nonzero weight and when the prescribed adjacent repeat is moved or removed.
