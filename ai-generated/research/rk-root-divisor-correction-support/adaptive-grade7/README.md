# Adaptive output support at grade seven

Status: independently peer-audited exact supplement to the root-divisor correction theorem. As in the earlier adaptive results, the count is the number of nonzero correction weights, allowing inactive predecessor stages. The problem is to prescribe raw selected grade-seven tree corrections, all other weights through that grade zero, and every chain weight zero. This retains the entire scalar stability function. No ordinary-order minimum stage claim is made.

## 1. Sharp answer on the nondegenerate two-variable core

Use the weighted moment variables \(x=X_\bullet\) of weight one, \(y=X_{[\bullet]}\) of weight two, and \(z_1,z_2\) for the two order-three child types (weight three). All moments of weighted degree below six must be zero. Denote the desired degree-six moments involving only \(x,y\) by
\[
      a=L(x^6),\quad b=L(x^4y),\quad c=L(x^2y^2),\quad d=L(y^3).
\]
Let \(M\) be the symmetric four-by-four prescribed moment matrix of
\[
                 (x^3,\ xy,\ z_1,\ z_2).
\]
Its leading block is \(M_2=\begin{pmatrix}a&b\\b&c\end{pmatrix}\); the entry in positions \(i,j\) is the specified moment of the product of the indicated monomials. The remaining top moments are those involving child variables of weights four, five, and six, including zero for the single chain correction.

**Theorem.** Over every real closed field, if \(a\ne0\) and \(ac-b^2\ne0\), the adaptive minimum output support is
\[
                              8+\operatorname{rank}M .
\tag{1}
\]
In particular it is generically **twelve**, as compared with eighty-four for the fixed universal output library. Ranks two and three of \(M\) are also covered; the leading two-variable block is the only nonsingularity assumption beyond \(a\ne0\).

The complementary-grade catalecticant lower bound proves necessity at once. The blocks for weighted degrees \(0,1,5,6\) have rank one by \(a\ne0\). The blocks for degrees two and four have rank two: the two degree-two monomials are \(x^2,y\), and pairing with \(x^4,x^2 y\) gives the invertible \(M_2\). The central degree-three block is \(M\). Their ranks sum to (1). It remains to attain this rank bound by signed atoms.

## 2. Ten atoms pay the two-variable core exactly

We first construct the moments involving only \(x,y\), with **ten** nonzero weights, for arbitrary \(d\) under the assumed guards. Set
\[
             C=c-\frac{b^2}{a}\ne0,\qquad
             D=d-\frac{b^3}{a^2}-3\frac ba C.
\tag{2}
\]
Take the ten fixed \(x\)-nodes \(x_i=i\) for \(1\le i\le10\), and let \(P(X)=\prod_{i=1}^{10}(X-i)\). Choose three distinct auxiliary real points \(r_1,r_2,r_3\) in different bounded gaps between adjacent nodes, each gap chosen so that the sign of \(P\) there is opposite the sign of \(C/a\). Specifically use
\[
 \begin{array}{c|ccc}
 &r_1&r_2&r_3\\\hline
 C/a>0&(1,2)&7/2&11/2\\
 C/a<0&(2,3)&9/2&13/2 .
 \end{array}
\tag{3}
\]
The point \(r_1\) will be determined later. Here the points \(r_j\) are **not** additional atoms. Define the monic cubic \(Q(X)=\prod_{j=1}^3(X-r_j)\) and the ten signed weights
\[
                         w_i=\frac{aQ(x_i)}{P'(x_i)} .
\tag{4}
\]
All weights are nonzero; none of the \(r_j\) is a node. Lagrange interpolation at the ten nodes gives the exact identity
\[
               \sum_i\frac{H(x_i)}{P'(x_i)}=[X^9]H(X)
                        \quad(\deg H\le9).
\tag{5}
\]
It follows that \(L(x^k)=0\) for \(k<6\) and \(L(x^6)=a\).

We seek an auxiliary vector \(\eta\) at the nodes with
\[
 \begin{gathered}
 L(x^k\eta)=0\quad(0\le k\le4),\\
 L(\eta^2)=L(x\eta^2)=0,\quad L(x^2\eta^2)=C,\quad
 L(\eta^3)=D .
 \end{gathered}
\tag{6}
\]
Then \(y=(b/a)x^2+\eta\) has exactly the required two-variable moments by expansion. Indeed every lower linear and quadratic moment vanishes, the three top mixed/pure moments are \(b,c,d\) by (2), and the \(x^6\) moment already equals \(a\).

Let \(F\) be the unique polynomial of degree at most two interpolating
\[
                        F(r_j)=\sqrt{-\frac Ca P(r_j)}>0
                             \quad(j=1,2,3),
\tag{7}
\]
and put \(\eta_i=F(x_i)/Q(x_i)\). The signs in (3) ensure the square roots are of strictly positive numbers. Formula (5) proves \(L(x^k\eta)=0\) even for \(0\le k\le6\).

The first three quadratic constraints in (6) follow from a partial fraction identity. For \(l=0,1,2\), the rational function \(X^l F(X)^2/(Q(X)P(X))\) has simple poles at the \(x_i,r_j\), and its coefficient of \(1/X\) at infinity is zero (its numerator is at least two degrees smaller than its denominator). Summing the simple-fraction numerators therefore gives
\[
 \begin{aligned}
 L(x^l\eta^2)
 &=a\sum_i\frac{x_i^lF(x_i)^2}{Q(x_i)P'(x_i)}\\
 &=-a\sum_j\frac{r_j^lF(r_j)^2}{Q'(r_j)P(r_j)}
   =C\sum_j\frac{r_j^l}{Q'(r_j)}
   =C\delta_{l,2}.
 \end{aligned}
\tag{8}
\]
The final equality is the same leading-coefficient Lagrange identity, now on the three auxiliary points. This argument uses only real polynomial partial fractions.

The remaining cubic constraint determines \(r_1\). The rational function \(F^3/(Q^2P)\) has simple poles at \(x_i\) and double poles at \(r_j\), again no coefficient of \(1/X\) at infinity. At \(r_j\) the simple-fraction numerator is the derivative of \(F^3/(\widetilde Q_j^2 P)\) at \(r_j\), where \(\widetilde Q_j=Q/(X-r_j)\). Using (7), summation of all the simple-fraction numerators gives the exact expression
\[
 \boxed{\quad
 L(\eta^3)=
 C\sum_{j=1}^3
 \frac{3F'(r_j)-F(r_j)
       \left(2\sum_{k\ne j}\frac1{r_j-r_k}
                               +\frac{P'(r_j)}{P(r_j)}\right)}
      {Q'(r_j)^2}.
 \quad}
\tag{9}
\]
Double-fraction numerators contribute no \(1/X\) term. In particular (9) is a continuous function of \(r_1\) throughout its open gap in (3).

At the left endpoint of that gap \(P\) has a simple zero, \(F(r_1)\) is a positive constant times the square root of the endpoint distance to first order, and \(P'(r_1)/P(r_1)\) is the reciprocal distance plus a bounded term. Therefore \(F(r_1)P'(r_1)/P(r_1)\) diverges positively at the left endpoint; at the right endpoint it diverges negatively. All the other terms in (9) remain bounded: \(r_2,r_3\) are fixed outside the closed gap, their distances from \(r_1\) are bounded below, and the interpolation coefficients and derivatives of \(F\) are bounded because its three values are bounded and these separations do not shrink. In particular \(Q'(r_1)^2\) has a finite positive limit at either endpoint. The two endpoint limits of (9) thus have opposite infinite signs. By the intermediate value theorem there is a point \(r_1\) in the gap for every desired real \(D\). This proves the final identity in (6) and hence the complete two-variable core.

The proof just given over the reals transfers to all real closed fields. Concretely the assertion of existence is finite and first-order: the auxiliary points, square roots, ten weights and node values satisfy polynomial constraints after clearing denominators known nonzero; no quantified transcendental function or limit appears in the assertion. Alternatively the endpoint estimates above are rational bounds with a positive square-root denominator, and the intermediate value property holds for these continuous semialgebraic functions over a real closed field.

The signs of the ten weights in (4) are useful below. If \(C/a<0\), the three roots are in even-indexed gaps. On each pair of consecutive nodes \((1,2),(3,4),\ldots,(9,10)\), \(Q\) has constant sign while \(P'\) has opposite signs, yielding five positive and five negative weights. If \(C/a>0\), the three roots are in three different odd-indexed gaps, one inside each of three such pairs. For \(a>0\) the first and third pairs then have two positive weights each and the second pair two negative weights, with the other pairs balanced; this gives six positive and four negative weights. For \(a<0\) the counts reverse. In every case there are at least four weights of each sign.

## 3. Complete the higher-weight variables with only the necessary extra atoms

Write
\[
 M=\begin{pmatrix}M_2 & B\\ B^\top & G\end{pmatrix},
 \qquad S=G-B^\top M_2^{-1}B .
\tag{10}
\]
If \(k=\operatorname{rank}S\), then \(\operatorname{rank}M=2+k\). We will add only \(k\) atoms to the ten-atom core.

Use the symmetric bilinear form on atom coordinates \(\langle u,v\rangle=\sum_i w_i u_i v_i\), associated with the signed weights (4). The vectors \(q_1=x^3,\ q_2=xy\) have Gram matrix \(M_2\), and are orthogonal to all four lower vectors \(1,x,x^2,y\): these pairings have weighted degree at most five and have already been paid.

Split the weight at a chosen atom into two equal weights at identical \(x,y\) values, creating one additional atom without changing any two-variable moment. The contrast vector with components \(+1,-1\) on those two copies and zero elsewhere is orthogonal to every vector constant on the copies, in particular all the lower vectors and \(q_1,q_2\); its squared norm is the original nonzero weight. Choose \(k\) such splits at different original atoms, taking the signs of the split weights to match the nonzero inertia of \(S\). The supply of each sign in Section 2 makes this possible. The contrast vectors are mutually orthogonal and span a \(k\)-dimensional form with those signs. By diagonalization and square roots in a real closed field there are two vectors \(v_1,v_2\) in their span with Gram matrix exactly \(S\), including when \(S\) is singular.

For the two child variables of weight three set their atom vectors to
\[
        z_j=q_1 (M_2^{-1}B)_{1j}
                   +q_2 (M_2^{-1}B)_{2j}+v_j
                       \quad(j=1,2).
\tag{11}
\]
These have all four required lower moments zero, since both summands are orthogonal to \(1,x,x^2,y\). Their pairings with \(q_1,q_2\) give \(B\), and their mutual Gram is \(B^\top M_2^{-1}B+S=G\). These are exactly all degree-six moments involving weight-three variables. The construction needs no nonsingularity of \(G\) or \(S\).

For any child type \(u\) of weight four, set
\[
                       X_u=\alpha x^4+\beta x^2 y
\]
where \((\alpha,\beta)^\top\) solves the two-by-two system \(M_2(\alpha,\beta)^\top=(L(x^2X_u),L(yX_u))^\top\) for its prescribed top moments. Both lower moments \(L(X_u),L(xX_u)\) automatically vanish; the two selected pairings are exactly the displayed system. For a weight-five child variable use \(X_u=(L(x X_u)/a)x^5\), and for weight six use \(X_u=(L(X_u)/a)x^6\), with zero coefficient for the chain child type. No additional nonlinear product involving these variables has weighted degree at most six.

This exhausts the moments: the \(x,y\) core, the weight-three pairings with \(1,x,x^2,y,x^3,xy\) and each other, the weight-four pairings just paid, and the remaining linear moments. There are \(10+k=8+\operatorname{rank}M\) nonzero weights. The preceding exact atomic realization theorem converts them to an explicit stage matrix with inactive integer-profile predecessor stages, all longer chain corrections zero. This attains the lower bound (1).

No claim is made in this supplement if \(a=0\) or \(C=0\); the generic set and all ranks of \(M\) under the stated leading guards are covered.

## 4. Nonnegative clocks without increasing output support

The atomic constructions at grades five through seven, and more generally any finite signed atomic representation of a correction supported at one grade \(n\), can be realized with all correction-stage abscissae nonnegative. In its weighted moment representation the clock variable is exactly \(x=X_\bullet=(A\mathbf1)_i\). Replacing every atom's \(x\) by \(x+t\) for a common sufficiently large \(t\) preserves all prescribed moments: the top term of the binomial expansion is unchanged, while each additional term has smaller weighted degree and hence moment zero. Lower moments remain zero. The full integer predecessor library itself has nonnegative clocks; the realization's appended rows have row sums precisely the chosen clock coordinates. No extra modifiable output entry is needed. In the grade-seven construction the nodes \(1,\ldots,10\) are already positive.

The fixed root-divisor grid library constructed in the parent proof has nonnegative clocks directly: the row (7) there has row sum \(k_\bullet\) (zero if the leaf-child type is absent), because the predecessor extraction row has moment one on the leaf only when it corresponds to that type. Its integer predecessor rows likewise have nonnegative sums. Thus this clock guard holds also for the optimal fixed support over ordered coefficient rings with the factorial-unit guard.

In either explicit realization, a sufficiently small positive scalar \(\rho\) scales every strict entry to give clocks in \([0,1]\). Dividing the correction weights by \(\rho^{n-1}\) preserves the chosen raw grade-\(n\) correction, all lower zeros and all chain zeros. Over a finite-radix localization one may take positive radix units for this scaling when the data are representable there. This is a clock guard, not a claim of nonnegative entries of \(A\), nonnegative output weights, bounded conditioning, or a fixed floating-point mantissa. The grade-seven adaptive construction in general uses algebraic, not necessarily radix-valued, coefficients.

## 5. Exact replay

Run `node verify-grade7.js` in this supplement directory. It verifies the SHA256 of `../verify.js`, reuses the parent replay's exact tree enumeration, profile inverse and stage recursion, and prints the included expected JSON receipt.

The core passed 264 exact checks in formal multiquadratic arithmetic, including both signs of the gaps, every linear and quadratic auxiliary moment, and the equality of the direct cubic moment and the double-pole expression (9). For all four choices of signs of a and C, exact rational square-root intervals with 180 fractional bits at endpoint distance 2^-60 also certify opposite cubic values bracketing every number in [-1000000,1000000]. The all-real range is the proof in Section 2, not an inference from these finite brackets.

Across 24 split-weight cases covering all central ranks and inertia sign choices, the replay checks 2,720 weighted moment coordinates (including clock translations) and 338 exact contrast/clock entries. Eight representative cases also run the independent full integer-profile realization and actual RK stage recursion, passing 712 paid and longer-chain coordinates. The clock formula for the fixed root-divisor grid is checked in 831 entries through grade eight. These are exact statements and arithmetic proofs, not floating-point rankings or Lean-native results.
