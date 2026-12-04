# Four distinct ghost predecessors are impossible in the clean paired invisible ERK16 chart

**Theorem.** Let a real strictly explicit 25-stage Runge–Kutta tableau satisfy ordinary rooted order sixteen. Use rooted grade equal to tree size minus one. Assume that \(f_8=9\), the first reverse seed is zero, the original reverse grade-six rank is seven, and the actual quadratic reverse seed has exactly three numerical labels. Write \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), and \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\). Suppose \(\mathbf b\odot\mathbf q\ne0\) but \(\mathbf b\odot F_4=U\), the signed reverse seed span. Then neither of the two clean paired moving live grids left by the [fixed-grid and ten-ghost exclusion](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-fixed-grid-exclusion/README.md) is possible.

**Clean chart and inputs to the proof.** These are the original physical stages, not a quotient tableau. In either moving census there are six live true seed stages in three pairs, nine silent sites supporting the original pure column \(\mathbf g\) at nine distinct numerical clocks, and nine distinct nonzero live nonseed sites, one the literal unit terminal. The one further physical site is the literal zero origin; it is either live (the both-endpoint moving grid) or silent (the silent-origin moving grid). Thus there is no additional silent site at a nonzero clock. The support \(Q\) of the forward quadratic defect consists of the six seed stages, and \(G=\operatorname{supp}\mathbf g\) is disjoint from \(Q\). The [paired-axis theorem](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-small-pair-axis/README.md) gives the actual seed indicators \(\mathbf1_{Q_\alpha}\) in \(V\subseteq F_4\), and
\[
  F_j=V+\mathbf g\,\mathbb R[X]_{\le j-4}(\mathbf c)\quad(4\le j\le7).
  \tag{1}
\]
The ordinary weights on each seed pair are opposite and the two physical stages agree on \(E_{11}\), as in the [original fixed-grid proof](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-fixed-grid-exclusion/README.md#1-exact-original-live-reads-at-grades-eight-nine-and-ten).

Every column in \(F_7\) vanishes on each live nonseed stage. Indeed its scalar weighted moments through degree eight are zero by the true pure product law. The \(Q\)-terms cancel pair by pair, the \(G\)-weights are zero, and the literal origin pure read is zero by anchoring. The nine nonzero live nonseed sites have individually nonzero weights and distinct clocks; the nine remaining moment equations are a Vandermonde system. This argument does not use the position, positivity or numerical order of the proper clocks, any scalar interpolation model for \(\mathbf g\), or the grade-eight live read.

## 1. The first proper receiver requires at least four distinct prior ghost sites

Let \(a\ne0,1\) be the clock of the first physical proper live nonseed receiver. The ordinary stage equation there gives \((A\mathbf c)_a=a^2/2\), since this physical stage is outside \(Q=\operatorname{supp}\mathbf q\). The only possible preceding nonzero inputs in \(\mathbf c\) are true seed sites and ghost sites: the literal origin has clock zero, no earlier proper live nonseed receiver exists, and the terminal is last.

The sum of this receiver's \(A\)-coefficients over each physical seed fibre is zero, because \(A\mathbf1_{Q_\alpha}\in F_5\subseteq F_7\). Their contributions to \(A\mathbf c\) therefore cancel. Also \(A(C^j\mathbf g)\in F_{5+j}\subseteq F_7\) for \(j=0,1,2\). Consequently the receiver's coefficients on its preceding ghost sites, each multiplied by the corresponding nonzero \(g_i\), annihilate the powers \(1,X,X^2\) on their distinct clocks. If there were at most three preceding ghosts, this Vandermonde system would make all those coefficients zero as well, contradicting \(a^2/2\ne0\). Thus at least four physical ghosts precede \(a\).

## 2. Two divided-difference identities on the first four ghosts

Take the first four physical ghosts before \(a\) in their original order, with pairwise distinct clocks \(x_1,x_2,x_3,x_4\) and nonzero ghost values \(g_1,g_2,g_3,g_4\). The scaled ghost block \(T\) has entries \(A_{ij}g_j/g_i\), with \(i,j\) here referring to these four physical stages. It is strictly lower triangular. All inputs from \(\mathbf g\) at non-ghosts are zero, so this block suffices for its first four ghost reads.

For each \(\ell=0,1,2\), \(T\) sends samples of any polynomial of degree at most \(\ell\) into samples of a polynomial of degree at most \(\ell+1\). This follows directly from \(A(P(C)\mathbf g)\in F_{5+\ell}\) and (1), since the \(V\)-part vanishes at ghosts. In particular with \(p_\ell(X)=\prod_{j=1}^{\ell}(X-x_j)\), strictness makes \(Tp_\ell\) vanish at the first \(\ell+1\) clocks, so it is \(\tau_\ell p_{\ell+1}\) there and at the other first-four sites, for a single scalar \(\tau_\ell\).

There is also a scalar input identity. On these ghost clocks put \(s_m(x_i)=x_i^m/g_i\). Every physical predecessor of any of these four ghosts is a ghost, a true seed, or the literal zero origin. For \(m\ge1\) the origin contributes zero. The sum of the true seed terms in the \(A\)-advance of \(X^m\) is a fixed linear combination of \(A\mathbf1_{Q_\alpha}\), hence at ghosts is \(g_i\) times an affine polynomial, by (1) in grade five. The paid scalar primitive
\[
  A\mathbf c^{\odot m}
      -\frac{\mathbf c^{\odot(m+1)}}{m+1}\in F_{m+1}
  \tag{2}
\]
is the [actual rooted primitive](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean), valid for all \(m=1,\dots,5\) used here. For \(m\le4\) its ghost read is \(g_i\) times an affine polynomial, because \(F_{m+1}\subseteq F_5\); for \(m=5\) its ghost read is \(g_i\) times a quadratic, from \(F_6\). Dividing the actual stage identity by \(g_i\) gives
\[
 (T s_m)(x_i)=\frac{x_i^{m+1}}{(m+1)g_i}+\pi_m(x_i),
 \qquad
 \deg\pi_m\le
 \begin{cases}1,&1\le m\le4,\\2,&m=5.\end{cases}
 \tag{3}
\]
Here the same polynomial \(\pi_m\) applies to all four physical reads. No formula for \(g_i\) in terms of \(x_i\) is required.

For \(n=3,4\), write \(\Lambda_n(X)=\prod_{i=1}^n(X-x_i)\) and \(t_n=\tau_{n-2}\). The highest Newton coefficient of \(Tf\) on the first \(n\) sites is \(t_n\) times the highest Newton coefficient of \(f\) on the first \(n-1\) sites. In fact strictness makes the first \(n\) reads depend only on those \(n-1\) input samples. Interpolate them in the basis \(p_0,\ldots,p_{n-2}\) and use \(Tp_\ell=\tau_\ell p_{\ell+1}\); only the last basis coefficient can contribute. The leading interpolation coefficient on \(n\) distinct points for a sample \(u\) is \(\sum_i u(x_i)/\Lambda_n'(x_i)\).

For each \(m=1,\ldots,n+1\), apply that identity to \(f=s_m\); the highest Newton coefficient of \(\pi_m\) is zero by (3). Use \(\Lambda_n'(x_i)=(x_i-x_n)\Lambda_{n-1}'(x_i)\) for \(i<n\). With \(P=X^{m-1}\), this says precisely that
\[
 \mathcal L_n(P)\coloneqq
 \sum_{i=1}^n
 \frac{x_i^2P(x_i)-t_n(x_i-x_n)(X^2P)'(x_i)}
      {g_i\Lambda_n'(x_i)}
       =0 .
 \tag{4}
\]
Thus (4) annihilates every polynomial \(P\) of degree at most \(n\). If \(t_n=0\), a Lagrange polynomial of degree at most \(n-1\) isolating an index with \(x_i\ne0\) contradicts (4). Accordingly \(t_3,t_4\ne0\).

## 3. Hermite interpolation contradicts the first four ghost sites

We use the following elementary coefficient description. On \(n\) distinct nodes, sample values and first derivatives at the first \(n-1\) and only a value at the last. Let \(\Omega_n=\Lambda_{n-1}^2(X-x_n)\). A linear functional on these \(2n-1\) samples that kills polynomials of degree at most \(n\) is uniquely given by a polynomial \(H_n\) of degree at most \(n-3\): take the sum of the coefficients of \((X-x_i)^{-1}\) in the partial fractions of \(P H_n/\Omega_n\). For \(\deg P\le n\) the rational function decays at least quadratically at infinity, so this sum is zero. The correspondence is injective: at a double node \(i<n\), the coefficient of \(P'(x_i)\) is \(H_n(x_i)/((x_i-x_n)\Lambda_{n-1}'(x_i)^2)\); at the simple node it is \(H_n(x_n)/\Lambda_{n-1}(x_n)^2\) multiplying \(P(x_n)\). If all these coefficients vanish, \(H_n\) vanishes on all \(n\) distinct sites. Finally the dimension of the annihilator is \((2n-1)-(n+1)=n-2\), the dimension of these \(H_n\). This dimension calculation follows from Hermite interpolation: the sample map on polynomials of degree at most \(2n-2\) is injective, since a polynomial in its kernel is divisible by \(\Omega_n\); hence it is an isomorphism and is still injective on degree at most \(n\).

First, none of \(x_1,x_2,x_3\) is zero. If one were zero, its entire contribution to \(\mathcal L_3\) would vanish, and there would be at most four remaining Hermite sample coordinates (at most three if a double node had disappeared). Since degree-three polynomials interpolate those coordinates, the functional would have to be zero on each separately. At least one of the first two nodes remains nonzero, and its derivative coefficient in (4) is nonzero because \(t_3\ne0\) and the clocks are distinct. This is a contradiction.

Now apply the coefficient description to (4) for \(n=3,4\), allowing even \(x_4=0\). Comparing the derivative coefficients at the double sites and the value coefficient at the simple site gives, with \(k_i=x_i^2/g_i\),
\[
 H_n(x_i)=-t_n k_i\Lambda_n'(x_i)\quad(i<n),
 \qquad H_n(x_n)=k_n\Lambda_n'(x_n).
 \tag{5}
\]
In particular \(H_3\) is a nonzero constant. At \(i=1,2\) the first equality for \(n=3,4\) yields
\[
 H_4(x_i)=(t_4/t_3)H_3(x_i-x_4).
\]
The degree of \(H_4\) is at most one, so it is this affine polynomial everywhere. In particular \(H_4(x_4)=0\). The last equality in (5) makes this impossible unless \(x_4=0\).

If \(x_4=0\), the fourth site's entire contribution again vanishes. As a functional of the first three double sites, \(\mathcal L_4\) kills degree at most four. Its annihilator is one-dimensional and is given by a nonzero constant numerator over \(\Lambda_3^2\), by the same partial-fraction and interpolation argument. In this representation the ratio of value and derivative coefficients at \(x_i\) is \(-\Lambda_3''(x_i)/\Lambda_3'(x_i)\): at a double pole this ratio is minus the logarithmic derivative of \((\Lambda_3/(X-x_i))^2\). From (4) the ratio instead is \((2-1/t_4)/x_i\), because \(x_i\ne0\). It follows that
\[
 x_i\Lambda_3''(x_i)=(1/t_4-2)\Lambda_3'(x_i)\qquad(i=1,2,3).
\]
The difference polynomial has degree at most two and three distinct roots, hence is zero. Its leading coefficient gives \(1/t_4-2=2\), and its other coefficients give \(\Lambda_3=X^3+\text{constant}\). This is already impossible for three distinct real roots.

The final step also holds over any characteristic-zero field: at \(i=1,2\), let \(j\) be the other index. Comparing the value-to-derivative ratios for \(\mathcal L_3\), with its constant numerator over \(\Lambda_2^2(X-x_3)\), gives
\[
 1/t_3=1+2(x_i-x_3)/x_i+2(x_i-x_3)/(x_i-x_j).
\]
Since \(\Lambda_3=X^3+\text{constant}\), evaluating \(\Lambda_3''/(2\Lambda_3')\) at \(x_i\) gives \(1/(x_i-x_j)+1/(x_i-x_3)=1/x_i\). The preceding displayed expression is consequently \(3-4x_3/x_i\) at both \(i=1,2\), contrary to \(x_3\ne0\) and \(x_1\ne x_2\).

Thus the first four distinct physical ghosts cannot all precede the first proper receiver, contradicting section 1. This excludes both clean paired moving grids, including the both-endpoint quartic residual, without a ghost polynomial model, any resultant, or the earlier finite candidate-pair reduction. Together with the preceding fixed-grid and ten-ghost exclusions this closes the paired invisible fourth-grade three-seed-label case with \(\mathbf b\odot\mathbf q\ne0\). It does not close the different case \(\mathbf b\odot\mathbf q=0\) with at least three silent weights, other seed-label counts, or the other width-25 forward/reverse rank charts. This is a written proof, not a Lean-native theorem.
