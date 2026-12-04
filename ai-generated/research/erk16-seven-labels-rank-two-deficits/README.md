# The fourteen-seed rank-two fifth fit is impossible at both remaining deficits

**Theorem.** In the original real width-25 strictly explicit order-sixteen chart with \(f_8=9\), first reflected seed zero, \(\dim L_6=7\), exactly seven numerical quadratic-seed labels on fourteen physical seed rows, and a nonzero extra offseed annihilator restriction, the true fifth seed fit cannot have rank two and blind deficit one or two. This leaves no fourteen-seed chart after the separate rank-three and fixed-grid end exclusions. The proof below uses no fixed-node arithmetic and is not yet formalized in Lean.

Grades are tree size minus one. Write \(C=\operatorname{diag}(\mathbf c)\), \(\mathbf c=A\mathbf1\), and \(Y=I-C\). Let \(J=\{i:d_i=0,\ y_i b_i\ne0\}\), and \(G\) be the nonorigin, nonterminal, zero-seed \(yb\)-zero sites. The actual inputs are the [seven-label census](../erk16-width25-eighth-nine-rank-seven-offseed-three-clock-floor/README.md), [nine-sum identity](../erk16-width25-eighth-nine-rank-seven-fourteen-pool-sum-eight/README.md) and [low fits with the fixed-grid ends](../erk16-width25-eighth-nine-rank-seven-fourteen-fixed-grid-ends/README.md). They give \(f_5,f_6,f_7=5,6,7\) and \(F_7|_J=0\). There are \(10-h\) separate physical \(J\)-sites with distinct numerical clocks, \(h=|G|\). Under rank two and deficit one or two, \(h=4\) or \(5\); hence some \(J\)-site has a nonzero clock \(c_i\). In fact at most one \(J\)-clock has \(c_i=0\). The true \(F_5\) seed kernel \(U\) has rank three, is clock-invariant and lies in the rank-\(h\) compensated blind carrier \(\mathcal H\) supported on \(G\) and the literal terminal \(t\). The quotient dimension is \(\delta=h-3\le2\). None of these counts concerns the number of live zero-mass pooled labels.

## 1. Earn the one-head pure flag at grade four

The rank-two fifth trace has base \(Q_0\), with trace \(Q_0\operatorname{span}(1,Y)\), and the actual \(F_4\) trace is spanned by \(Q_0\) with a genuine lift \(\mathbf w_0\in F_4\), by the [low-lift theorem](../erk16-width25-eighth-nine-rank-seven-fifteen-seeds/README.md#2-earn-low-original-base-and-marked-lifts). The active seed count is \(r_0=9-h\), either four or five. The \(F_3\) trace must vanish: a nonzero lift of \(Q_0\) there would have its clock mark \(YQ_0\) in the one-dimensional \(F_4\) trace, impossible on at least two distinct active clocks. Thus \(F_3\subseteq U\).

If \(f_4=3\) then \(F_4\cap U\) has rank two, contains \(F_3\), and equals it by \(f_3\ge2\). The actual inclusion \(YF_3\subseteq F_4\), and invariance of \(U\), make \(F_3\) clock-invariant. The [paid outgoing gain at grade three](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) then gives \(f_4\ge2+\lfloor(3+1)/2\rfloor=4\), a contradiction. The input separation is that for the original explicit order-sixteen tableau, and the primitive costs are within grade four. Because \(3\le f_4\le4\), the actual \(f_4=4\) and \(U\subseteq F_4\). Marking \(\mathbf w_0\) and comparing its nonzero values on at least four active seed clocks now gives the actual flag
\[
                F_j=U+\mathbf w_0\,\mathbb R[X]_{\le j-4}(\mathbf c)
                      \qquad(4\le j\le7)
 \tag{1}
\]
by dimension. In particular \(AU\subseteq F_5\), and \(A\mathbf e_t=0\) by strictness.

## 2. Remove the blind invariant part without using a later physical read

Take the quotient of the original stage vectors by \(K=U+\mathbb R\mathbf e_t\). On original \(G\)-coordinates, the restriction \(U_G\) has dimension three: no nonzero vector of \(U\), which has zero ordinary mass, can be supported only at the literal terminal with nonzero \(b_t\). The extra terminal axis in \(K\) permits its terminal coefficient to be ignored. Because \(U_G\) is diagonal-clock invariant, interpolation in the finitely many actual clocks makes it the direct sum of its intersections with their physical fibres. On each such \(G\)-fibre choose a basis of the annihilator of that intersection. By row reduction from the largest physical index down, take each nonzero covector to have a distinct rightmost nonzero index; normalize its coefficient there to one. Such rows are supported only at a single clock. There are exactly \(\delta\) chosen blind covectors in total.

Take these covectors together with the literal coordinate reads at every physical index outside \(G\cup\{t\}\). Their ordered matrix \(\Phi\) has kernel precisely \(K\); the order is that of their distinct physical pivot indices. Every row reads only physical indices at or before its own pivot, with nonzero coefficient at the pivot, and every row is homogeneous in its numerical clock \(x_i\) (a forward clock \(c\)). Let \(D=\operatorname{diag}(x_i)\), \(\boldsymbol\lambda=\Phi\mathbf1\) and \(\mathbf g=\Phi\mathbf w_0\). Here \(\lambda_i\) is the scalar read of the constant column, not an output weight. We have \(\Phi C=D\Phi\) and hence (1) gives
\[
              \Phi F_j=\mathbf g\,\mathbb R[X]_{\le j-4}(\mathbf x)
                               \qquad(4\le j\le7).
 \tag{2}
\]

At each clock retain the earliest row with \(g_i\ne0\), if any. For any later row at the same clock with nonzero \(g_j\), subtract \((g_j/g_i)\) times this earlier row from it. Apply this operation to \(\Phi\) before choosing the section, and continue to use the symbols \(\Phi,\boldsymbol\lambda,\mathbf g\) for the transformed data. These lower triangular row operations preserve the kernel, the pivot coefficients, the support-before-pivot condition, and homogeneity in the clock. In particular they commute with \(D\) and carry every vector \(\mathbf g P(\mathbf x)\) to the new \(\mathbf g P(\mathbf x)\). Thus (2) is preserved, and the surviving nonzero head reads have distinct clocks. A row that still has nonzero \(g_i\) was not altered at all. Consequently all but at most \(\delta\) of these surviving head reads remain literal coordinate reads, with \(\lambda_i=1\). Every \(J\)-coordinate read already had \(g_i=0\), because \(\mathbf w_0\in F_4\subseteq F_7\), so these reads are also unaltered and have \(\lambda_i=1\).

Let \(P\) embed reduced coordinates into the original physical pivot coordinates, zero elsewhere. The square matrix \(\Phi P\) is lower triangular with nonzero diagonal. Define the causal section \(S=P(\Phi P)^{-1}\), so \(\Phi S=I\). The matrix \(T=\Phi A S\) is strictly lower triangular: \(\Phi A P\) is strictly lower triangular, since a row supported through its pivot cannot read the \(A\)-advance of a column at or after that pivot, and multiplication by \((\Phi P)^{-1}\) on the right is lower triangular. For any original column \(\mathbf v\),
\[
 T\Phi\mathbf v=\Phi A\mathbf v-\Phi A(\mathbf v-S\Phi\mathbf v),
 \qquad
 \Phi A(\mathbf v-S\Phi\mathbf v)\in \Phi F_5 .
 \tag{3}
\]
This only invokes \(AK\subseteq F_5\); it does not assume \(AK\subseteq K\) or construct an order-sixteen reduced tableau.

In particular (2)–(3) give that \(T\) advances \(\mathbf g P(\mathbf x)\) into \(\mathbf g\) times a polynomial of degree at most \(\deg P+1\) when \(\deg P=0,1,2\). For the genuine scalar column \(\mathbf c^{\odot m}\), the [paid ordinary forward primitive](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) gives \(A\mathbf c^{\odot m}-\mathbf c^{\odot(m+1)}/(m+1)\in F_{m+1}\). Since \(\Phi\mathbf c^{\odot m}=\boldsymbol\lambda\odot\mathbf x^{\odot m}\), (3) implies
\[
 T(\boldsymbol\lambda\odot\mathbf x^{\odot m})
 =\frac{\boldsymbol\lambda\odot\mathbf x^{\odot(m+1)}}{m+1}
   +\mathbf g\odot\pi_m(\mathbf x),\qquad
 \deg\pi_m\le
 \begin{cases}1,&1\le m\le4,\\2,&m=5.\end{cases}
 \tag{4}
\]
For \(m\le4\) both pure corrections project into \(\Phi F_5\); for \(m=5\) the scalar primitive error is in \(F_6\). This is why neither the triangular row operations nor the quotient correction raise a clock degree beyond the stated budget.

## 3. The earliest nonzero scalar clean read requires four distinct head clocks

Among the ordered reduced reads, choose the first with \(g_i=0\) and \(\lambda_i x_i\ne0\). This exists because an original \(J\)-site with \(c_i\ne0\) retains its literal read, \(g_i=0,\lambda_i=1\). At that clean read, the \(m=1\) identity (4) has nonzero right side \(\lambda_i x_i^2/2\). Every earlier clean read has zero input \(\lambda_j x_j\) by definition. At the same receiver \(T\) annihilates \(\mathbf g,D\mathbf g,D^2\mathbf g\), by the proved degree-advance statement. If it had at most three earlier nonzero head reads, their distinct numerical clocks and nonzero \(g_j\) would give a Vandermonde system forcing the receiver's coefficients there to vanish. That contradicts the nonzero scalar output. Thus there are at least four earlier head reads at **distinct** clocks.

Take the first four such physical-pivot head reads in their order. Their top-left induced block is strict; earlier clean input values in (4) are zero for every \(m\ge1\), so they make no discarded scalar contribution, and the head input is zero at all clean reads. Scale the head block by its nonzero \(g_i\), as in the [clean moving Hermite proof](../erk16-invisible-clean-moving-hermite/README.md). It carries sampled polynomials of degrees zero, one, two into degrees at most one, two, three respectively, and takes the scalar samples \(x_i^m\lambda_i/g_i\) into \(x_i^{m+1}\lambda_i/((m+1)g_i)\) plus the single polynomial \(\pi_m\) of (4). Among these four distinct heads at least one of \(k_i=\lambda_i x_i^2/g_i\) is nonzero: at most \(\delta\le2\) head reads are not literal (\(\lambda_i\) might vanish there), and at most one of the four distinct clocks is zero.

## 4. The four-head Hermite obstruction allows zero scalar masses

Here are the exact changes needed to the clean argument. Let \(\Lambda_n(X)=\prod_{i=1}^n(X-x_i)\) for \(n=3,4\). As in the clean argument, strictness and the stated clock-degree bounds mean that advancing the Newton polynomial \(\prod_{j=1}^{\ell}(X-x_j)\), \(\ell\le2\), multiplies its one-step extension by a scalar \(\tau_\ell\). Hence the top \(n\)-point Newton coefficient of an advance is \(t_n=\tau_{n-2}\) times the top \((n-1)\)-point coefficient of its input. Apply this to \(x_i^m\lambda_i/g_i\) in (4) for \(m=1,\ldots,n+1\); the \(\pi_m\) terms drop out. This gives
\[
 \mathcal L_n(H)=
 \sum_{i=1}^n
 \frac{\lambda_i\,[x_i^2H(x_i)-t_n(x_i-x_n)(X^2H)'(x_i)]}
 {g_i\Lambda_n'(x_i)}
          =0\qquad(\deg H\le n).
 \tag{5}
\]
If \(k_i=0\), that site's entire term vanishes, including in the case \(x_i=0\). If the first three \(k_i\) are all zero then \(k_4\ne0\), and \(\mathcal L_4\) has just its nonzero last value term, impossible. Thus at least one of the first three \(k_i\) is nonzero. Both \(t_3,t_4\) are nonzero: if either were zero, ordinary point interpolation at its \(n\) sites would contradict the nonzero value coefficient. If any of the first three \(k_i\) were zero, at most four Hermite coordinates of \(\mathcal L_3\) would remain; they are independently interpolated by degree-three polynomials. At least one coefficient is nonzero (the derivative at a surviving earlier site, or the value at the last), again impossible. Hence \(k_1,k_2,k_3\ne0\), in particular \(x_1,x_2,x_3\ne0\).

The elementary partial-fraction description from the clean proof applies to (5). There is a polynomial \(H_n\) of degree at most \(n-3\), giving the functional by the coefficients of the simple poles of \(H H_n/[\Lambda_{n-1}^2(X-x_n)]\). Comparing derivative coefficients at the double nodes and value coefficients at the last node yields
\[
 H_n(x_i)=-t_n k_i\Lambda_n'(x_i)\quad(i<n),
 \qquad
 H_n(x_n)=k_n\Lambda_n'(x_n).
 \tag{6}
\]
Thus \(H_3\) is a nonzero constant, and comparing (6) at \(i=1,2\) shows that \(H_4(X)=(t_4/t_3)H_3(X-x_4)\); an affine polynomial is determined at two distinct points. Evaluating at \(x_4\) gives \(k_4=0\). Evaluating at \(x_3\), which is simple for \(n=3\) but double for \(n=4\), gives \(1/t_3=-1\).

With \(k_4=0\), \(\mathcal L_4\) has support only on the first three double nodes. Its annihilator of degree-four polynomials is represented by a nonzero constant numerator over \(\Lambda_3^2\) (six independent Hermite coordinates and five test dimensions). From the ratio of value and derivative coefficients at \(x_i\), (5) now gives
\[
 \frac{\Lambda_3''(x_i)}{\Lambda_3'(x_i)}+\frac2{x_i}
                  =\frac{1}{t_4(x_i-x_4)} \qquad(i=1,2,3).
 \tag{7}
\]
For \(\mathcal L_3\) the constant numerator is over \(\Lambda_2^2(X-x_3)\). At its double nodes the value-to-derivative ratio is the negative logarithmic derivative of that denominator after removing the double factor at \(x_i\). This equals \(-\Lambda_3''(x_i)/\Lambda_3'(x_i)+1/(x_i-x_3)\). Comparing with (5) gives
\[
 \frac{\Lambda_3''(x_i)}{\Lambda_3'(x_i)}+\frac2{x_i}
                  =\frac{1+1/t_3}{x_i-x_3}=0\qquad(i=1,2).
 \tag{8}
\]
This contradicts (7), since \(t_4\ne0\) and \(x_i\ne x_4\). The handling of \(k_4=0\) did not require \(x_4=0\) or that a nonzero physical scalar mass survives at all four heads.

Equations (7)–(8) contradict the four forced earlier reads. This closes the two rank-two deficits in the stated fourteen-seed chart. The abstract obstruction uses characteristic-zero scalar algebra; the roster of original physical cases, actual flags and clean reads is used only where cited.
