# A single localized grade-eight direction excludes forward invariant rank two

Let a real strictly explicit 25-stage tableau have ordinary rooted order sixteen. In the original chart with \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and one to three numerical labels on the nonzero quadratic reverse seed, the maximal clock-invariant part \(V\) of \(F_5\) cannot have rank two. Together with the [exclusion of forward ranks zero and one](../erk16-low-label-forward-rank-two-forced/README.md), this excludes the entire one-to-three-label chart. No assumptions on individual output weights, the weighted quadratic defect, or matching of forward and reflected invariant ranks are made.

Use the [actual forward one-drop chain](../erk16-low-seed-silent-axis-saturation/README.md#1-two-actual-one-rank-chains-and-the-weighted-trace) and the [actual reflected cyclic chain](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md). Write \(C=\operatorname{diag}(\mathbf c)\), \(Y=I-C\), \(k=\dim U\) for the reflected invariant part of \(L_4\), and assume \(\dim V=2\). In particular \(1\le k\le3\). For the first-line cyclic generator \(\mathbf w\) we have
\[
 W_m\coloneqq V+\mathbf w\mathbb R[X]_{\le m-3}(\mathbf c)
       \subseteq F_m,\qquad \dim W_m=m\quad(5\le m\le10),
\]
with equality at \(m=5,6,7\). The quotient \(W_{10}/V\) has at least eight distinct nonzero *clock components* of its cyclic generator (the numerical clocks themselves may be zero). Throughout, a component at one clock is the actual projection to all physical coordinates at that clock, not a pooled weight.

## 1. A grade-three cyclic generator or a clean terminal

Paid pure growth gives \(f_3\ge2\), as recalled in the [original pure rank census](../erk16-width25-eighth-nine-uniform-zero-pool-rank-census/README.md). If \(F_3\subseteq V\), it follows that \(F_3=V\). The [five-head Hermite proof](../erk16-low-label-forward-three-invariant-hermite/README.md#2-what-two-consecutive-hermite-tests-force) applies once it has one actual nonzero clean read. The backward census gives \(c_t=1,\ b_t\ne0,\ \mathbf e_t\in E_8\) at the original literal terminal \(t\). Every \(\mathbf z\in F_7\) satisfies
\[
               0=\mathbf b^{\mathsf T}(\mathbf e_t\odot\mathbf z)
                 =b_t z_t
\]
by the paid product budget \(8+7+1=16\). Thus every pure \(F_7\) column vanishes at \(t\), including \(V\) and the true generator in \(F_4\). The terminal is an unchanged individual coordinate in the causal quotient, with \(\lambda_t=1,\ g_t=0\) and clock \(1\). This supplies exactly the clean read used by that proof. The invariant-block construction and all of its top Newton tests use only the true forward ranks, \(F_3=V\) and the number of cyclic labels, and no other weighted condition. Consequently it excludes \(F_3=V\) here for every \(k\).

If \(F_3\not\subseteq V\), the first line of \(F_5/V\) has an actual grade-three representative: for a nonzero class of \(\mathbf z\in F_3\), the class of \(C^2\mathbf z\in F_5\) has degree at most two. Comparison on at least eight distinct cyclic clocks makes its polynomial exactly \(X^2\) times the polynomial for \(\mathbf z\). The latter is therefore constant. Use this actual \(\mathbf w\in F_3\), without replacing it by arbitrary coordinate normalizations.

## 2. At least two nonzero original clean clocks exist outside the support clocks of \(V\)

The original product budget gives \(\mathbf b\odot F_5\subseteq L_4=E_{10}^\perp\), and \(L_4=U+\mathbf h\mathbb R[Y]_{\le4-k}(\mathbf y)\). Both \(\mathbf b\odot\mathbf w\) and its second \(C\)-mark belong there, because \(C^2\mathbf w\in F_5\). Their fit polynomials modulo \(U\) have degree at most \(4-k\). The comparison saying that the latter is \(X^2\) times the former is exact: the difference of degree at most \(6-k\) vanishes on at least \(10-k\) distinct nonzero quotient components. Thus the fit for \(\mathbf b\odot\mathbf w\) has degree at most \(2-k\) (zero fitting polynomial when this bound is negative). Since \(C^i\mathbf h\in L_4\) for \(0\le i\le4-k\), its scalar moments are zero through degree \(14-k\). The invariant \(U\subset L_4\) annihilates every scalar polynomial: for \(\mathbf u\in U\), every \(C^j\mathbf u\) is in \(U\) and annihilates the constant. It follows that \(\mathbf b\odot\mathbf w\) has scalar moments zero through degree **twelve**, also when its weighted head is active.

The genuine square \(\mathbf w^{\odot2}\in F_6\) has quotient polynomial \(P\), \(\deg P\le3\), multiplying \(\mathbf w\). Outside the at-most-two numerical support clocks of \(V\), every individual nonzero \(w_i\) equals \(P(c_i)\). There are such heads (by the cyclic label count), so \(P\ne0\). Let \(\mathcal B\) contain those at-most-two support clocks and the clocks outside them at which an individually live site has \(w_i=0\). If \(|\mathcal B|\le4\), using its monic hull \(Z\) gives
\[
  0=\mathbf b^{\mathsf T}
          [\,\mathbf w\odot P(\mathbf c)\odot Z(\mathbf c)^{\odot2}\,]
    =\mathbf b^{\mathsf T}[\,P(\mathbf c)^{\odot2}
                                     \odot Z(\mathbf c)^{\odot2}\,]
    =\int_0^1 P^2 Z^2>0 .
\]
The first equality uses the weighted \(\mathbf w\)-moments (degree at most eleven); the second uses the real individual head equality off the hull at each live site; the third uses ordinary scalar degree at most fourteen. Hence there are at least three distinct individually live pure-clean clocks outside the support clocks of \(V\), of which at least two are nonzero.

## 3. Multiplication by the generator can fail at only one numerical clock

If an actual vector \(\mathbf v\in W_8\) has support on at most two numerical clocks, then \(\mathbf v\in V\). Indeed \(\mathbf v\bmod V\) has a cyclic polynomial of degree at most five, and it vanishes at at least six of the eight cyclic labels. Thus the polynomial is zero.

For each \(\mathbf v\in V\) supported on a single clock \(x\), the genuine product \(\mathbf v\odot\mathbf w\) is supported only there and belongs to \(F_8\), with its actual budget \(5+3=8\). If it is not in \(V\) then it is not in \(W_8\), so it spans \(F_8/W_8\), of dimension one. There cannot be such failures at two different clocks: a nonzero linear combination of their two representatives would lie in \(W_8\), hence \(V\) by its support, and projecting \(V\) to each clock would put each nonzero summand in \(V\). Therefore either multiplication by \(\mathbf w\) preserves \(V\) at every clock, or the only possible failure is at one clock \(\xi\) of \(V\). In the latter case
\[
                   F_8=W_8+\mathbb R \mathbf r
                   \quad\text{for an actual }\mathbf r
                       \text{ supported only at }\xi .
\]
At every other clock the actual invariant subspace is preserved by this multiplication. This is a statement about the original \(F_8\), not an assumption that a separate ambient coordinate algebra contains it.

## 4. The two clean scalar stops

Use a causal quotient \(\Phi\) with kernel \(V\). Away from \(\xi\) (or at every clock if there is no failure), \(V\) is invariant under both diagonal clock and diagonal weight-vector multiplication by \(\mathbf w\). It therefore decomposes over the joint eigenspaces, i.e. blocks of equal numerical \(c_i\) and \(w_i\). At the exceptional clock impose only homogeneity for the clock. On each block use covectors annihilating \(V\)'s restriction in echelon form with distinct rightmost pivots. Choose all reads outside the physical support of \(V\) to remain individual, which is possible by splitting off those zero coordinates before echelonization. Sorting by physical pivots and putting all nonpivot coordinates to zero gives a causal section, by forward solving. Then \(T=\Phi A S\) is strictly causal and all corrections come from \(\Phi AV\subseteq\Phi F_6\).

Set \(\mathbf g=\Phi\mathbf w,\ \boldsymbol\lambda=\Phi\mathbf1\), and let \(\mathbf x\) be the reduced clocks. Call a read clean if \(g_i=0\). Off the exceptional clock, any head read \(g_i\ne0\) satisfies \(g_i=P(x_i)\lambda_i\): a block of original \(\mathbf w\)-value \(z_i\) gives \(g_i=\lambda_i z_i\) and reads \(\mathbf w^{\odot2}\) as \(\lambda_i z_i^2\); the original square identity in the quotient says that the latter equals \(P(x_i)g_i\). Division by the nonzero \(g_i\) yields \(z_i=P(x_i)\). An original clean coordinate at a clock outside the support clocks of \(V\) is unchanged and has \(\lambda_i=1\).

If there is no exceptional clock, use the [two clean cubic stops](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#3-the-first-two-distinct-nonzero-clean-clocks-contradict-4) on the polynomial \(P\) and the actual grade-three column \(\mathbf w\). At every clean read the discrepancies and the corrected pure advances through grade seven vanish because \(F_7=W_7\). Section 2 supplies the two required nonzero clean clocks.

In the exceptional case, put \(Q(X)=(X-\xi)P(X)\) and use the actual pure input \((C-\xi I)\mathbf w\). At all reads at \(\xi\), both its quotient input and the reduced scalar input \(\boldsymbol\lambda\odot Q(\mathbf x)\) vanish. At every nonexceptional head these inputs agree by the preceding paragraph. At every nonexceptional clean read the pure input is zero, and such a read kills **all of \(F_8\)**: it kills \(W_8\) because \(g_i=0\), and the new column because the read is clock homogeneous away from its support \(\xi\).

For \(s=0,1,2,3\), the scalar primitive with input \(X^sQ(X)\) has discrepancy of actual grade at most eight, and \(A C^s(C-\xi I)\mathbf w\) has grade at most \(3+s+1+1\le8\). Therefore at the nonexceptional clean reads, the exact scalar primitive comes only from earlier nonexceptional clean scalar inputs; all other contributions cancel between the two inputs, and the section corrections also vanish. Sign and relative numerical order of clocks are irrelevant. Let \(a\) be the first nonzero nonexceptional clean clock with \(\lambda\ne0\), and \(b\) the first subsequent such clock distinct from \(a\). Both exist by Section 2. On the row at \(a\), the masks \(X,X^2,X^3\) make every earlier eligible input zero; on the row at \(b\), the masks \(X(X-a),X^2(X-a)\) do so. Thus we obtain precisely the [real quartic clean-stop obstruction](../erk16-three-label-lobatto-thirteen-coordinates-excluded/README.md#1-a-real-quartic-clean-stop-obstruction), without any Lobatto lattice assumption: after scaling by \(a\), its final two-by-two determinant is
\[
      \frac{(b/a)^6(b/a-1)^6\bigl(15(b/a)^2-24(b/a)+10\bigr)}{35280}.
\]
It is nonzero since \(b/a\notin\{0,1\}\) and the last quadratic has negative discriminant. This contradicts \(Q\ne0\). The argument excludes forward invariant rank two.

This is an original-chart written exclusion. Its determinant check is the pinned exact rational replay; there is no native Lean formalization of the full proof in this packet.
