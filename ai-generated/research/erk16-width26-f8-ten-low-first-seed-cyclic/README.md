# The one- and two-label first seeds at the rank-ten width-26 midpoint

Let an original real strictly explicit 26-stage Runge–Kutta tableau have ordinary rooted order sixteen and \(f_8=\dim F_8=10\), with rooted grade equal to tree size minus one. Let \(E_j,F_j\) be the full and pure spaces, \(\mathbf y=\mathbf1-A\mathbf1\), \(Y=\operatorname{diag}(\mathbf y)\), \(N=A^\mathsf T\), and
\[
    \mathbf r_i\coloneqq (i+1)N(Y^i\mathbf b)-Y^{i+1}\mathbf b,
       \qquad \mathbf s\coloneqq\mathbf r_0,\qquad
       \mathbf d\coloneqq\mathbf r_1 .
\]
Suppose \(\mathbf s\ne0\) on either one or two numerical labels. The conclusions are:

* The largest clock-invariant subspace of \(L_2\), the original monomial reverse flag, has rank one in the one-label case and rank two in the two-label case. The completed clock hull of \(L_6\) has rank at least nine.
* With one label there are at most four physical first-seed sites. If \(N\mathbf s=0\), there must be exactly four with genuinely nonuniform \(E_7\) trace and \((f_6,f_7,f_8)=(6,8,10)\). If \(N\mathbf s\ne0\), the actual positive-degree shift below produces a quadratic seed with at least eight numerical labels, without assuming the shifted method has full order sixteen.
* With two labels \(F_6\) is uniform on both actual first-seed fibres. If \(F_6\) is noninvariant, there are at most eight physical first-seed sites. If \(F_6\) is invariant, there are at most ten, divided equally between the two fibres, and \((f_6,f_7,f_8)=(6,9,10)\).

The conclusions do not assume the original terminal is at clock one. They constrain, but do not exclude, the low-label cases.

## 1. Actual clock spans and a completed-band rank debit

The [midpoint first-seed ranks](../erk16-width26-f8-ten-first-seed/README.md#1-actual-reverse-ranks-and-the-forbidden-intermediate-label-counts) give \(\dim L_i=i+1\) for \(0\le i\le6\), \(L_6=E_8^\perp\), \(\dim E_8=19\), and \(\dim(E_9/E_8)\le1\). The actual two-seed flags also equal \(L_i\) over these indices: inclusion, the native strict growth starting from the same nonzero seed, and the exact upper ranks give equality. The map from \(L_6\) by \(N\) to the quotient by \(L_6\) has rank at most one by duality with \(A:E_8\to E_9\).

Any clock-invariant row space \(H\) of rank seven or eight containing \(L_6\), and annihilating the constant, is impossible. Take the actual reverse target \(Z=H+NH+\mathbb R\mathbf r_7\). It contains the required primitive discrepancies through input degree seven, because \(\mathbf r_0,\ldots,\mathbf r_6\in L_6\). Its gain over \(H\) is at most \(1+(\dim H-7)+1\le3\): use the dual cap on \(NL_6\), then the extra domain dimensions and the single new primitive. The [paid outgoing order gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean) gives at least four. Its reflected failure criterion applies because \(H\) is invariant and kills the constant, so all its rows sum to zero separately on each numerical block, and the actual scalar quadrature requires at least eight distinct nonzero weight pools, at most one at reflected clock zero.

In particular \(L_6\) is noninvariant. The actual flags \(L_i\) for \(2\le i\le5\) are noninvariant as well: the outgoing Hermite gain of at least two would contradict their one-dimensional step. Hence \(L_{i+1}=L_i+Y L_i\) for \(2\le i\le5\). The same rank-three to rank-four window shows the largest \(Y\)-invariant subspace \(U\) of \(L_2\) has rank \(k\le2\), since an invariant rank-three room would gain two. It contains each separately supported physical first-seed row; these are in \(L_1\) by one clock mark when two labels occur. The [one-mark filtration](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md#2-a-single-cyclic-span-with-a-bounded-invariant-part) applies to \(L_2\), giving a column \(\mathbf h\) in the actual reverse space with
\[
           L_j=U+\mathbf h\,\mathbb R[X]_{\le j-k}(\mathbf y)
                                   \qquad (2\le j\le6).
\]
Indeed the descending spaces of vectors whose first \(a\) marks stay in \(L_2\) lose at most one dimension at every step, since each \(Y\)-induced map of consecutive quotients is injective into the previous quotient. A vector in the last noninvariant layer gives a cyclic basis modulo the invariant part. The true later rank-one steps propagate this basis.

Let \(q_h\) be the number of numerical clock components of the class of \(\mathbf h\) modulo \(U\); the full class clock hull has rank \(q_h\) by interpolation. The completed invariant room \(U+\mathbf h\,\mathbb R[X]_{\le q_h-1}(\mathbf y)\) has rank \(q_h+k\ge7\). If that rank were seven or eight, all its generating rows would kill the constant: it is contained in \(L_6+Y L_6\) (the next mark if needed), which kills the constant by the actual order payments. The preceding invariant-target contradiction therefore gives \(q_h+k\ge9\).

The full high-grade ranks are exact even with low seed label count. If \(E_{i+1}=E_i\) for \(8\le i\le13\), its annihilator is invariant under both \(Y,N\). It contains the actual quadratic seed \(\mathbf d\) since \(i+3\le16\). The [causal invariant-seed lemma](../../lean/RKCert/ReviewedNative/CausalStage.lean) places \(Y\mathbf b\) in it, impossible since \(\sum y_i b_i=1/2\). Thus those six full-space advances are strict, and must all be one-dimensional because \(\mathbf s\ne0\) annihilates \(E_{14}\). Consequently
\[
        E_i^\perp=L_{14-i}\qquad(8\le i\le14).
\]
Using the actual noninvariant flags \(L_2,\ldots,L_6\) gives the full clock mark equality \(E_{i+1}=E_i+C E_i\) for \(8\le i\le12\), where \(C=I-Y\). We do not assert \(E_{15}\) is full.

There is also a useful paid special case if the completed invariant room has rank exactly nine. Set \(H'=L_6+YL_6\), of rank eight. Equality in the Hermite comparison on the full rank-nine room forces its target to gain four precisely, with one dimension from \(NL_6\), one from each of the next two domain dimensions, and one from \(\mathbf r_7\). Hence the actual spaces \(H'+NL_6+\mathbb R\mathbf r_7\) and \(H+NH'+\mathbb R\mathbf r_7\) have ranks ten and twelve, respectively. They annihilate \(E_7,E_6\), by the actual clock and unary budgets: \(H'\subset E_7^\perp\), \(H=H'+YH'\subset E_6^\perp\). Thus \(f_7\le8,f_6\le7\). At original terminal clock one all these rows vanish at the actual terminal. The true terminal weight is live (otherwise delete the last row and use the [width-25 exclusion](../erk16-real-stage-floor26/README.md)), and its axis is outside \(E_7,E_6\) by the [endpoint theorem](../../lean/RKCert/ReviewedNative/EndpointCauchy.lean), so the terminal-zero caps improve to \(f_7\le7,f_6\le6\).

## 2. Invariant rank two is impossible with one first-seed label

Suppose the single reflected label of \(\mathbf s\) is \(a\). If \(\dim U=2\), then \(L_1=U\): any nonzero cyclic component of a vector in \(L_1\) would have mark outside \(L_2=U+\mathbb R\mathbf h\), by the independence of \(\mathbf h,Y\mathbf h\) modulo \(U\).

First let \(N\mathbf s=0\). Delete the latest physical site of the single first-seed fibre, with restriction \(\Pi\), and let \(R\) reconstruct its value using \(\mathbf s^\mathsf T v=0\) from the remaining earlier sites. This same-clock reconstruction commutes with \(Y\) and preserves constants because \(\sum s_i=0\). The strictly causal retained matrix \(A_*=\Pi AR\) and weight \(\mathbf b_*=R^\mathsf T\mathbf b\) have ordinary order at least fifteen: \(R\Pi\) fixes \(E_{14}\) and induction on the rooted stages preserves all needed restrictions and output weights to that order. Because \(N\mathbf s=0\), \(A\) preserves \(\operatorname{im}R\), so \(A R=R A_*\). Thus transpose and clock operations descend exactly, with \(\mathbf s_*=0\), \(\mathbf d_*=R^\mathsf T\mathbf d\). The monomial and two-seed flags descend by the same recursion, each losing the kernel \(\mathbb R\mathbf s\), with exact ranks \(j\) through six. Their first positive line is \(R^\mathsf T U\), hence clock-invariant. The next two flags are noninvariant, because invariance in a quotient would imply invariance of its full inverse image \(L_2\) or \(L_3\). Therefore this actual quadratic seed has one numerical label and exactly the low ranks and two clock escapes used in the [paid single quadratic label argument](../erk16-paid-physical-weak-ingress/README.md#2-a-fully-paid-exclusion-of-one-quadratic-seed-site). That stopped calculation only needs these low ranks, the true strict reverse chronology, and scalar moments through ordinary size eight. All are supplied by this order-fifteen quotient. No order-sixteen claim about it is needed.

Now let \(\mathbf g=N\mathbf s\ne0\). Nilpotence shows \(\mathbf s,\mathbf g\) independent, so \(L_1\) is their span, and \(\mathbf d=\mu\mathbf s+\beta\mathbf g\). Let \(i_0\) be the latest physical first-seed site, the first in reversed chronology. It has \(b_{i_0}\ne0\): otherwise the same-clock reconstruction above, using only \(\mathbf s\in E_{14}^\perp\), preserves the retained rooted stage values through size sixteen and needs no deleted output value because its weight is zero. This would give a forbidden real 25-stage order-sixteen formula. The reconstruction does not assert it fixes all of \(E_{15}\).

No nonzero \(Y\mathbf b\) entry can precede \(i_0\) in reverse order: at its first entry strictness would give nonzero \(\mathbf d\), but both \(\mathbf s,\mathbf g\) would vanish there. If \(a=0\), evaluating \(\mathbf d\) at \(i_0\) gives \(\mu=0\); put \(\lambda=0\). If \(a\ne0\), \(i_0\) is the first nonzero \(Y\mathbf b\) row and \(\mu s_{i_0}=-a^2 b_{i_0}\); put \(\lambda=\mu/a^2=-b_{i_0}/s_{i_0}\). With either choice,
\[
       \mathbf b^\sharp=\mathbf b+\lambda\mathbf s,\qquad
       \mathbf d^\sharp=2N(Y\mathbf b^\sharp)-Y^2\mathbf b^\sharp
                       =(\beta+2a\lambda)\mathbf g .
\]
The scalar moments of \(\mathbf b^\sharp\) are unchanged, and \(Y\mathbf b^\sharp\) vanishes through \(i_0\) in reversed chronology. The displayed multiple is nonzero: at the first nonzero \(Y\mathbf b^\sharp\) the quadratic expression is nonzero by strictness, and such an entry exists by the unchanged reflected first moment.

Generate \(Q_j\) from the actual shifted positive-degree monomial credits and \(N,Y\) (the same flag recursion but starting at \(Q_0=0\) and omitting the zero-degree credit). Then
\[
                    L_j=\mathbb R\mathbf s\oplus Q_j
                                          \qquad (0\le j\le6).
\]
Every positive shifted credit vanishes through \(i_0\), and its successors still do, so the sum is direct. Its equality follows from \(Y\mathbf s=a\mathbf s\), \(N\mathbf s\in Q_1\), and
\(\mathbf r_i^\sharp-\mathbf r_i=\lambda a^i((i+1)\mathbf g-a\mathbf s)\) for \(i\ge1\). The original two-seed flag gives the same split with the subflag generated from just \(\mathbf d^\sharp,N,Y\), since the original first two credits together with \(N\mathbf s\) span \(\mathbf s,\mathbf g\). Equality of the original flag ranks therefore gives equality of these two positive subflags, with rank \(j\).

If \(\dim U=2\), \(L_1\) is invariant, so \(Y\mathbf g\in\operatorname{span}(\mathbf s,\mathbf g)\). Evaluation at \(i_0\) forces its \(\mathbf s\)-coefficient zero. Thus the true shifted \(\mathbf d^\sharp\) has one numerical clock. The positive flags \(Q_2,Q_3\) are noninvariant since their sum with the invariant \(\mathbf s\)-line is the respective \(L_j\). The same [paid single quadratic label calculation](../erk16-paid-physical-weak-ingress/README.md#2-a-fully-paid-exclusion-of-one-quadratic-seed-site) applies: it uses only these positive-degree ranks and actual monomial credits and the unchanged scalar moments, not a vanishing shifted first seed. This is a contradiction.

Consequently \(\dim U=1\) in the one-label case. In the nonstationary case above, the class of \(\mathbf g\) generates the entire cycle: \(\mathbf g\in L_1\), \(Y\mathbf g\in L_2=U+\mathbf h\,\mathbb R[X]_{\le1}\), and independence of the first three marks modulo \(U\) forces the coefficient of \(\mathbf h\) for \(\mathbf g\) to be constant and nonzero. Hence \(\mathbf d^\sharp\) has at least \(q_h\ge8\) distinct actual clocks. This does not claim the shifted method has ordinary order sixteen.

## 3. One clock: physical bank size and the stationary exception

Let \(S\) be the actual nonzero first-seed set when there is one clock. With \(U=\mathbb R\mathbf s\), the cyclic component has at least eight quotient labels, at least seven outside that clock. Thus every original \(E_8^\perp=L_6\) row supported on \(S\) is in \(\mathbb R\mathbf s\) (its degree-at-most-five cyclic coefficient must vanish outside the clock). In particular \(E_8|_S\) has rank \(|S|-1\). Also \(\mathbf s\odot F_6\subset L_6\) by the budget \(2+6+8=16\), with support in \(S\), so \(E_6|_S\) is uniform by division on the actual nonzero seed entries.

We use true forward gains for invariant pure rooms: a \(C\)-invariant subspace of \(F_j\) kills the ordinary weight separately on each clock, hence cannot match constants on any of the at least seven nonzero clocks with nonzero pooled weight; the [paid primitive law and gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) supplies gain three at grade six and gain four at grade seven. In particular \(F_7\) cannot be invariant since \(f_7+4>10\). If \(F_6\) is invariant it gives \(f_7\ge9\), then \(f_7=9\) and \(F_8=F_7+C F_7\). On the single clock the trace does not advance from \(E_7\) to \(E_8\). The actual \(E_7\) trace is totally isotropic for the nondegenerate diagonal form of the nonzero \(s_i\), since \(E_7\odot E_7\subset E_{14}\) and \(\mathbf s\) annihilates \(E_{14}\). Thus \(|S|-1\le\lfloor |S|/2\rfloor\), so \(|S|\le2\).

If \(F_6\) and \(F_7\) are both noninvariant, their true first clock marks each gain at least one pure dimension but no new trace dimension on the one clock. Therefore
\[
         |S|-1 \le 1+(f_7-f_6-1)+(f_8-f_7-1)\le3 .
\]
This gives \(|S|\le4\) in all cases. For \(|S|\le3\), total isotropy of \(E_7|_S\) forces it to be uniform, since it contains the constant and has dimension at most one.

If the \(E_7\) trace is uniform and \(N\mathbf s=0\), then \(\mathbf s\) annihilates \(E_{15}\). To see this, every elementary stage factor in a rooted tree is the unary advance of a child, of grade equal to that child's size. In a tree through size sixteen, all child factors of grade at most seven are uniform on \(S\) and at most one factor has grade at least eight. A product of uniform factors is killed by the zero seed pool; if one large factor occurs, its \(\mathbf s\)-pairing is zero by \(N\mathbf s=0\). Thus the same-clock reconstruction now fixes \(E_{15}\), and the true 25-stage crop preserves ordinary order sixteen, impossible. Therefore stationarity can survive only with \(|S|=4\), nonuniform \(E_7\) trace. Then the trace ranks at grades six, seven, eight are \(1,2,3\). On a single clock neither new trace dimension comes from the clock advance, and each forward step also needs a true clock dimension. Thus \(f_7-f_6\ge2,\ f_8-f_7\ge2\), giving \((f_6,f_7,f_8)=(6,8,10)\). In particular the rank-nine completed-room case of Section 1 with actual terminal clock one is nonstationary.

## 4. Two clocks: forced uniform sixth-grade trace and the physical count

Let \(S_a,S_b\) be the separate actual physical first-seed sets, \(S=S_a\cup S_b\), and \(\mathbf s_a,\mathbf s_b\) the separately supported seed rows. Put label \(a\) first if its latest physical site occurs before that of \(b\). Their span is \(U=L_1\), each separately sums to zero by constant and linear signed moments, and each fibre has at least two sites. In the cyclic formula one may take
\[
       \mathbf h=N\mathbf s_a,\qquad
       N\mathbf s_b=-\mathbf h+\kappa\mathbf s_a .
\]
In fact \(N\mathbf s\in U\), and \(N\mathbf s_a,N\mathbf s_b\in L_2\) have opposite quotient coefficients. If these were both zero then \(U\) would contain both first credits \(\mathbf s,\mathbf d\) and be invariant under both operations, contrary to growth of the true two-seed flag. Strictness supports \(N\mathbf s_a\) before the first finishing physical site. Also \(N\mathbf s\) vanishes at the second finishing site because no first-seed site is later, so its invariant coefficient there is zero, giving the displayed second formula.

Since \(q_h\ge7\), at least five quotient clock components of \(\mathbf h\) are outside the two actual seed labels. Every genuine \(\mathbf s\odot F_6\) row lies in \(L_6=U+\mathbf h\,\mathbb R[X]_{\le4}\) and is supported on \(S\). The cyclic polynomial vanishes at those five outside clocks and is zero. Hence the \(F_6\) trace, and so the \(E_6\) trace, is uniform separately on each of the two physical seed fibres.

The trace of \(E_{13}\) on \(S\) has rank \(|S|-2\): its annihilator is exactly \(U\), supported on \(S\), and the trace is the direct sum of the two signed hyperplanes on the separate fibres. It is the clock hull of the \(E_8\) trace by Section 1. If \(F_6\) is noninvariant, both true clock advances into \(F_7,F_8\) gain at least one dimension. At most \((f_8-f_6)-2\le2\) further nonclock directions are available between grades six and eight. On \(S\) a vector contributes at most two dimensions to its clock hull because there are only two labels. Hence the uniform rank two and those further directions give \(|S|-2\le2+4=6\), so \(|S|\le8\). Equality requires \(f_6=6\).

If \(F_6\) is invariant, the genuine gain as in Section 3 forces \(f_6=6,f_7=9\); then \(F_8=F_7+C F_7\). Thus the \(E_7\) trace has full projection onto both signed hyperplanes: its clock hull is already the \(E_{13}\) trace. For a fibre \(S_m\) let \(V_m\) be the signed hyperplane modulo the constant line. The form induced by \(\operatorname{diag}(s_i:i\in S_m)\) on \(V_m\) is nondegenerate, since the signed hyperplane is the orthogonal complement of the constant and its own radical is exactly that line. The actual \(E_7\) trace modulo its two uniform lines is totally isotropic in \(V_a\oplus V_b\) for the sum of these two forms (the same original order-fourteen product test as in Section 3). It projects onto both \(V_a,V_b\), as just shown. Each projection is also injective: a pure component in one factor orthogonal to the whole trace is orthogonal to that entire factor by surjectivity, hence zero. Thus \(|S_a|-2=|S_b|-2\) equals the dimension of the varying trace. At most \(f_7-f_6=3\) varying directions were added to the uniform sixth trace. Hence the two physical fibre sizes are equal and at most five each, as claimed.

All statements are on the original tableau except the explicitly scoped crop or weight-shift comparisons. No end-to-end Lean theorem or stage-count improvement is asserted.
