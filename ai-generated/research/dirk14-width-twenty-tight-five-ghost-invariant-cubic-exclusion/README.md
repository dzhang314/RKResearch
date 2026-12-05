# An invariant cubic is impossible in the tight nonterminal five-ghost geometry

**Theorem (real, scoped).** In the original real ordinary lower triangular order-fourteen 20-stage tight nonterminal chart \(e_6=14, b_s\ne0,c_s\ne1\), the remaining five-ghost geometry cannot have a clock-invariant \(F_3\). In particular this excludes the two-distinct-clock support case of the quadratic pure defect \(\mathbf g\), since then \(F_3=\mathbf g\mathcal P_1(C)\) is invariant. Together with the separate five-distinct-clock exclusion, the tight mesh can only have one quadratic support clock and a **noninvariant** cubic pure space. The latter case is not excluded here.

The key is to project the hypothetical invariant cubic *inside* the five true ghost axes, leaving exactly three ghost coordinates. The actual grade-four and grade-five bands force their complete polynomial basis; the exterior row taps into this three-coordinate space have a paid affine/quadratic factorization. This rules out early exterior origins, whereas the cubic error line requires one before the second proper ghost witness.

## 1. The true three-coordinate projected ghost space

Use original \(A,C=\operatorname{diag}(\mathbf c)\), actual numerical and pure spaces \(E_j,F_j\), grade equal to rooted tree size minus one. The [five-ghost reduction](../dirk14-width-twenty-tight-quadratic-five-ghost-reduction/README.md) gives the five literal coordinate axes \(K\) with \(b_i=d_i=0\) (\(d\) the original reflected quadratic covector), \(F_5\subset K\), the true \(f_2,f_3,f_4,f_5=1,2,3,4\), and \(K\subset F_6\). The [tight scalar mesh](../dirk14-width-twenty-tight-quadratic-five-ghost-mesh/README.md) gives the actual bands
\[
                   F_6=K+\mathbf w\mathcal P_1(C),\qquad
                   F_7=K+\mathbf w\mathcal P_2(C),
\]
with the head cleared on \(K\), and \(L_7(c_i)=w_i S(c_i)\) on exterior rows (physical rows outside \(K\)), \(\deg S\le2\). In particular at any actual exterior origin \(w_i\ne0\).

First \(F_4\) and \(F_5\) are themselves noninvariant. If \(F_4\) were invariant, causally project it by same-clock earliest pivots. For every scalar polynomial of degree at most four the projected primitive error would lie in the single line \(\pi F_5\): the original error is in \(F_5\), and the correction \( -\pi A Q P(\mathbf c)\) comes from \(AF_4\subset F_5\), with \(Q\) the projection onto the invariant subspace. If \(F_5\) were invariant, instead project it: the original degree-four error projects to zero, and the correction has rank at most one because it kills \(F_4\) (as \(AF_4\subset F_5\)). Both resulting degree-four error maps have rank at most one. The projected moments are exact since every removed part is pure. Thus choose the first two distinct nonzero base-live labels \(a,b\) in the actual retained chronology, where base-live means its projected constant vector is nonzero. Such labels exist by the positive scalar square test. If no base-live origin precedes the second witness, the polynomials \((x-a)(x-b)\mathcal P_1\) have zero input through both witnesses; if an origin does, use \(x(x-a)(x-b)\mathcal P_1\), still of degree at most four. Their two scalar primitive evaluation maps have nonzero determinants \(a^2b^2(a-b)^3/24\) and \(a^3b^3(a-b)^3/120\), respectively, up to orientation. A rank-one error cannot pass these tests. The [exact two-determinant proof](../dirk14-width-twenty-forward-invariant-fourth-exclusion/README.md) supplies these arithmetic and projection facts; this application uses only the actual adjacent dimensions and scalar grade budgets, not its original other rank window. Hence neither \(F_4\) nor \(F_5\) is invariant.

Now suppose \(F_3\) invariant, and causally project this actual rank-two pure space *within* \(K\). Let \(\pi,E,Q=I-E\pi\) be reduction, zero reinsertion and projection onto \(F_3\), \(X=\pi CE\) the retained diagonal, \(A'=\pi AE\), \(\mathbf v=\pi\mathbf1\). The retained ghost coordinate space \(K'=\pi K\) is exactly three physical coordinate slots (two earliest pivots removed inside \(K\)); all original exterior rows remain with \(v_i=1\). The reduction commutes with the clock and is causal, so \(A'\) is still lower triangular. The true weighted scalar functional \(\mathbf b^\mathsf T E\) preserves all exact scalar moments because \(Q P(\mathbf c)\in F_3\) is pure.

Write \(\pi F_4=\mathbb R\mathbf h\). The independence of \(\mathbf h,X\mathbf h\) follows from noninvariance of \(F_4\) and invariance of its removed subspace \(F_3\), so \(\pi F_5=\mathbf h\mathcal P_1(X)\). Noninvariance of \(F_5\) likewise makes \(X^2\mathbf h\) independent of that span. Therefore
\[
                           K'=\mathbf h\mathcal P_2(X).
\]
As \(K'\) has exactly three physical coordinate slots, the three retained ghost clocks are distinct and every \(\mathbf h\) entry there is nonzero. Otherwise the indicated Vandermonde basis could not span all three slots. This is true numerical support, not a condition on the projected scalar base, which can have zero ghost entries.

For all scalar inputs \(\deg P\le4\), the projected primitive discrepancy is \(\pi(AP(\mathbf c)-(JP)(\mathbf c))-\pi A QP(\mathbf c)\), where \(JP(x)=\int_0^xP(t)\,dt\). The first term is in \(\pi F_5\subset K'\) and the correction from \(AF_3\subset F_4\) is also in \(K'\). Thus every actual exterior row has exact projected scalar primitives through degree four. Through degree three the true projected error lies in the single line \(\mathbb R\mathbf h\). We will need this last genuinely rank-one error, not a rank-one assumption about the whole projected method.

## 2. The polynomial factorization of exterior ghost taps

Let \(\boldsymbol\ell\) be a nonzero covector on the three retained ghost slots annihilating \(\mathbf h\mathcal P_1(X)\). It has nonzero coefficient at every such slot by the distinct clock and nonzero head conditions, and \(\boldsymbol\ell,X\boldsymbol\ell\) are independent and span the annihilator of \(\mathbf h\) there.

At every retained exterior row, the actual \(A'\mathbf h\) is zero: lift \(\mathbf h\) from \(F_4\), subtract its \(Q\)-component from \(F_3\subset F_4\), and extend into \(F_5\subset K\). Thus its row restricted to the three ghost slots is \(\alpha_i\boldsymbol\ell+\beta_i X\boldsymbol\ell\). On the true retained ghost input \(X\mathbf h\in\pi F_5\), its exterior extension is in the actual \(\mathbf w\mathcal P_1(X)\) band, using a lift in \(F_5\) corrected by \(F_3\). Since \(\ell\cdot X\mathbf h=0\) and \(\ell\cdot X^2\mathbf h\ne0\), this gives \(\beta_i=w_i R(c_i)\) for one affine scalar polynomial \(R\). On the genuine \(K'\) input \(X^2\mathbf h\), the same argument with a lift in \(K\subset F_6\) yields a degree-at-most-two exterior head multiplier, since the extension belongs to \(F_7\). Solving for \(\alpha_i\) therefore gives \(\alpha_i=w_i P(c_i)\) for a scalar polynomial \(P\) of degree at most two.

Thus the actual projected ghost taps at every exterior row \(i\) have the form
\[
                   A'_{ij}
                  =w_i\ell_j\bigl(P(c_i)+c_j R(c_i)\bigr)
                  \qquad(j\in K').
\]
This includes all literal later ghost slots as well, whose coefficients are zero by triangularity. It does not replace their chronology by numerical sorting. The scalar weights entering a primitive from these slots are \(A'_{ij}v_j\), so the effective scalar coefficient \(\ell_j v_j\) can be zero but is nonzero exactly when that retained ghost slot has nonzero base.

## 3. No exterior origin can precede the first proper exterior row

The actual ordinary weights are zero on the five ghosts, so the scalar moment of \(x^2\) guarantees an exterior row with nonzero clock. Choose the first such physical row \(i\), \(a=c_i\ne0\). Every earlier exterior row is at zero. At least two distinct nonzero retained ghost clocks other than \(a\), with nonzero base \(v_j\), must precede this row. Otherwise all scalar inputs in its numerical prefix have support on the labels \(0,a\) and at most one other label \(\xi\). The polynomial \(x(x-a)(x-\xi)^2\) of degree four (choose any \(\xi\) if no such label exists) kills this entire scalar input prefix. Its exact primitive at \(a\) cannot vanish: setting \(x=a t\) gives a nonzero constant \(a^3\) times the integral of \(t(t-1)(at-\xi)^2\) on \([0,1]\), of strict negative sign before that nonzero scale. This contradicts the actual exterior scalar exactness. Hence there are at least two such nonzero ghost labels, before the first proper exterior witness.

Suppose an exterior origin precedes this first proper exterior row, and choose the *first actual exterior row*, at zero. In the retained array its strict prefix has only ghost rows. The true exterior scalar primitive exactness on \(x^m\), \(m=1,\ldots,4\), gives zero output; the diagonal input is zero. Using the exact factorization above and \(w_i\ne0\) at zero, this says
\[
                  \sum_{j\in K'}\ell_j v_j
                     \bigl(P(0)+c_j R(0)\bigr)c_j^m=0,
                           \qquad m=1,2,3,4 .
\]
The formula includes later retained ghosts correctly, because their actual taps are zero. On the at most three distinct nonzero ghost labels these Vandermonde moments force every displayed scalar coefficient zero. At least two such distinct labels have \(v_j\ne0\), as just proved from the first proper exterior row, and \(\ell_j\ne0\) on every ghost slot. Therefore \(P(0)=R(0)=0\), so **all projected ghost taps** on this origin row vanish, not just their ordinary sums.

They imply all original ghost taps vanish as well. For any original vector \(u\in K\), write it as \(E\pi u+Qu\) where \(Qu\in F_3\). The actual extension of \(Qu\) has zero exterior entry, since \(AF_3\subset F_4\subset K\). The projected extension of \(E\pi u\) is zero on this exterior row by the literal zero ghost taps. Reduction does not change exterior coordinates. Thus \((Au)_i=0\) for every original ghost vector \(u\). Since this is the first physical exterior row, every preceding original row is a ghost; row sum zero now forces its own diagonal zero. The entire original row is zero. Every positive-grade rooted weight then vanishes there, agreeing with its scalar profile at zero, so every pure \(F_7\) value is zero. This contradicts \(L_7(0)\ne0\) in the genuine \(F_7\) relation.

Thus the first actual exterior row is nonzero, and there is no exterior origin before the first proper exterior row.

## 4. Contradiction with the actual cubic rank-one primitive error

Recall that on the causal projection by the hypothetical invariant \(F_3\), the entire scalar degree-three primitive error has range in the line \(\mathbb R\mathbf h\). Choose the first two distinct nonzero **base-live** labels of this retained array, in actual physical order (\(v_i\ne0\)). Both occur at or before the two proper prior ghost labels shown in §3, hence strictly before the first exterior row.

The genuine unanchored and anchored two-cubic argument is as follows. If no base-live origin precedes the second proper witness, the space \((x-a)(x-b)\mathcal P_1\) consists of scalar cubic inputs vanishing throughout the prefix through both witnesses. Its two-dimensional primitive evaluation map there has the exact nonzero determinant \(a^2b^2(a-b)^3/24\), contradictory to a rank-one error. Thus an actual base-live origin must precede that witness. For the single anchored cubic \(x(x-a)(x-b)\), both its input prefix and its output at each such origin are zero, where its scalar primitive also vanishes. If the line generator \(\mathbf h\) were nonzero there, its constant error multiplier for this cubic would vanish. The two proper primitive values \(a^3(2b-a)/12,b^3(2a-b)/12\) would both be zero, impossible for distinct nonzero \(a,b\). Hence the required earlier origin is h-silent.

But any such row must be a retained ghost slot: the two proper witnesses precede the first exterior row. Every retained ghost slot has nonzero \(\mathbf h\) by §1. This is the contradiction, completing the invariant-cubic exclusion.

## Replay and scope

The new replay checks the true retained ghost dimension, polynomial rank/degree budgets and exact Vandermonde/positive primitive arithmetic. It pins the earlier two-cubic determinant and physical causal projection proofs. No preservation of full RK order under the *projected test* is claimed; only the stated scalar and true pure error budgets are used. This is a scoped real exclusion, not a global width-twenty or Lean-native theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
