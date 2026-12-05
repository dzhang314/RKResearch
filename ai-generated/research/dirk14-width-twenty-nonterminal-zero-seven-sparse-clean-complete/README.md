# The seven-zero-pool non-\(C(2)\) chart requires four weighted clean rows

**Scoped theorem.** Consider an original real ordinary lower triangular order-fourteen tableau of physical width twenty, with \(b_s\ne0,c_s\ne1,e_6=13,e_7=15,e_{11}=19\), seven numerical support labels of the genuine \(d=D_2\), all numerical \(d\)-pools zero, and \(C(2)\) failing. Then there must be four weighted clean physical rows at distinct numerical clocks, two literal joint-zero ghost rows, and seven dirty pairs. In particular **the entire at-most-one-clean branch is impossible**.

The earlier seven-label reduction proved that these are the only alternatives, and the separate six-ghost and five-ghost triple exclusions have eliminated their no-clean alternatives. We complete the remaining five-ghost, one-clean paired case below. The four-clean configuration itself, \(C(2)\), and other rank/support cases remain open by this theorem.

## 1. Original ranks for five ghosts, one clean, seven pairs

Use the grade convention and actual spaces \(F_j,E_j,M_j\) of the [seven-label reduction](../dirk14-width-twenty-nonterminal-zero-pool-rank-seven/README.md). In the remaining case the literal joint-zero ghost space \(K\) has rank five, there is precisely one weighted clean physical row (\(d_i=0,b_i\ne0\)), and fourteen dirty physical rows are paired at their seven distinct numerical labels. Each dirty pair consists of two nonzero opposite \(d\)-entries. The actual dimensions are \(f_4=3,f_5=4,f_6=6,f_7=8\), with \(F_5\subset K\), \(L_7(\mathbf c)\in F_7\). The true \(M_7\) is \(d\mathcal P_5(C)\) plus one extra direction.

Write \(W\) for the span of the seven actual local restrictions of \(d\), and \(\tau_\xi(f)=\langle d|_\xi,f\rangle\). The local rank reduction paid \(\dim(M_7\cap W)=6\), \(L=F_6\cap W^\perp\) of dimension five, and \(\tau(F_6)\) a line with nonzero entry at every dirty label (a multiple of the seven-node barycentric vector). Choose \(H\in F_6\) with nonzero \(\tau(H)\), so
\[
                              F_6=L+\mathbb R H .
\]
In particular the two actual \(H\)-values at each dirty pair are unequal. The actual \(F_7\) has \(\tau\)-rank two: \(W^\perp\subset E_7\) since \(M_6=d\mathcal P_4(C)\subset W\), its dimension is thirteen and \(e_7=15\); the scalar evaluations in \(E_7\) have zero \(\tau\). Hence \(F_7\cap W^\perp\) has dimension six.

## 2. All five literal ghosts cannot belong to grade six

Suppose \(K\subset F_6\). Since \(K\subset W^\perp\), this would give \(L=K\) and the actual exterior sixth trace is the single line \(\mathbb R H\) on every non-ghost row, including the weighted clean. The true \(F_5\subset K\) is a hyperplane of rank four. Fix its nonzero annihilating covector \(\alpha\) on the five literal coordinates and scalar functional
\[
                      \Lambda(P)=\sum_{i\in K}\alpha_i P(c_i).
\]
For scalar \(P\) of degree at most five with \(\Lambda(P)=0\), its values on the five ghosts form a genuine \(F_5\) vector. Subtract it from \(P(\mathbf c)\); the resulting grade-five input has scalar profile \(P\) and is zero on all ghosts.

Choose the first three distinct nonzero exterior numerical labels \(a,b,c\) in actual physical order, and put \(V_3=(X-a)(X-b)(X-c)\). They exist by the positive scalar square test (all ghost weights zero). If no exterior origin precedes the third such debut, use \(P\in V_3\mathcal P_2\), \(\Lambda(P)=0\). This gives at least a two-dimensional space of genuine cleared inputs zero throughout the prefix through the third debut. Their primitive values \(JP(a),JP(b),JP(c)\), \(JP(y)=\int_0^yP(x)\,dx\), form an injective map: a primitive of degree at most six cannot have the three distinct double roots and the additional root at zero. But the true grade-six discrepancy at these rows has rank at most one, a contradiction. Thus some exterior origin precedes the third proper debut.

Use instead the anchored two-dimensional space \(X V_3\mathcal P_1\) of degree-at-most-five polynomials. Its kernel of \(\Lambda\) has dimension at least one; its primitive map at the three proper labels is still injective. The actual cleared inputs are now zero throughout the physical prefix through the third proper debut, including all actual origins. Their primitive evaluations at every exterior row in that prefix must be a common scalar multiple of its true \(H\)-value, from the genuine grade-six discrepancy. For some allowed nonzero polynomial that common multiplier is nonzero, by injectivity of the three primitive evaluations. Therefore every exterior origin in the prefix is \(H\)-silent. Also **no dirty pair can be completed anywhere in that prefix**: its two physical \(H\)-values would differ whereas its scalar primitive evaluations agree, contradicting the same nonzero multiplier. In addition \(\Lambda\) cannot vanish identically on \(X V_3\mathcal P_1\), since otherwise this two-dimensional scalar input space itself would contradict the actual rank-one trace.

The existence of an exterior numerical origin forces the weighted clean label to be distinct from all seven dirty labels. Otherwise all ordinary weight support is among the seven distinct dirty labels; the positive scalar square test requires all seven to have nonzero pooled masses, and their degree-seven monic hull is orthogonal to \(\mathcal P_6\) by the true degree-thirteen moments. They would all be nonzero Gauss roots. Thus with an origin present every repeated exterior label comes from an actual dirty pair, not from a clean row at a tied clock.

Consider the first physical exterior origin \(i\), before the third proper debut. All its previous exterior rows are proper and have **distinct** numerical labels, by the preceding no-completed-pair restriction. Since \(AF_5\subset F_6\) and \(H_i=0\), the literal ghost-tap covector of this row annihilates \(F_5\); it is a scalar multiple, say \(\lambda\alpha\), of its one-dimensional annihilator on \(K\) (including actual zeros on all later ghosts). There is a scalar \(P\in X V_3\mathcal P_1\) with \(\Lambda(P)\ne0\). Its actual earlier exterior scalar inputs and diagonal input are all zero. The **unmodified scalar** degree-five primitive at the origin has zero discrepancy there because \(F_6\) vanishes there, and its exact scalar primitive at zero is zero. Thus
\[
                             0=(AP(\mathbf c))_i
                                         =\lambda\Lambda(P).
\]
It follows that every actual ghost tap in this origin row is zero.

Only taps to the strictly preceding exterior rows at distinct nonzero labels and its own diagonal remain. The exact scalar primitives at this origin through degree five now give zero pooled coefficients at all these labels, including zero, by Vandermonde (there are at most two preceding distinct proper labels and the origin). They are all distinct positions, so every individual tap and the diagonal vanish. This is an actual zero row, contradicting the genuine \(L_7(0)\ne0\) pure relation. No zero-row claim was inferred merely from pooled taps; all repeats and all ghost coefficients were excluded first.

Hence \(K\not\subset F_6\).

## 3. The other possibility has a wholly unweighted dirty pair

Now \(F_6\cap K=F_5\) since these are subspaces of rank at least four and \(K\) of rank five is not contained. Its clock invariance follows from \(CF_5\subset F_6\cap K=F_5\). Thus its nonzero annihilator on \(K\) is clock-local, supported at one actual numerical ghost label, denoted \(\zeta\).

Write the actual grade-seven adjoint space \(M_7=d\mathcal P_5(C)+\mathbb R\eta\) with \(\eta\notin d\mathcal P_5(C)\). The extra \(\eta\) has a nonzero ghost coordinate: otherwise \(K\subset E_6\), and decomposing a vector of \(K\) into a scalar polynomial of degree at most six and a pure member of \(F_6\), its zero ordinary weighted moments make that scalar part zero by the real positive Gram. This would give \(K\subset F_6\), already contradicted.

Therefore for every genuine \(f\in F_7\) we have \(b\odot f\in d\mathcal P_5(C)\): the pairing puts it in \(M_7\), and its actual zero ghost coefficients kill the possible \(\eta\)-component. In particular \(f\) is zero at the unique weighted clean, and its \(b f\) numerical pool over each actual dirty pair is zero.

There are at least six dirty numerical labels with nonzero ordinary pool **over their dirty rows alone**. The ordinary scalar order conditions require at least seven distinct nonzero full ordinary pools, and just one weighted clean row can supply at most one of their labels. If \(f\in F_7\cap W^\perp\), then \(f\) is constant at every dirty pair; at each of these at least six nonzero dirty-mass labels, the preceding pooled identity forces its common value zero. The polynomial of degree at most five in \(b\odot f=dP_5(C)\) must therefore vanish at six distinct actual \(d\)-support labels, so is identically zero. Hence \(b\odot f=0\) pointwise. On a dirty pair with any nonzero ordinary weight its common value is zero; on the clean row it is already zero.

The actual kernel \(F_7\cap W^\perp\) has dimension six, greater than the literal rank-five \(K\). It follows that there is a wholly unweighted dirty pair (both original \(b\)-entries zero), at a single numerical label \(\sigma\). There can be only one since at least six other dirty mass labels are nonzero. Moreover
\[
         \widetilde K\coloneqq F_7\cap W^\perp
                            =K+\mathbb R u,
\]
where \(u\) is the actual indicator of just that two-coordinate wholly unweighted pair. It is a pure grade-seven vector; we do not assume it belongs to grade six. The ordinary contributing numerical labels are precisely the other six dirty mass labels and the one clean label, which must be distinct from those six because all scalar moments require seven contributing labels. These seven are the seven fixed nonzero Gauss roots of \(L_7\). The excluded pair clock \(\sigma\) may or may not coincide with the clean clock; it is not assumed Gaussian.

The true \(L=F_6\cap W^\perp\) is a rank-five hyperplane inside this genuine six-dimensional \(\widetilde K\). Since \(H,CH\) have independent \(\tau\)-images, the actual pure spaces are
\[
        F_6=L+\mathbb R H,\qquad
        F_7=\widetilde K+H\mathcal P_1(C).
\tag{1}
\]
In particular on the unmasked exterior rows (six other dirty pairs and the one clean row), the true sixth and seventh traces are respectively the single line and the affine head trace of \(H\). The unweighted pair is not removed as a smaller RK tableau; its true mask values will be accounted for in every input.

## 4. The two-mask degree-five rank certificate applies at the seven genuine Gauss labels

For scalar polynomial \(P\) put
\[
       m(P)=\sum_{j\in K}P(c_j)\mathbf e_j+P(\sigma)u .
\]
This is its actual scalar value mask on the five literal ghosts and both unweighted pair rows, zero elsewhere. Let \(\widetilde\alpha\) be the nonzero annihilator of \(L\) in \(\widetilde K\), and let \(\widetilde\Lambda(P)=\widetilde\alpha(m(P))\). Its restriction to the five literal ghosts is the annihilator of \(L\cap K=F_5\), hence is the just-earned one-clock covector at \(\zeta\), not an arbitrary polynomial functional. Thus \(\widetilde\Lambda\) has at most the two numerical support labels \(\zeta,\sigma\).

There are two genuine mask-clearance facts, crucially including the possible early unweighted pair:
* If \(\widetilde\Lambda(P)=0\), the full mask \(m(P)\) belongs to \(L\subset F_6\).
* For \(R=(X-\zeta)(X-\sigma)\), every scalar polynomial multiple \(RP\) satisfies \(m(RP)\in F_5\): its unweighted-pair component is zero, and its values on the five literal ghosts kill their invariant fifth-space annihilator at \(\zeta\).

These are exactly the scalar mask premises of the [homogeneous two-mask certificate, §§1 and 3](../dirk14-width-twenty-nonterminal-zero-seven-six-ghost-closure/README.md). For precise transfer, let \(a,b,c,t\) be the first four distinct **unmasked** exterior numerical labels in their true chronology. They are four distinct roots of the fixed seven-root Gauss hull; if an unweighted pair shares the clean clock, only its two actual masked rows are omitted in taking these debuts. For \(V_j\) the hull of the first \(j\) selected labels, scalar \(P\in V_3\mathcal P_3\) with \(\widetilde\Lambda(P)=0\) gives the actual zero-prefix input \(P(\mathbf c)-m(P)\) after grade-six clearance, because every earlier masked row (including the two unweighted peers) is individually zero and every earlier unmasked label is a root. The actual primitive trace at \(a,b,c\) is \(H\mathcal P_1\) by (1). The exact three-label Hermite rank thus forces \(\widetilde\Lambda((XV_3^2)')=0\) and at least two nonzero true \(H\)-values on those rows.

The inputs \(V_2R,XV_2R\) clear the actual whole mask through grade five, hence give the exact first two rank-one conditions from (1); the first-three inputs \(V_3R,XV_3R\) give the line and affine rank conditions. The derivative input \((XV_3^2)'\) cleared in \(L\) is also the true grade-six input used for the corrected fourth linear coefficient-plane comparison. Thus all of the homogeneous relations in the cited proof hold with the same fixed role. Its \(34\times21\) degree-five Macaulay matrix has full column rank 21 for every such role at both split primes, as independently replayed there. No nonzero quadratic coefficient vector \(R\) can satisfy them in characteristic zero. This is a contradiction to the nonzero monic quadratic just constructed.

This transfer uses only the genuine mask values and trace spaces, not the other branch's literal six-ghost hypothesis or unknown ghost taps. In particular no grade-five refund of the unweighted pair itself is made; every grade-five scalar input has the factor \(X-\sigma\), and only the grade-six derivative refund uses its full mask with the earned kernel constraint.

Hence the remaining five-ghost one-clean paired configuration is also impossible.

## 5. Exhaustion of the sparse-clean cases

The [seven-label rank and physical census](../dirk14-width-twenty-nonterminal-zero-pool-rank-seven/README.md) states that every non-\(C(2)\) seven-zero-pool candidate has one of the cases
\[
\begin{array}{c|c|c}
k\text{ ghosts}&m\text{ weighted cleans}&\text{dirty physical rows}\\\hline
2&4&14\\
5&0&15\\
5&1&14\\
6&0&14 .
\end{array}
\]
The [six-ghost exclusion](../dirk14-width-twenty-nonterminal-zero-seven-six-ghost-closure/README.md) and the [five-ghost triple exclusion](../dirk14-width-twenty-nonterminal-zero-seven-five-ghost-triple-closure/README.md) remove the two no-clean lines. The present argument removes the five-ghost one-clean line. Thus only the stated four-clean case remains. No unrestricted DIRK14 stage floor changes by this scope join.

## Replay

The replay pins all three exact previous support and exclusion proofs and rechecks the elementary physical and grade budget join. The fixed Gauss homogeneous rank arithmetic is an invoked exact certificate, not a new native Lean theorem or an untested assumption on the unknown real mask clocks.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
