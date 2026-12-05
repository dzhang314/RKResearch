# Complete sixteen-live noninvariant-origin exclusion

**Scoped theorem.** There is no actual real ordinary width-twenty order-fourteen lower triangular \(C(2)\) tableau in the nonterminal rank window \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\) with sixteen distinct dirty labels, three literal joint-zero ghosts, seventeen dirty rows with one repeated pair, no weighted clean, and maximal invariant sixth pure part equal to the literal ghost space. This completes the remaining sixteen-live noninvariant-pair chart. The [sixteen-live census](../dirk14-width-twenty-nonterminal-c2-sixteen-live-invariant-pair/README.md) and [four-mask exclusion](../dirk14-four-mask-generic-fifth-repeat-gate/README.md) already exclude the other sixteen-live allocations. Together they exclude the entire sixteen-live count in this original rank window, not every live count or width-twenty tableau.

## 1. A live added origin supplies a fourth independent commutator evaluation

The [proper-repeat completion](../dirk14-sixteen-live-noninvariant-proper-repeat-complete/README.md) leaves only an added numeric origin strictly after one, two or three distinct proper exterior debuts, before the fourth. We give a single proof that in fact excludes any added origin before fourth (including one immediately after the literal origin). Use the original [noninvariant-pair profile](../dirk14-width-twenty-nonterminal-c2-sixteen-live-noninvariant-pair-profile/README.md), with
\[
 F_6=K+h\mathcal P_2,\qquad F_7=K+h\mathcal P_3,\qquad K\subset F_5 .
\]
Here \(K\) consists of the three actual literal masks. Delete them in a principal lower triangular exterior array \(T\), in the original physical order, and clear the head on \(K\). The true scalar errors through degree five are in \(F_6\) and the omitted mask inputs have image in \(F_6\); degree six uses \(F_7\); marked inputs \(h\mathcal P_2\) are genuine \(F_6\) with zero mask coordinates. Thus the principal laws, writing \(Jp(X)=\int_0^X p(x)\,dx\) and evaluating scalar polynomials on the actual exterior clocks, are
\[
 Tp-Jp\in h\mathcal P_2\ (\deg p\le5),\quad
 Tp-Jp\in h\mathcal P_3\ (\deg p\le6),\quad
                         T(h\mathcal P_2)\subset h\mathcal P_3 .
\tag{1}
\]
The literal first origin has head zero; its unique added peer has nonzero head by the actual pair difference. All proper labels are distinct and nonzero; at least five exist.

The first three distinct proper heads must be nonzero, even if the added origin occurs before them. Induct on the proper row of prospective head zero at one of these three debuts. If the previous proper heads are nonzero, there are at most two of them and at most one further head-live added origin among its predecessors. These at most three head-live prior coordinates have distinct clocks; the literal first zero row has head zero. By the three true marked laws \(Th,T(Ch),T(C^2h)\in h\mathcal P_3\), all marked outputs at the prospective zero head vanish. Vandermonde on the at most three distinct preceding head-live clocks forces every tap from those prior proper rows zero individually. Every other preceding exterior row is at clock zero. Exact scalar primitives of \(X,X^2\) in (1) at the prospective dead head then require its actual diagonal simultaneously \(t/2\) and \(t/3\) at its nonzero clock \(t\), impossible. This also proves the induction base when no proper predecessor exists.

For all scalar \(p\) of degree at most five the numerical commutator satisfies \((CT-TC-T^2)p\in h\mathcal P_3\), by (1) and \(XJp-J(Xp)=J^2p\) (same true expansion as in the generic three-head theorem). Let \(V_j\) be the hull of the first \(j\) proper distinct numerical clocks. Apply this to \(X V_3\). Its numerical input vanishes through the entire exterior prefix strictly before the fourth proper debut, including both origins. By triangularity its commutator is zero there too. The head multiplier of degree at most three has four distinct zero arguments at the three proper live heads and at the added origin of nonzero head. Thus it is the zero polynomial. Its first nonzero physical input at the fourth proper debut forces that row's diagonal zero (the commutator at a first nonzero input equals minus the square of the diagonal times the input). In exactly the same way the input \(X V_4\), of degree five, has zero commutator because the same four witnesses precede its first nonzero pivot; thus the fifth proper diagonal is zero as well. Neither conclusion requires a live fourth or fifth.

## 2. The selected scalar and marked probes have the effective two-dimensional head band

Put \(\widetilde h=Ch\). It vanishes on both numeric origins, and is nonzero at each of the first three proper heads. We do **not** assert an improved \(\widetilde h\) scalar band for arbitrary polynomials. Only the following actual zero-prefix probes need that improvement.

For \(p_j=X^{j}V_3\), \(j=1,2,3\), each scalar numerical input vanishes through the strict physical prefix before the fourth proper debut, and its actual numerical image also vanishes at that explicit fourth. In particular the input and image are zero at the added numeric origin because it precedes fourth. Also \(Jp_j(0)=0\). Its actual scalar discrepancy multiplier in (1) must therefore vanish at zero (the added origin has nonzero \(h\)). Remove one factor of \(X\). Since the scalar degrees are four, five and six, the genuine primitive values on the four proper distinct rows consequently have precisely the form
\[
                   Jp_1=\widetilde h A_0,\quad
                   Jp_2=\widetilde h A_1,\quad
                   Jp_3=\widetilde h A_2,\qquad
 \deg A_0,\deg A_1\le1,\quad\deg A_2\le2 .
\tag{2}
\]
These are the actual five-grade/next-grade primitive multipliers of the effective head for **these probes**; no extra scalar conditions at other rows have been presumed.

The [constant-pivot arithmetic, §1](../dirk14-width-twenty-marked-c2-fifteen-live-rank-four-exclusion/README.md#1-the-first-four-scalar-primitives-force-an-affine-constant-branch) requires exactly (2), nonzero effective heads at the three first proper distinct clocks, and a fourth distinct nonzero clock; it explicitly does not require the fourth head nonzero. It gives a nonzero sum of the three first proper clocks and a permissible common rescaling, so their normalized monic cubic and fourth clock have the form
\[
 V=X^3-X^2+tX-\frac{t^2}{9(1-2t)},\qquad d_4=\frac{t}{12t-3}.
\]
The guards \(t,2t-1,3t-1,4t-1,10t-3,16t-5\ne0\) are exactly as paid there by the two independent affine columns and nonzero proper distinct roots; no fixed Lobatto numerator or positive unknown quadrature weights are used. With \(L X^j=X^j/(j+2)\), \(F_0=L(V)\), the effective head values after the same permitted common rescaling satisfy \(\widetilde h_i=c_i^2F_0(c_i)\) at all first four proper clocks, including fourth if zero. Clock and head rescalings preserve \(\widetilde h=Ch\) by the corresponding nonzero rescaling of \(h\); both origins still have \(\widetilde h=0\). Set
\[
 V_4=(X-d_4)V,\qquad W_4=X^2 F_0-XV_4/5 .
\]
The scalar \(W_4\) has degree at most four and matches the effective head on all preceding exterior rows, including **both** numeric origins. The normalization and arithmetic are a transfer only of the exact polynomial results of that proof, not its full original four-mask band.

## 3. The fifth primitive comparison

The scalar \(X V_4\) (degree five) and the actual compensated input \(W_4-\widetilde h\) vanish throughout the entire strict physical prefix of the fifth distinct proper row, and hence have zero numerical images also at that explicit fifth. Their true errors in (1) lie respectively in \(h\mathcal P_2\) and \(h\mathcal P_3\): the latter follows from the scalar degree-four law and the genuine \(T(Ch)\) marked law, not a new lower-grade assertion about \(Ch\). At the added origin both scalar primitives and actual images are zero. Its nonzero original \(h\) forces both multipliers to have root zero. Thus their primitive values on the five proper labels are respectively \(\widetilde h\) times an affine and a quadratic, precisely the remaining hypotheses of the [same constant-pivot proof, §2](../dirk14-width-twenty-marked-c2-fifteen-live-rank-four-exclusion/README.md#2-the-actual-head-mark-forces-the-fifth-to-reuse-the-fourth-clock).

Indeed let \(A=\operatorname{rem}_{V}(L(V_4)/F_0)\) and \(B=\operatorname{rem}_{V}(L(W_4/X)/F_0)\). The quotient inverse modulo \(V\) is paid by the three nonzero effective heads and nonzero clocks. The first-three primitive comparisons determine these unique affine and quadratic multipliers. At the actual fifth clock \(e\), the two actual primitive values imply the undivided equality \(L(W_4/X)(e)A(e)-L(V_4)(e)B(e)=0\). The exact imported identity is
\[
 L(W_4/X)A-L(V_4)B
                   =-V_4\,\frac{(12t-3)X-t}{18(16t-5)} .
\]
Because \(V_4(e)\ne0\), this forces \(e=t/(12t-3)=d_4\), contradicting the distinct proper clocks. The extra origin was never treated as a nonexistent row: all the selected scalar and marked inputs were shown to vanish there, and its nonzero original head supplied the factor \(X\), reducing their degrees as required. No broader improved band or reordered tableau was used.

This excludes every added origin before fourth. Combining with the proper-repeat and late-origin exclusion proves the noninvariant-pair completion, and the entire sixteen-live count by the prior census and four-mask result. Remaining live support counts and other rank windows are separate.

## Verification

No new symbolic polynomial calculation is needed: all equations in §§2–3 are the pinned exact coefficient/resultant identities of the constant-pivot proof, with its finite-root and denominator guards already established. The only new argument is the actual four-witness commutator and selected degree refund. The shared verifier pins all direct mathematical parents. No native Lean theorem or unrestricted stage-count improvement is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
