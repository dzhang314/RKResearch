# Real width-20 DIRK14: original terminal split, rank window, and two tight reflected flags

**Scope.** Consider an original real ordinary lower triangular 20-stage Runge–Kutta tableau satisfying the order conditions through order 14. Assume only that its last ordinary weight \(b_s\) is nonzero. The separate width-19 exclusion, once accepted, implies this hypothesis by literally trimming any trailing zero weight. The deductions below are necessary conditions, not a width-20 exclusion or an assertion that \(C(2)\) still holds. Zero diagonal entries and arbitrary signed weights are permitted.

## 1. What the original last-row operation does and does not buy

Use grade \(j=\) tree size minus one, the genuine pure and numerical spaces \(F_j,E_j\), dimensions \(f_j,e_j\), and \(Y=\operatorname{diag}(1-\mathbf c)\) in the reflected order. In forward coordinates let \(D_1=A^{\mathsf T}\mathbf b-Y\mathbf b\). The true order-14 integration by parts gives \(D_1\in\operatorname{Ann}E_{12}\), and the [original last-row correction](../dirk14-width-nineteen-nonfull-quadratic-adjoint/README.md#1-last-row-cancellation-preserves-the-exact-rooted-data) uses
\[
              A'=A-\mathbf e_sD_1^{\mathsf T}/b_s .
\]
It is lower triangular. Every original rooted stage vector through grade thirteen stays exactly unchanged: the only new application of \(A\) at each allowed grade is to genuine earlier inputs of grade at most twelve, and the correction kills them. Thus \(\mathbf c,\mathbf b,F_j,E_j\) through those grades, all order-14 conditions, and in particular the original \(C(2)\) defect are unchanged. In the corrected representative \(D_1'=0\) and \(a'_{ss}=y_s=1-c_s\). This does **not** assert \(D_1=0\) on the original, unless \(E_{12}\) is independently shown full.

From now on work in this representative, and put \(N\) for the reversed transpose, \(\mathbf v\) for the reversed \(\mathbf b\), and
\[
 D_j=N(Y^{j-1}\mathbf v)-Y^j\mathbf v/j,\qquad
 M_j=\operatorname{Ann}E_{13-j}.
\]
The true \(D_j\in M_j\) and the two genuine advances \(Y M_j,N M_j\subseteq M_{j+1}\) are grade identities. For example \(N\) is the transpose of the original grade-one forward advance. At the literal first reverse row the exact second defect is \(b_s y_s^2/2\). In particular \(y_s\ne0\) implies \(D_2\ne0\), and \(D_2=0\) forces \(y_s=0\). If \(y_s=0\), the actual forward last column is zero in this representative, so every defect is terminal-zero and \(M_j^0\) (the terminal-zero part) is preserved by the same two advance inclusions. If \(D_2=0\), then \(D_3\ne0\): at the first true nonzero \((Y\mathbf v)_i\), simultaneous exact \(D_2,D_3\) would require its literal diagonal to be both \(y_i/2\) and \(y_i/3\).

The ordinary no-plateau proof applies to \(M_j\) from \(j=2\) if \(D_2\ne0\), and to \(M_j^0\) whenever \(y_s=0\), from \(j=2\) if \(D_2\ne0\) or \(j=3\) if \(D_2=0\). Indeed a plateau makes that common actual subspace \(Y,N\)-invariant and contains \(D_2,D_3\) (the latter belongs to \(M_3\) even for a plateau between two and three); it kills summation. The same-clock chronological quotient preserves the true scalar moments and kills those errors. The first nonzero reflected scalar input survives by the first moment, again forcing its diagonal to be both \(y/2\) and \(y/3\). This is a linear test with the genuine adjoints, not a smaller RK tableau.

## 2. Uniform width-20 caps and terminal alternatives

The paid grade-six argument gives \(f_6\ge f_3+4\), strict pure growth through \(F_7\), and strict \(E_j\subsetneq E_{j+1}\) through \(j=10\), independently of the width. Real scalar pairing through grade six gives \(e_6=f_6+7\). Thus five strict gains to \(E_{11}\) initially give \(e_6\le15\).

At \(y_s=0\) one always has \(\mathbf e_s\notin E_6\): if \(\mathbf e_s=p(\mathbf c)+f,\ f\in F_6,\ \deg p\le6\), pair with \(b(1-c)q(c)\), \(\deg q\le6\). The genuine order-14 scalar and pure tests and \(c_s=1\) give \(\int_0^1(1-x)p(x)q(x)\,dx=0\) for all \(q\). Taking \(q=p\) forces \(p=0\); a pure terminal unit then contradicts \(b_s\ne0\). This proof uses real positivity of the integral weight, not the signs of raw ordinary weights.

If \(e_6=15\), then \(E_{11}\) is full by the five gains, hence the *original* \(D_1=D_2=0\). Therefore \(y_s=0\), and the strict \(M_j^0\) gains from the nonzero \(D_3\) give \(\dim M_7^0\ge5\). But \(\dim M_7=20-e_6=5\), making \(\mathbf e_s\in E_6\) and contradicting the preceding separation. Consequently **\(e_6\le14,\ f_6\le7,\ f_3\le3\)** for all three cases.

| Genuine reflected case in the corrected representative | Necessary width-20 conclusions |
| :-- | :-- |
| \(D_2=0\), necessarily \(y_s=0\) | \(\dim M_6^0\ge4,\ \dim M_7^0\ge5\). If \(e_7=16\), then \(E_{11}\) is full by the four gains, the correction is trivial on the original, and the actual \(M_6^0=M_6\) forces \(\mathbf e_s\in E_7\). No terminal mark at \(E_7\) is yet inferred if \(e_7<16\). |
| \(D_2\ne0,\ y_s=0\) | \(\dim M_6^0\ge5,\ \dim M_7^0\ge6\). Hence \(e_{11}\le19,\ e_7\le15\) and always \(e_6\le13\) (otherwise \(M_7^0=M_7\) marks the impossible \(E_6\) terminal). If \(e_7=15\), the actual \(M_6^0=M_6\) pays \(\mathbf e_s\in E_7\). |
| \(y_s\ne0\) (necessarily \(D_2\ne0\)) | The full actual adjoint ranks satisfy \(\dim M_j\ge j-1\), \(2\le j\le7\). Thus \(e_{11}\le19,\ e_7\le15,\ e_6\le14\). Only in the tight \(e_6=14\) case is a unit quadratic flag asserted below. |

Whenever the genuine terminal mark \(\mathbf e_s\in E_7\) has been earned with \(y_s=0\), \(F_6\) is literally terminal-zero by the order-14 grade-\((6,7)\) pairing. If additionally \(f_7=f_6+1\), its true \(F_7=F_6+C F_6\) follows unless \(F_6\) were invariant; an invariant \(F_6\) would demand two extra dimensions by the actual outgoing two-detector argument. Hence in this unit case \(F_7\) is literally terminal-zero. A pure gain two or three is not replaced by this equality.

## 3. Ordinary staircase and pure ranks: no automatic \(C(2)\)

The scalar model at grade seven gives \(e_7=f_7+8-\delta\) with \(\delta\in\{0,1\}\): a polynomial of degree at most seven whose evaluation lies in \(F_7\) must be orthogonal to every polynomial of degree at most six, so it is a multiple of the fixed \(L_7\). The same statement includes any zero scalar evaluation. Thus \(\delta=1\) implies \(L_7(c)\in F_7\). It is impossible if the original first row is zero, or if \(c_s=1\) and \(F_7\) is terminal-zero, since \(L_7(0),L_7(1)\ne0\).

If \(C(2)\) holds, the literal first row is zero, \(f_3=1\) from its genuine forward cubic, and \(\delta=0\). The allowed \((f_6,f_7)\) window is \((5,6),(5,7),(5,8),(6,7),(6,8),(7,8)\). If \(C(2)\) fails, its true quadratic defect and strict pure growth give \(f_3\ge2\), hence \(f_6=6\) or \(7\), and \(f_3\) can be three only at \(f_6=7\). The necessary \((f_6,f_7,\delta)\) lists are:
\[
\begin{array}{c|c|c}
 f_6 & \delta=0 & \delta=1\\ \hline
 6 & f_7=7,8 & f_7=7,8,9\\
 7 & f_7=8 & f_7=8,9
\end{array}
\]
The terminal alternatives and mark constraints are additional filters, not existence claims.

Independently of the pure allocation, \(e_7=14,15,16\) and the four later ordinary gains are strictly positive. At \(e_7=16\) they are all single, reaching full \(E_{11}\). At \(e_7=15\) there are either four singles or one double. At \(e_7=14\), there are four singles, one double, or either one triple or two doubles. There are exactly 21 ordinary staircases in this necessary integer window before imposing the displayed terminal and pure rank filters. Thus the former four marked width-19 alternatives are not an exhaustive width-20 classification.

## 4. What survives at the two tight reflected edges

**Nonterminal tight edge, \(y_s\ne0,\ e_6=14\).** The actual \(D_2\ne0\) and six ranks give exactly \(\dim M_j=j-1,\ 2\le j\le7\) and \(e_6,\ldots,e_{11}=14,15,16,17,18,19\). Here \(f_6=7\); \(e_7=15\) and strict pure growth give \(f_7=8,\delta=1\). In particular the original first row cannot be zero, so \(C(2)\) is impossible at this edge. Its actual \(F_7=F_6+CF_6\) follows by the same unit-step outgoing noninvariance test.

The [quadratic adjoint low-support proof](../dirk13-real-seventeen-quadratic-adjoint-flag/README.md) excludes 1 through 4 actual support clocks of \(d=D_2\) here. Its uses are \(D_1=0\), \(d_1=b_s y_s^2/2\ne0\) at the literal reflected debut, actual \(M_2,\ldots,M_6\) dimensions \(1,\ldots,5\), and ordinary reverse moments through twelve (ten after the singleton correction); all hold here. Its same-clock quotient and synthetic origin are linear tests and its proof does not need that original lower physical width. If \(d\) had five clocks, \(M_6=d\mathcal P_4(Y)\) would be invariant and its actual \(M_7\) would give only one new direction, which is impossible by the same two-detector count with degree-six scalar inputs. For clarity the count is general: for invariant \(W=M_j\) at \(j\ge4\), two earliest distinct nonzero weighted labels \(a,t\) in the compensated bank exist from its exact moments. For \(p=X(X-a)(X-t)q,\ \deg q\le1\), the genuine input history is zero through both labels. The read of the projected error at them is \(-\beta Ip\) and gives two independent coordinates as \(q\) varies: both zero would make \(Ip\) have double roots at \(0,a,t\) despite degree at most five. This requires at least two dimensions in \(M_{j+1}/W\). The same argument applies to terminal-zero spaces if the actual first reverse row is zero.

Thus \(d\) has at least six distinct actual support clocks and Vandermonde gives \(M_j=d\mathcal P_{j-2}(Y)\) for \(2\le j\le7\). Since \(M_2=\mathbb Rd\) is not clock-invariant, \(M_1=M_2\) is impossible by \(Y M_1\subseteq M_2\). Therefore \(E_{12}\) is full, allowing us to assert the *original* \(D_1=0\) and the same actual flag (the correction was trivial). As \(M_7=d\mathcal P_5(Y)\) kills scalar polynomials through degree six, the true numerical \(d\)-pools annihilate scalar degrees zero through eleven. They are either identically zero or have at least 13 distinct nonzero pools. This is a dichotomy, not an exclusion of the zero-pool case. The old width-19 non-full proof used \(f_6=6\) to reach later contradictions; this width-20 edge has \(f_6=7\) and does not inherit those conclusions.

**Marked high incoming tight edge, \(e_6=14,e_7=16\).** Full \(E_{11}\), actual \(D_1=D_2=0\), \(c_s=1,\ A\mathbf e_s=0\) and \(\mathbf e_s\in E_7\) are already paid. The genuine terminal-zero \(M_j^0\) have dimensions \(1,2,3,4,5\) from \(j=3,\ldots,7\). Indeed \(M_j^0=M_j\) for \(3\le j\le6\) because of the \(E_7\) mark and the single later ordinary gains; \(M_7^0\) has dimension five by \(\mathbf e_s\notin E_6\). If the genuine cubic \(d=D_3\) had \(r=2,3,4\) support clocks, then \(d\mathcal P_{r-1}(Y)\) fills actual \(M_{r+2}^0\) and is invariant, in conflict with the just-proved two-detector test at its next unit step (grades four, five, or six). Thus the genuine \(d\) is either clock-local or supported on at least five distinct actual clocks. In the latter case \(M_j^0=d\mathcal P_{j-3}(Y)\), \(j=3,\ldots,7\), and its numerical pools kill degree ten; if live there are at least twelve. The single-clock cubic case is kept, not silently replaced by a cyclic reflected flag.

These are original necessary tests, with the width-20-specific added dimension accounted for at the true incoming forward rank. Non-full flags outside the tight quadratic edge, general \(C(2)\), and the actual feasibility of every width-20 regime remain open here.

## Replay

Both modes verify the exact input manifests and independently enumerate the integer rank windows and three terminal/defect branches. The grade identities, rank-plateau argument and real positivity proof above pay the necessary hypotheses; their meaning does not come from the finite census. No new Lean-native statement or width-20 impossibility is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
