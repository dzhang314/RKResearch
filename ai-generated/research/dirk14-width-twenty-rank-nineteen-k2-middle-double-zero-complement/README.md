# The middle-double origin reduces to two equal-clock pairs

**Theorem (real, scoped).** In the original real ordinary lower triangular 20-stage Runge–Kutta order-fourteen window \((e_6,e_7,e_{11})=(13,14,19)\), suppose zero ordinary weighted moving coupling, \(\dim U_r=2\), \(U_r\not\subset M_4\), and \((\dim M_4,\dim M_5)=(3,5)\). Assume that the complementary local line after projection of \(M_2\) is at reflected clock zero. Then the first retained weighted origin cannot follow two proper weighted witnesses. It also cannot occur in either earlier placement if the true terminal line has constant \(E_6\) profiles on its support; that agreement is automatic when the original terminal clock is different from one. Every surviving clock-zero complement therefore has original terminal clock one, and the terminal line has exactly four support rows on that clock, partitioned into two pairs with true agreement through \(E_8\) within each pair and zero raw weight sum on each pair. These two-pair cases and nonzero complementary clocks are not excluded.

The point is to control the additional local term at grade five. A real weighted origin with zero head cancels it in anchored comparisons. We first earn such a row in each chronology, then distinguish what can be transferred to the physical terminal trim.

## 1. Obtain an actual head-silent weighted origin

Use reflected physical chronology with \(Y=I-C\), reversed transpose \(N\), and actual grades \(M_j=\operatorname{Ann}E_{13-j}\). The [rank-three clock dispatcher](../dirk14-width-twenty-rank-nineteen-k2-rank-three-clock-dispatch/README.md) gives the true local line \(M_2=\mathbb R\mathbf q\), \(M_3=\mathbb R\mathbf q+\mathbb R\boldsymbol\eta_*\), and \(M_4=\mathbb R\mathbf q+\boldsymbol\eta_*\mathcal P_1(Y)\). In the present placement the true band cap and rank five give \(M_5=U_r+\boldsymbol\eta_*\mathcal P_2(Y)\). The first retained weighted origin is among the first three distinct retained weighted labels. All other weighted labels are the seven proper Gauss nodes.

Project only \(\mathbf q\), as in the [physical origin-prefix proof](../dirk14-width-twenty-rank-nineteen-k2-last-double-origin-prefix/README.md). Its eliminated pivot is the original terminal \(s\), the first reflected row. Write \(X,\mathbf v,\mathbf h,\overline{\mathbf r}\) for the retained clock, the shifted ordinary vector, the genuine head line, and the remaining local line. The retained operator \(N'=\pi_r NE_r\) is exactly principal, since \((NE_r\mathbf z)_s=0\). The retained origin weight block is a nonzero multiple of \(\overline{\mathbf r}\), so a genuinely weighted origin has a nonzero local entry there. Let \(a,b,c\) be the first three distinct proper weighted labels, with literal first retained witnesses.

If the first weighted origin precedes the second proper witness, its head is zero by the dispatcher: the cubic-primitive comparison using the actual input \(x(x-a)\) at that origin and at the first proper row has a nonzero constant error multiplier, so the zero-origin output forces its head zero. No extra \(M_5\) term is needed for this degree-two input.

Now suppose the first origin follows the first two proper witnesses but precedes the third. There is no weighted origin before either of those first two rows. Put \(\alpha=1-c_s\), \(\lambda=b_s/q_s\), and normalize the head by \(\mathbf h_0=-\lambda\pi_rN\mathbf q\). For the projected primitive error \(R(P)=N'(\mathbf v\odot P(X))-\mathbf v\odot JP(X)\), \(JP(x)=\int_0^xP(t)\,dt\), the exact identities \(D_1=0\), \(D_2\in M_2\) and clock locality give
\[
     R(1)=\mathbf h_0,\qquad R(x)=\alpha\mathbf h_0 .
\]
At the very first weighted row, with \(H_a=(h_0)_a/v_a\), these imply \((a-\alpha)H_a=-a^2/2\), so \(a\ne\alpha\) and \(\mathbf h_0\) genuinely spans \(\pi_rM_3\). Reading the constant line \(R(x^2)\) at that same row yields \(R(x^2)=a(4\alpha-a)\mathbf h_0/3\).

The preceding scalar values at the second proper witness are all from label \(a\). Sum its actual taps from repeated \(a\)-rows against their actual retained weights, and divide by \(v_b\) to obtain \(t_1\); let \(t_2\) be that witness's true diagonal. The inputs \(1,x,x^2\) give
\[
\begin{aligned}
 t_1+t_2&=b+H_b,\\
 at_1+bt_2&=b^2/2+\alpha H_b,\\
 a^2t_1+b^2t_2&=b^3/3+a(4\alpha-a)H_b/3 ,
\end{aligned}
\qquad H_b=(h_0)_b/v_b .
\]
The determinant is \(-(a-\alpha)(a-3b)(a-b)/3\). The exact Gauss-role check below guards \(a-3b\) and \(3a-b\) at split places (the actual seven roots are integral there and reduce bijectively), and \(a-\alpha\ne0\) was earned at the first row. Hence
\[
                 H_a=-\frac{a^2}{2(a-\alpha)},\qquad
                 H_b=\frac{b^2(3a-b)}{2(a-\alpha)(a-3b)}             \tag{1}
\]
are both nonzero. On \(P=x(x-a)(x-b)\), the genuine projected error is an affine head multiplier with **no** local term, since the original error is in \(M_4\) and the correction uses \(N\mathbf q\in M_3\). The scalar input is identically zero on the strict third proper prefix. If any origin row on that prefix had nonzero head, it would force the affine multiplier to vanish at \(0\). This requires \(JP(a)/(aH_a)=JP(b)/(bH_b)\). Using \(JP(a)=a^3(2b-a)/12\), \(JP(b)=b^3(2a-b)/12\), the difference of those ratios is
\[
                        \frac{(a-\alpha)(a^2-b^2)}{6(3a-b)}\ne0 .
\]
The last nonzero uses distinct positive Gauss labels, not a weight sign. This proves the required actual head-silent origin for the third placement too. In every remaining chronology there is now a physical weighted origin \(o_s\) in the strict third proper prefix with \(h_{o_s}=0\) and \(\bar r_{o_s}\ne0\).

## 2. Pay the later comparisons and exclude the third placement

The true primitive errors for scalar degrees three, four, five and six have retained budgets \(h\mathcal P_1,\ h\mathcal P_2+\mathbb R\overline r,\ h\mathcal P_3+\mathbb R\overline r,\ h\mathcal P_4+\mathbb R\overline r\), respectively. The true reflected commutator at degrees three, four and five has respective budgets \(h\mathcal P_2+\mathbb R\overline r,\ h\mathcal P_3+\mathbb R\overline r,\ h\mathcal P_4+\mathbb R\overline r\). These follow from the actual grades \(M_{m+1},M_{m+2}\) and the same projection corrections \(N\mathbf q,YN\mathbf q,N^2\mathbf q\) in \(M_4\). For degree one and two commutators the actual \(M_3,M_4\) budgets have no local term. On an anchored zero-prefix probe, the local coefficient of any such budget vanishes by evaluating at \(o_s\) once that row is in the zero prefix: the head is zero, the local entry nonzero, and both the primitive at zero and the numerical output vanish.

Consequently the [anchored origin-prefix argument](../dirk14-width-twenty-rank-nineteen-k2-last-double-origin-prefix/README.md) applies with precisely the following changes. The first two heads are nonzero by the **unchanged** degree-one/two commutators and the degree-one/three square comparisons. For the third proper refund and any head-live origin before that witness, the commutator on \(xV_2\) now has the extra local line, which \(o_s\) kills; so does the primitive on \(x^2V_2\) through the refunded third. Here \(V_j\) is the product of the first \(j\) proper clock factors. This preserves all three-root and anchored third-matrix steps and proves nonzero head at the third and head-silence at every origin before it. In the fourth-root argument the scalar probe \(xV_3\) now also has a local term, both for the strict fourth prefix and after refunding that diagonal. Its prefix through \(o_s\) is still zero, so this term vanishes in each use. The degree-four/five commutators and the remaining fifth/sixth scalar budgets are unchanged. In particular the **same** origin row kills the local term for all four final anchored probes. The checked Gaussian primitive guards and the 420-role rank calculation are unchanged. Thus before the fourth proper witness there is no head-only row, and every origin row there is head-silent.

In the third-origin chronology one can now use the [four-row third-origin matrix](../dirk14-width-twenty-rank-nineteen-k2-last-double-origin-third-exclusion/README.md). The repeat calibration on \(xV_3\) is legitimate because the added local scalar term is killed on the strict fourth prefix at \(o_s\), giving identical head-to-weight ratios on every weighted repeat of a proper label. The degree-four primitive and the marked \(N'(X\mathbf h)\) may each have an additional local term in \(M_5\), but at all four **proper** witnesses its entry is zero. Thus the four-row system, its leading calibration on the first two rows, and the causal rank-one first-column adjustment are identical. The independently pinned 840-role calculation excludes it. Neither statement asserts that the added term is globally zero on a general marked input.

## 3. The two earlier placements fold whenever the terminal profiles agree

The [forward fibre theorem](../dirk14-width-twenty-rank-nineteen-k2-zero-last-double-complete/README.md#3-every-fibre-already-has-its-grade-six-numerical-trace-at-grade-three) is stated for both \(M_4\)-rank-three placements up to the separate last-double step: \(E_6\) and \(E_3\) have the same physical trace on every clock fibre, and \(\dim(U_f\cap\ker\mu)\le1\) with this kernel genuinely contained in \(F_3\), where \(\mu\) is the weighted map to the complementary quotient. If the original terminal clock differs from one, its local part of \(U_r\) is just the \(\mathbf q\) line. The product \(\mathbf q\odot E_3\subset M_5\) by the \(3+8=11\) pairing; each such product is local, hence in that line. This earns the required profile agreement also in the present placement. More generally assume that agreement is earned, allowing the original terminal clock to be one.

The same support count as in the fibre theorem now applies: \(\mathbf q\) has two support rows if its clock differs from the complement, and at most three otherwise. In the three-row case the whole raw origin block is supported there, and the two retained rows on that support have nonzero opposite shifted weights. Put \(\mathbf d=N\mathbf q-\alpha\mathbf q\), zero at the original terminal. If nonzero, its retained restriction is a generator of the true head. If the first origin precedes the first proper witness, head-silence and no head-only rows make the earliest \(\mathbf d\)-live row the first proper witness. Then the actual ordinary suffix has two distinct shifted weighted clocks. If \(\mathbf d=0\) or this happens, the [true terminal trim](../dirk14-width-twenty-terminal-clock-local-annihilator-trim/README.md) preserves all elementary weights through order fourteen while deleting the original terminal, impossible at width nineteen.

Suppose instead that the first weighted origin \(o\) is after the first proper weighted witness \(a\) but before the second. The leading equations at \(a\) still give \(a\ne\alpha\); neither local direction is supported at \(a\), so its weighted source is a singleton, by the same local \(E_6\) relation argument as in the last-double theorem. Every strictly interposed row has zero retained weight and head. Outside the support of \(\mathbf q\) it also has zero original weight and local complement entry; hence its coordinate axis is in \(E_6\), and by the exact scalar Gram its zero weight makes it a pure axis. It belongs to \(U_f\cap\ker\mu\subset F_3\). There can be at most one such row \(j\), and at most one unweighted interposed \(\mathbf q\)-peer \(p\) by the support count above.

At \(o\) only the first **two** principal powers from source \(a\) are needed. To earn them, the scalar polynomial \(P=x/a\) selects the actual source on the prefix through \(o\), regardless of unweighted intermediate stages. The first primitive error belongs to \(\pi_r M_3\). The second, on that same input, is
\[
 N'R(P)+R(JP)\ \in\ \pi_r M_4 .
\]
This uses the true advancement of \(M_3\) and a projection correction in \(\pi_r M_3\). Both vanish at the head-silent origin and \(J^\ell P(0)=0\). Since the \(a\)-source is the singleton nonzero weight, we have \(N'_{o,a}=(N'^2)_{o,a}=0\). We do **not** assume the third-power zero from the other rank placement.

If the clean axis \(j\) occurs, \(A\mathbf e_j\in F_4\) and \(A^2\mathbf e_j\in F_5\); zero coupling gives \(BF_4,BF_5\subset U_r\), which is zero at the raw weighted singleton \(a\). In reflected indexing this gives \(N'_{j,a}=(N'^2)_{j,a}=0\), with the powers principal. The only possible two-edge path through \(j\) is thus zero, and the one through \(p\) is zero by the origin's second-power equation. If a three-edge path begins with \(j\), its first tap is zero. If it begins with \(p\) and then \(j\), the product of those two taps is the only remaining term of \((N'^2)_{j,a}\) after the direct tap is zero. It too vanishes. Thus there is no directed path \(a\to o\). Topologically reorder only the interval between these two physical rows, putting \(o\) first relative to \(a\). The original terminal and the true order are unchanged, and \(a\) was the only \(\mathbf d\)-live row in the interval. The same physical terminal trim therefore applies. This proves both earlier exclusions under the stated, now explicit profile premise.

## 4. Exact shape of the same-clock disagreement

Only the original terminal clock one can remain, with unequal \(E_6\) profiles on the support of \(\mathbf q\). They already differ in \(E_3\), by the fibre theorem. The true \(F_2\) is the one-dimensional quadratic-defect space (the candidate is non-\(C(2)\)); \(qE_2\) is local in \(M_4\) and hence proportional to \(q\). Thus its profiles are constant on the support. Take \(\mathbf f\in F_3\) nonconstant there. Since \(\mathbf q\odot\mathbf f\in M_5\) is local and not proportional to \(\mathbf q\), it and \(\mathbf q\) span \(U_r\). Their supports are in \(\operatorname{supp}\mathbf q\), so the whole original clock-one weight block \(\mathbf b_0\in U_r\) is supported there too. It is independent of \(\mathbf q\) because the retained origin weight is nonzero.

Write \(\mathbf q\odot\mathbf f=d\mathbf q+e\mathbf b_0\) with \(e\ne0\). Also \(B\mathbf f=g\mathbf q\) since \(BF_3\subset M_3\cap U_r\). For a row \(i\) in the support put \(x_i=b_i/q_i\). Then \(f_i=d+e x_i\) and \(x_i(d+e x_i)=g\). There are exactly two different \(x_i\) values, as \(\mathbf f\) is not constant and the equation is quadratic. Since \(\mathbf q\) and \(\mathbf q\odot\mathbf f\) both kill summation, the \(q_i\) sum is zero separately in each class. Thus each class has at least two rows and zero raw weight sum. Each class has equal \(E_3\) profiles (the extra \(F_3/F_2\) line is \(\mathbf f\)), hence equal \(E_6\) profiles. The annihilator on the support of this rank-two fibre trace has dimension at most two, because its local vectors are in \(U_r\). There are therefore exactly four rows, two per class. The two class differences lie in \(U_r\subset M_5=\operatorname{Ann}E_8\), giving the stated stronger within-pair agreement. Shifting by \(b_s/q_s\) cancels the complete terminal pair; the other pair retains two opposite nonzero weights. No folding of these different-profile pairs is asserted.

## Replay

Both exact modes guard the first-two Gauss denominators and the affine intercept for all 42 ordered pairs at each of three split primes, using the closed formula and a primitive two-by-two determinant. The pinned replays supply the anchored 420-role and unanchored 840-role calculations; they are not reimplemented here. The physical rank, error-band and chronology arguments establish the stated real scopes, not a whole-tableau Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
