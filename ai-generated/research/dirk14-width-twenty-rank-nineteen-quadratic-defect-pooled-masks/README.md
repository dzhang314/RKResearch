# At rank nineteen the quadratic defect has at most three pooled masks

**Theorem (real, scoped).** Let an original real 20-stage ordinary lower triangular Runge–Kutta tableau satisfy the order-fourteen conditions, with true rooted grade ranks \((e_6,e_7,e_{11})=(13,14,19)\). Then its nonzero quadratic pure defect \(g=Ac-c^{\odot2}/2\) is supported on at most three numerical clocks. There are at most three classes of nonzero defect values, where a class consists of the physical rows having a specified clock and a specified nonzero value of \(g\). Each class indicator belongs to \(F_4\), and the ordinary weights sum to zero on each class. An individual weight on a defect row need not be zero. In addition, \(b\odot g\) is zero whenever the terminal defect is zero. No condition on the original terminal clock or diagonal is imposed, and no new overall stage bound follows.

Use grade equal to rooted tree size minus one, and the original numerical and pure spaces \(E_j,F_j\). Put \(M_j=\operatorname{Ann}E_{13-j}\) and let \(C\) be the physical diagonal clock matrix. The [forward and reverse rank theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) supplies \(f_3=2,f_6=6,f_7=7\), \(L_7(c)\in F_7\), \(F_7=F_6+CF_6\), and the bound three for the dimension of the maximal clock-invariant subspace \(U_f\) of \(F_6\). Here \(L_7\) is the shifted Legendre polynomial with \(L_7(1)=1\). If \(c_1=0\), the physical first row is zero, so its rooted weights and their scalar profiles agree at that row, contradicting \(L_7(0)\ne0\). Thus \(c_1=a_{11}\ne0\) and \(g_1=c_1^2/2\ne0\).

## 1. The genuine missing adjoint gives pooled cancellation

The order pairing of grades two and eleven gives \(b\odot g\in M_2\). By the [rank-nineteen support theorem](../dirk14-width-twenty-unmarked-rank-nineteen-adjoint-support-cap/README.md), \(M_2\) is contained in the actual invariant core \(U_r\) of \(M_6=\operatorname{Ann}E_7\). This is the only small-rank input used in the large-support argument. Since \(U_r\) is invariant under the diagonal clock, the restriction of any of its vectors to a single numerical clock belongs to \(U_r\) and kills the constant vector. Consequently
\[
                    \sum_{i:c_i=a} b_i g_i=0
                    \quad\text{for every numerical clock }a.    \tag{1}
\]
This is not the stronger identity \(b\odot g=0\).

## 2. At least six live clocks would give exact Gaussian pools

Write \(r\) for the number of distinct clocks with some \(g_i\ne0\). If \(r=4\) or \(5\), the corresponding \(r\) independent powers of \(g\) under \(C\) all lie in \(F_6\) and span an invariant subspace of dimension greater than three. Suppose instead \(r\ge6\).

The powers \(g\mathcal P_5(c)\) have dimension six in \(F_7\), where \(\mathcal P_j\) denotes ordinary polynomials of degree at most \(j\). If \(F_6=g\mathcal P_5(c)\) then \(F_7=g\mathcal P_6(c)\). Otherwise choose \(u\in F_6\setminus g\mathcal P_5(c)\). The identities
\[
 F_7=g\mathcal P_5(c)+\mathbb R u,\qquad (C-\rho I)u\in g\mathcal P_5(c)
\]
hold for some real \(\rho\), because \(Cu\in F_7\). In either case \(L_7(c)\) on each physical fibre away from at most one clock \(\rho\) is proportional to the restriction of \(g\) there. This includes rows where \(g=0\). Equation (1) therefore makes each pooled \(b L_7(c)\) zero away from \(\rho\), and its total sum is zero by the scalar moment identity. The pool at \(\rho\), if present, is thus also zero. All ordinary pools are the seven fixed Gaussian weights, positive at their seven distinct proper roots. This follows by ordinary polynomial moment uniqueness on those roots; any raw weights outside the mesh may still cancel.

To use a Gaussian label as a *clean physical pivot*, more is needed than positivity of its total pool. If all the nonzero \(g_i\) at such a label are equal to the same nonzero value, (1) forces the ordinary pool of its \(g\)-live rows to vanish. The positive total pool then supplies a physical row at that label with \(g_i=0\) and \(b_i\ne0\). The required constancy follows in each case below, possibly excepting one label. No positivity of the individual \(b_i\)'s is used.

## 3. The two original clean-pivot contradictions still apply

Use the [clean-prefix calculation](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md#2-an-exact-clean-prefix-rule). For an actual contrast \(Z\) vanishing on the \(g\)-live rows and equal to \(P(c)\) on the clean rows, multiply by the product \(Q_0\) of all earlier *active clean* clock factors, where active means \(P\ne0\) there. At the first actual row of a new active clean clock \(z\), the true input \(Q_0(c)Z\) is zero at all earlier physical rows. The pure commutator \(CA-AC-A^2\) then gives zero diagonal at that row, provided the pure grade at the output vanishes there. Its subsequent pure primitive identity on \(R(c)Q_0(c)Z\), within grade six, forces
\[
                             \int_0^z P(X)Q_0(X)R(X)\,dX=0.    \tag{2}
\]
The lower triangularity, pure error degree, and actual polynomial factors in this argument are unchanged; only the supply of clean physical rows needed re-establishing for rank nineteen.

* **Quadratic multiplier.** If \(g^2\in g\mathcal P_2(c)\), write \(g=P_2(c)\) on its live rows and use \(Z=P_2(c)-g\) in grade at most two. All seven Gaussian labels have clean physical rows by (1); at most two are roots of \(P_2\). Take the first physical active clean row whose clock \(z\) is neither zero nor the possible \(\rho\) of §2. The choice ranges over all physical rows, regardless of their weights or whether their clocks lie in \([0,1]\). By this firstness its earlier active clean labels can only be zero and \(\rho\). With at most one such label the multiplier \(R=P_2 Q_0\) in (2) would give the integral of a nonzero square over a nonzero interval. It fits the grade-six budget. Thus both earlier labels occur, and \(Q_0=X(X-\rho)\). The degree-two tests in (2) imply that \((X-\rho)P_2(X)\), after rescaling by \(z\), is proportional to
\[
                           R_3(t)=35t^3-60t^2+30t-4 .
\]
Indeed the three moments use the positive weight \(t\,dt\) on \([0,1]\), and the weighted scalar Gram is nonsingular. There is another active clean clock outside \(\{0,\rho,z\}\); choose the first physical row with any such clock \(y\), again without a restriction on range or weights. The prior active factors are exactly \(X(X-\rho)(X-z)\), so (2) with \(R=1,X\) requires common zeros at \(y/z\) of the primitives of \(t(t-1)R_3(t)\) and \(t^2(t-1)R_3(t)\). Their only common zeros are 0 and 1. This contradicts the new proper clock.

* **Nonquadratic multiplier.** Otherwise \(F_4=g\mathcal P_2(c)+\mathbb Rg^2\) has dimension four. Every next pure gain through grade seven is one; the clock step gives it, since an invariant \(F_j\) of these dimensions within \(F_6\) violates the invariant cap. Thus all pure profiles through grade seven vanish at every \(g\)-clean row. If \(g^2\in g\mathcal P_3(c)\), use the grade-three contrast \(P_3(c)-g\) from that multiplier. Otherwise \(F_5=g\mathcal P_3(c)+\mathbb Rg^2\) and \((C-\rho I)g^2=gP_3(c)\) for some nonzero polynomial \(P_3\) of degree at most three. Use \(P_3(c)-(C-\rho I)g\) in grade three. In both alternatives \(g\) is constant on the live entries of each clock, in the latter case except possibly at \(\rho\). At least six Gaussian labels have clean physical rows by (1). With at most three roots of \(P_3\), at least three of these proper labels are active. At the first active proper clean row the square in (2) would contradict the grade-six budget unless an active origin preceded it. Then \(Q_0=X\); using all degree-two tests gives the same weight-\(t\) cubic \(R_3\). At the next distinct proper active clean row, \(Q_0=X(X-z)\); the tests \(R=1,X\) give precisely the same two forbidden primitives.

These contradictions exclude \(r\ge6\). Thus \(1\le r\le3\).

## 4. Actual masks and the terminal condition

The [local-power proof for multiple clocks](../dirk14-width-twenty-unmarked-full-eleven-quadratic-masks/README.md#1-genuine-low-grade-powers-give-the-class-indicators) only uses the original clock support and the invariant pure cap, not any weights. At three clocks, the localized first and second powers force a single nonzero value at each. At two clocks, variation is possible on at most one; its localized first three powers leave at most two values there. The resulting one or two indicators per fibre are in \(F_4\), by their actual powers and interpolation. In particular if there are three classes then their indicators span \(U_f\).

At one support clock, three or more values would make \(g,g^2,g^3\) independent and invariant, filling \(U_f\). The grade bound for the moving band would give \(F_3\subset U_f\), so \(Ag\) would vanish on every clean row. The [first exterior chronological contradiction](../dirk14-width-twenty-unmarked-single-defect-clock-many-values-exclusion/README.md#2-the-first-exterior-row-contradicts-that-local-cubic) applies: there exists a row at a different clock, since the scalar moment Gram of degree one is positive definite. At the first clean row, all earlier rows have the initial clock \(a=c_1\ne0\), their common defect is \(a^2/2\), and \(Ag=0\) forces their tap sum to be zero. The clean row's own clock is then zero, so its positive-grade actual weights and scalar profiles both vanish, contradicting \(L_7(0)\ne0\). No assumption about the weights of the first or last row is needed for this exterior argument. One or two nonzero values at one clock give their indicators from \(g,g^2\) in \(F_4\).

Each literal indicator \(\mathbf1_{\mathcal C}\in F_4\) has zero ordinary sum against \(b\); its weighted covector \(b\odot\mathbf1_{\mathcal C}\) lies in \(M_4\) by the order pairing and in \(U_r\) by its single-clock support. Thus each class with any nonzero weight has at least two such rows, and these nonzero class covectors are independent. When there are three classes the pure band conclusions of the same local-power proof carry over, but its stronger assertion that a moving head can be cleared on the masks is **not** imported: pooled cancellation alone does not give that assertion.

Finally, the literal terminal weight is nonzero (otherwise trim it to a forbidden width-nineteen method). If \(c_s\ne1\), original \(D_1=0\) gives the nonzero terminal coefficient \(b_s(1-c_s)^2/2\) of \(D_2\), so \(M_2=\mathbb RD_2\) is terminal-live. If \(c_s=1\), the [terminal-mark stop](../dirk14-width-twenty-unmarked-rank-nineteen-terminal-mark-stop/README.md) likewise makes the line \(M_2\) terminal-live. Since \(b\odot g\in M_2\), it can be nonzero only when \(g_s\ne0\). Neither branch proves \(b\odot g=0\) from rank alone.

## Replay

The exact controls separately check weighted cancellation by class, the cubic and its primitive gate, and the physical clock-count budget in both branches. The pinned proofs supply the genuine rank and grade allowances used in the written argument. This is not an end-to-end Lean proof.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
