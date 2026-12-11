# M6-double, two reverse cores: non-C(2) invariant third with rank-three fourth

**Scoped theorem.** In the original real ordinary lower triangular twenty-stage order-fourteen tuple \((13,15,17,18,19,20)\) with two reverse invariant directions, live numerical \(q\)-pools, \(z=\dim U_f=2\), failure of \(C(2)\), and \(F_3=U_f\), the actual rank-three fourth is impossible. This completes the formerly surviving fourth \(U_f+\mathbb R Ch\) without an original anchored terminal or vanishing grade-seven exceptional scalar term. Other third/fourth ranks remain separate.

Use the [live profile](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-profile-dispatch/README.md) and [origin dispatch](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-rankthree-origin-dispatch/README.md). The common actual cap gives \(F_4=U_f+\mathbb R hL(C)\), \(0\ne L\in\mathcal P_1\). Ordinary coupling is necessarily invisible at rank two: \(b\odot h\in U_r\). The profile already excludes an anchored terminal, and §4 of the origin dispatch excludes \(L(0)\ne0\). Hence only \(F_4=U_f+\mathbb R Ch\), \(H_s(0)\ne0\) remains, with the actual terminal relation
\[
             e_s=H_s(c)+u_s+hS(C),\quad \deg H_s\le7,\quad
             H_s(1)=1,\quad \deg S\le4.
\]
The ordinary-invisible dimension equality in §1 of the origin dispatch gives eight represented ordinary grid nodes (one and all seven distinct roots of \(H_s\)), with exactly one clean residual direction at each of them and one further residual at every nonzero head-pool label. A head label not on the ordinary grid has exactly one residual coordinate. There are no other residuals.

Take the clock-local causal bilateral quotient and reinsertion \(Q,I\) along \(U_f\) inside \(U_r^\perp\), as in the common profile. Its actual lower triangular array is \(T=QAI\), base \(\beta=Q1\), head \(g=Qh\), with the local full independent pair trace \((\beta,g)\). Put \(w=Cg\) (on the retained clock matrix). Since \(U_f=F_3\), its genuine omitted advance is in \(F_4\). The true scalar rank-one primitive law is consequently
\[
                T(\beta p)-\beta Jp\in\mathbb Rw,\qquad \deg p\le3,
                 \quad Jp(x)=\int_0^x p(t)\,dt .
\tag{1}
\]
The marked column \(w\) is nonzero by the many distinct live head labels.

Apply the two-debut rank-one origin detector of §2 of the origin dispatch. There is a first base-live zero-clock row \(i\) before the second distinct nonzero base-live debut. The actual anchored scalar probe \(x(x-a)(x-b)\), for the first two such nonzero labels, gives a nonzero constant multiple of \(w\) equal to its base-weighted primitive on the entire prefix through the second debut. Thus on the prefix through \(i\), at every nonzero clock the head \(w\), hence \(g\), is a scalar-clock value times \(\beta\). In particular no zero-base row with nonzero clock precedes \(i\), because it would have both \(\beta=g=0\), violating the independent residual-pair construction.

The clock zero is **not** an ordinary grid label, since \(H_s(0)\ne0\). Its actual retained fibre therefore has just one coordinate (the detector's base-live \(i\)). The actual terminal equation there is \(H_s(0)\beta_i+S(0)g_i=0\), which forces \(g_i\ne0\) and \(S(0)\ne0\). At every coordinate through \(i\), the base is consequently nonzero, and \(g/\beta\) is a scalar function of its clock. There are at most two distinct clocks on this prefix, zero and possibly the first nonzero debut. Hence for **every** polynomial \(R\), the numerical input \(gR(C)\) agrees on the entire prefix through \(i\) with a scalar input \(\beta p(C)\) for an affine polynomial \(p\) (interpolate the actual two clock values). The same affine interpolation holds for every scalar input. The actual row at \(i\) annihilates all these inputs by (1), since its clock and \(w_i\) are zero. In particular
\[
                  (T(\beta p))_i=(T(gR))_i=0
\tag{2}
\]
for arbitrary scalar and marked polynomial degrees. This does not assume that the actual original physical row is zero.

Now use the genuine next bands \(F_5\subset U_f+h\mathcal P_2,\ F_6=U_f+h\mathcal P_3\). The actual marked lifts \(Ch,C^2h\) belong to grades four and five respectively, and the omitted \(U_f\)-advance is still in \(F_4\). Consequently
\[
\begin{array}{ll}
 T(\beta p)-\beta Jp\in g\mathcal P_2&(\deg p\le4),\\
 T(\beta p)-\beta Jp\in g\mathcal P_3&(\deg p\le5),\\
 T(Cg)\in g\mathcal P_2,\qquad T(C^2g)\in g\mathcal P_3.
\end{array}
\]
By (2) their multipliers vanish at the zero clock because \(g_i\ne0\), including the unanchored scalar inputs. They are therefore respectively divisible by \(x\). Together with (1), this pays exactly
\[
\begin{array}{ll}
 T(\beta p)-\beta Jp\in w\mathcal P_0&(\deg p\le3),\\
 T(\beta p)-\beta Jp\in w\mathcal P_1&(\deg p\le4),\\
 T(\beta p)-\beta Jp\in w\mathcal P_2&(\deg p\le5),\\
 Tw\in w\mathcal P_1,\qquad T(Cw)\in w\mathcal P_2 .
\end{array}
\tag{3}
\]
The genuine scalar moments survive the quotient (the omitted invariant directions have zero local ordinary pairing), so there are at least four distinct nonzero base-live clocks; indeed the eight ordinary grid nodes are all nonzero here. In §2 of the [width-independent four-debut obstruction](../dirk14-m4-two-core-chronology/README.md), these exact scalar/marked laws imply the required affine commutator on its cubic hull and quadratic commutator on degree four by expansion, and give exactly the selected compensated marked laws through degree five. That proof allows arbitrary zero-base and earlier repeated rows through its literal prefix dimension calculation. All of its hypotheses are therefore paid by (3). It excludes this array.

This closes the stated rank-three fourth. No grade-seven exceptional scalar coefficient, eighth-grade shape, raw single-stage weight sign, or global \(C(2)\) premise was used. The result is a scoped mathematical exclusion, not an unrestricted stage-floor increase.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
