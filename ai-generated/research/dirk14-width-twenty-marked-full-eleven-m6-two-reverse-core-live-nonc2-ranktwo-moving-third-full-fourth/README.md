# M6-double, two reverse cores: rank-two moving third with full fourth refund

**Scoped theorem.** In the real ordinary twenty-stage order-fourteen tuple \((13,15,17,18,19,20)\), with two reverse invariant directions, live numerical \(q\)-pools, non-\(C(2)\), and \(\dim U_f=2\), the allocation
\[
                    F_3\not\subset U_f,\qquad U_f\subset F_4
\]
is impossible. We transfer the original cubic low-product gate of the [rank-one invariant-second proof](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-nonc2-rankone-invariant-second/README.md), with a different local multiplication grade budget. There is no assertion about missing fourth refunds or the invariant full-fourth case.

The ordinary head is invisible and its terminal polynomial is unanchored of degree seven, with seven distinct nonzero real roots and one as its ordinary grid. A moving third at rank two has a nonzero constant head coefficient by the true cap \(F_3\subset U_f+\mathbb Rh\). Choose the head lift to be precisely that genuine grade-three vector \(h\). Its true ordinary and signed products satisfy
\[
                        b\odot h\in M_3\subset U_r,\qquad
                  q\odot h=v+qP(C)\in M_7^0,\quad
                            v\in U_r,\quad \deg P\le3.
\]
Their local signed sums and exact rational transforms give \(H_s+SP=0\) by the prior low-product identity. In particular \(P\ne0\); here \(H_s\) is degree seven and \(\deg S\le4\).

We justify the genuine clean contrast on **every** clock. For localized \(r\in U_r\), \(rh\) annihilates \(E_4\) and is localized, because \(h\) is grade three and \(r\) kills \(E_7\). Its local trace is full \(\mathcal V_x=(U_r|_x)^\perp\) by \(U_f\subset F_4\) and the genuine head \(h\in F_3\). Thus \(rh\in U_r\); symmetry makes \(\mathcal V_x\) invariant under multiplication by \(h\). For any local \(u\in U_f\), the product \(uh\) has zero \(U_r\)-pairing by that invariance, zero \(q\)-pairing by the actual signed product above, and ordinary product \(buh=(bu)h\in U_r\) because \(bu\in U_r\) and multiplication preserves it. The local terminal-zero criterion therefore gives \(uh\in U_f\). These facts pay actual induced multiplication on each bilateral quotient fibre, including the second reverse-core clock.

The earlier causal-diagonalization argument now applies verbatim: the ordinary and signed covectors are left eigenvectors with eigenvalues zero and \(P(x)\) and are independent on every shared grid/head fibre. The induced multiplication is lower triangular, diagonalizable, and if its two distinct eigenvalues occur, a same-clock lower triangular shear diagonalizes it. Its clean zero eigenaxis has high head zero by ordinary invisibility, and the contrast \(\Theta=P(C)\beta-g\) vanishes on the head axis. If both eigenvalues are zero the contrast vanishes; the singleton roles follow from their nonzero ordinary or signed covector. Thus the actual numerical contrast is supported on clean base-live head-dead coordinates. Pairing its original local lift with \(b\) gives \(P(x)[b]_x\); because \(\deg P\le3\) and all seven proper ordinary grid weights are nonzero, some nonterminal proper contrast is active. Its first nonzero row has nonzero clock \(a\), with \(H_s(a)=0,P(a)\ne0\).

The omitted forward advance is now in \(F_5\), since \(U_f\subset F_4\), rather than in the smaller \(F_3\) of the preceding rank-one proof. This still pays the entire required commutator through grade six. Indeed the actual first primitive on the grade-three contrast has scalar part \(JP\) and an error which is the quotient of a vector in \(F_5\) (original error in \(F_4\), omitted advance in \(F_5\)). Its second advance is in the quotient of \(F_6\), since the omitted correction stays in \(F_5\). The clock-shifted scalar/marked input has grade four with its primitive error in \(F_5\). Hence \(CT-TC-T^2\) on the contrast belongs to the projected \(F_6\), by cancellation of the scalar primitive terms. At its first nonzero clean input this is zero, forcing the actual diagonal zero by the first-current square. For \(k=0,1,2\), the true clocked primitives of the contrast use \(F_{4+k}\subset F_6\), and the actual omitted advance remains in \(F_5\). Head zero at the first active row gives
\[
                               \int_0^a x^kP(x)\,dx=0 .
\]
Exactly as before, these three moments force \(P\) to be cubic with scaled shape \(L_3(x/a)\). The new identity \(H_s+SP=0\) makes **all three** of its roots roots of the actual \(H_s\). At the active root \(a\), \(P(a)\ne0\). The same exact moving-pencil quotient in §3 of the pinned rank-one proof would therefore share at least two scaled \(L_3\) roots, which its two verified arithmetic modes exclude. This completes the scoped theorem, without any \(F_7\) scalar-line or \(E_8\) assumption.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
