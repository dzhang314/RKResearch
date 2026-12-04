# The marked C(2) fifteen-label DIRK14 candidate has a fixed Lobatto numerator

**Scope.** Take the real width-20 order-14 original rank case \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19\), satisfying \(C(2)\) and having fifteen distinct actual \(q\)-support labels. The [live support cap](../dirk14-width-twenty-marked-live-q-label-cap/README.md#2-with-c2-fixed-proper-clean-pairs-and-the-same-terminal-guard) pays fifteen singleton dirty nonterminal stages, four literal joint-zero ghost axes \(K\), no clean nonterminal stage, \(f_4=2,\ f_5=3\) or 4 with \(F_5\subset K\), and the clock-invariant part of \(F_6\) equal to \(K\). We determine the retained scalar/head bands, two exact rational numerator constraints, and two short chronology debts. Fifteen-label feasibility is not decided by this result.

Use actual grade one below tree order and \(D=L_7'/56\), \(S=x L_7'\), where \(L_7(1)=1\). A bar restricts to the nineteen original nonterminal rows; it does not assert the restricted tableau has any order. In particular the last original weight is not deleted. The paid terminal flag and \(C(2)\) give \(b_s=1/56\) as follows. Its actual terminal scalar profile \(H_s\in\mathcal P_7\) has \(H_s(0)=0,\ H_s(1)=1\) and is orthogonal to \(\mathcal P_5\) for \((1-x)dx\) by the grade-\((7,6)\) tests. The endpoint conditions are from the literal first and terminal pure vanishing (\(F_7=F_6+CF_6\)). Hence \(H_s=xD\) by uniqueness of the Lobatto derivative polynomial under \(x(1-x)dx\). Integrating this profile gives \(b_s=1/56\), using \(\int_0^1 x L_7'(x)dx=1\).

## 1. Retained bands and the rational head

The true single exit of \(F_6\) under the diagonal clock gives \(F_6=K\oplus w\mathcal P_1(c)\), \(F_7=K\oplus w\mathcal P_2(c)\) by the real symmetric clock compression. Choose \(w\) zero on the four ghost axes. After restriction, the true terminal representation \(\mathbf e_s=b_sS(c)+f_s\), \(f_s\in F_7\), gives
\[
                 S(\xi)=w_\xi R(\xi)
\]
on the fifteen singleton dirty clocks, for some polynomial \(R\) of degree at most two (rescale the head coefficient in \(f_s\)). In particular \(R\ne0\), and the head is nonzero on at least eight actual dirty labels, since \(S\) has at most seven roots. Also the scalar degree-seven contribution in \(\bar E_7\) reduces to \(\mathcal P_6+\bar F_7\) by that same terminal representation, making \(\bar E_7=\mathcal P_6(\bar c)\oplus\bar K\oplus\bar w\mathcal P_2(\bar c)\) by dimensions.

If \(C^3w\) folded into that \(E_7\) decomposition after restriction, its scalar part \(H\) would have degree at most six. The difference of \(H(c)\) from a genuine \(F_8\) vector is supported at the terminal alone (since \(Cw\) already belongs to \(F_6\)). Thus \(H(0)=0\) at the real first row and \(\int (1-x)H(x)P(x)=0\) for all \(P\in\mathcal P_4\), by the actual \(8+1+4=13\) tests. It follows \(H\) is a multiple of \(xJ_5\) for the degree-five Jacobi polynomial under \(x(1-x)dx\). This multiple is nonzero: otherwise the nonzero head on at least eight labels would force a monic cubic \(T_3\) to vanish at all those labels, since the supposed folding reads \(w T_3=H\) there. Compare with \(wR=S\); on fifteen labels and hence identically (degree at most ten) \(S T_3=H R\). The consecutive Jacobi polynomials \(D,J_5\) are coprime by their recurrence, requiring \(D\mid R\), impossible.

So the extra direction really exits at retained \(E_8\). All subsequent retained steps through \(E_{12}\) are unit, and their true annihilators \(q\mathcal P_{11-j}\) for \(7\le j\le11\) are noninvariant on fifteen clocks. Since the scalar \(C\)-extension of \(\mathcal P_6\) already lies in \(\bar E_7\), the same head direction propagates the actual bands
\[
            \bar E_j=\mathcal P_6(\bar c)\oplus\bar K
                            \oplus\bar w\mathcal P_{j-5}(\bar c),
                        \qquad 6\le j\le12 .
\]
In particular \(\bar E_6\) and full \(\bar E_{12}\) retain their actual dimensions; no scalar degree statement is claimed above the original order budget.

Moreover \(R\) and \(S\) are coprime. Otherwise for \(\xi\) a root of their monic gcd \(G\), the vector on dirty rows given by
\[
          \left(\frac{G}{x-\xi}\right)(c)
                  \left(\frac{R}{G}(c)\odot w-\frac{S}{G}(c)\right)
\]
is a nonzero element of \(\bar E_6\), after setting its ghost coordinates to zero (subtract genuine \(K\) coordinates). Its scalar term has degree six and its head multiplier degree at most one, so nonzero follows by the direct band. It is localized at a single dirty numerical clock. If that clock is absent it is identically zero; if present, the singleton has \(q_i\ne0\), contrary to \(q\) annihilating it. (Every root of \(G\) is simple and real since \(S\) has simple Lobatto roots.) Thus \(R(\xi)\ne0\) on every actual dirty label and \(w_\xi=S(\xi)/R(\xi)\).

## 2. Exact signed and ordinary spectral constraints

Let \(V(x)\) be the monic hull of the fifteen dirty clocks. The genuine pooled \(q\) moments through degree eleven and those of \(q\odot w\) through degree six give numerator degrees at most two and seven, respectively, over the barycentric denominators \(V'(\xi)\). The latter uses \(w,Cw\in E_6\) and \(q\mathcal P_5\) annihilating \(E_6\). The degree-nine comparison from \(wR=S\) at fifteen distinct points, followed by coprimality, gives a real polynomial \(T\) with
\[
          q_\xi=\frac{R(\xi)T(\xi)}{V'(\xi)},\qquad
             q_\xi w_\xi=\frac{S(\xi)T(\xi)}{V'(\xi)},\qquad
                          \deg T\le2-\deg R .
\]
This is the usual Lagrange leading-coefficient argument: on fifteen nodes the weights killing degrees through \(j\) have numerators of degree at most \(13-j\). Neither \(R\) nor \(T\) vanishes at an actual dirty clock.

The true \(b w,b Cw\in q\mathcal P_4(c)\) imply \(b w=qP_3(c)\) for some polynomial of degree at most three, by comparing the second multiplier with \(x\) times the first at fifteen labels. Thus \(P_3(0)=0\), because the actual first row is a singleton dirty origin with \(w=0\). Let \(B(x)=\sum_\xi b_\xi(1-\xi)V(x)/(x-\xi)\), with the sum over dirty rows, and let \(A_S(x)=\sum_\zeta \nu_\zeta S(x)/(x-\zeta)\) over the seven fixed roots of \(S\), where \(\nu_\zeta>0\) are their exact quadrature weights under \((1-x)dx\) through degree twelve. The associated rational moment functions \(B/V\) and \(A_S/S\) agree through \(x^{-13}\) at infinity by the genuine \((1-x)\) scalar order tests; the terminal value vanishes there, and the ghosts have zero ordinary weights. Their numerator difference consequently has degree at most eight. At each dirty node its value is \(b_\xi(1-\xi)S(\xi)V'(\xi)\), so
\[
                 B S-A_S V=(1-x)R^2 T P_3 .
\]
The equality holds as a polynomial identity by the degree bound and fifteen evaluations.

In particular \(A_S(\zeta)=\nu_\zeta S'(\zeta)\ne0\) at every fixed nonterminal Lobatto root, so \(T\) cannot vanish there: the identity would force that root to be an actual dirty clock, contradicting \(q_\xi\ne0\). The actual dirty clocks at fixed Lobatto roots are exactly the roots shared by \(P_3\) and \(S\). If \(P_3=0\), all contributing nonterminal weights sit exactly at the seven fixed Lobatto roots, and every other dirty row is b-zero. If \(P_3\ne0\), at most three of the fifteen dirty rows have zero output weights, since any such row must be a zero of \(P_3\). Both are necessary alternatives, not imposed signs or fixed clocks in the generic branch.

## 3. Two restrictions on actual forward chronology

Take the first three distinct proper nonzero physical clocks outside \(K\) (the only unmasked zero clock in this prefix is the literal first row). For \(p=x\prod_{j=1}^3(x-a_j)T_2(x),\ \deg T_2\le2\), put its mask values on the four genuine \(K\) axes and subtract them from \(p(c)\). The resulting actual input and its \(A\)-image are zero through the third proper debut, so the outside \(F_7\) values attainable there are \(-Jp(a_j)\). They have rank three by four double roots in degree at most seven. Consequently \(w\) is nonzero at each of those three rows, and none of their clocks is a fixed proper Lobatto root (because \(w=S/R\) off the masks).

Every ghost axis must appear before the third proper unmasked debut. Suppose the latest ghost axis were later. Its \(A\)-image belongs to the actual \(F_7\), and its three earlier unmasked entries are zero by causality. The outside trace is \(w\) times a quadratic, and those three earlier \(w\)-values are nonzero at distinct clocks, so the entire outside trace of that column is zero. Since this is the last ghost axis, its only possible nonzero entry in its own column lies at its own diagonal. Its ordinary weight is zero. Literal deletion of that physical row and column preserves every other rooted input and the order, producing an impossible nineteen-stage real tableau by the [original width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md). If \(f_5=4\), then \(K=F_5\) so its image lies in \(F_6\), with outside trace \(w\) times an affine polynomial. The same argument only needs the first two distinct proper unmasked debuts, and all four ghost axes must precede the second.

These are necessary restrictions on original physical order, not justification to permute or identify other physical rows. The fifteen-label case remains open.

## Replay

Both exact modes verify the fixed Jacobi derivative orthogonality, barycentric moment dimensions and no-common-root guards used in the written proof. No new native Lean theorem or general stage floor is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
