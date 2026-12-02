# Real DIRK14 M6 (1,2): exact local fourth norm, with the high signed local term retained

**Scope.** This gives a necessary low-degree polynomial law, not a
chronology exclusion. Use the original real ordinary order-14
width-19 [both-late nongrid chart](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-short/README.md)
and its true low scalar and signed comparators. Suppose the first four
nonzero weighted debuts in actual reverse order have distinct clocks,
with no off-clock ordinary-zero \(d\)-live exterior through the
fourth. Normalize the first clock to 1 (it need not be the first
proper clock). Their cubic ratios \(D=d/v\) are \(1/6,U,V,W\)
with \(U,V\ne0\). Write the other three clocks as \(b,c,s\)
and suppose the actual fourth signed pivot \(B_s\ne0\) below
has been separately earned. This packet does not assume where
the signed pair clock lies among the four, or constrain the clock
of any later exterior.

At \(1,b,c\), use the actual \(Nd=dH,N(yd)=dK_1\) and the ordinary
comparators through \(N(vy^4)=vy^5/5+dL_5\), with affine
\(H,L_4\) and quadratics \(K_1,L_5\) as in the
[original first-three formulas](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-no-prior-clock-locus/README.md)
§1. Their paid equations have no local term. On the four actual
nonzero weighted clock labels \(T=(1,b,c,s)\), denote the
ordinary positive-degree moment solutions to the four RHS
\((x^2/2,x^3/3,x^4/4,x^5/5)\) and
\((0,1,L_4(x),L_5(x))\) by \(m(x),g(x)\). Thus the actual normalized
fourth ordinary tap row, including its own diagonal and with no
appended donor, is \(m(s)+Wg(s)\). The actual
\(N((y-s)d)\) kills the own signed diagonal and gives
\[
 A_s+WB_s=0,\quad
 \begin{split}
 A_s&=\sum_{t=1,b,c}D_t(t-s)m_t(s),\\
 B_s&=\sum_{t=1,b,c}D_t(t-s)g_t(s)-(K_1(s)-sH(s)).
 \end{split}
\]
Thus \(W=-A_s/B_s\) by the separately checked pivot. The actual
*unfiltered* \(Nd\) at \(s\), retaining the true term
\(W(m_s(s)+Wg_s(s))\), independently gives
\[
 F_s=\sum_{t\in T} D_t(m_t(s)+Wg_t(s))-WH(s)=0.
\]
Let \(F_n\) be the exact reduced numerator of the actual third
\(Nd\) equation. Substitute the paid \(W\) into \(F_s\);
divide its reduced numerator by \((s-1)(b-s)s^3\), all proven
nonzero. The resultant in \(V\) of \(F_n\) and that quotient,
padded to degrees \((2,5)\), factors exactly, up to a nonzero
rational constant, as
\[
\begin{split}
 b^2c^{12}(b-1)^7(c-1)^{10}(b-c)^{10}(c-s)^4
 U^3(b^3-6U)^3(b-6U)(b^2-6U)^2 L(U)R(U,s)^2,\\
 L(U)=b^3(b-2)(c-1)-6(2b-1)(b-c)U .
\end{split}
\]
The actual distinct clocks and \(U\ne0\) remove only those
guarded factors. No leading-rate assumption is used in the
necessary determinant, and the replay also checks
\([V^2]F_n=-b(b-1)L(U)/12\) and the exact \(R\) coefficients.

For **fourth first copy, sole exterior between copies** one
can apply this law with \(s=z\) the pair clock and real
\(W=D_j\ne0\) by the
[zero-cubic exclusion](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-zero-cubic-interposed/README.md).
Indeed the two actual low signed pair equations additionally
give \((D_p-W)B_z+(X-z)d_XN_{p,X}/v_p=0\).
If \(N_{p,X}=0\), the adjacent stages \(p,X\) commute by
the actual triangular permutation argument (both directed
couplings vanish), placing the sole exterior after \(p\),
excluded by the [exterior-free fourth-prefix result,
case B](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-no-prior-late-tests/README.md).
Thus \(B_z\ne0\) in that actual placement, independently of
any high mean; \(A_z=-WB_z\ne0\) as well.

**The high difference is separate.** If \(X\) is then
between the two actual signed copies at \(z\), the true
high filter \(N((y-z)(y-X)d)\) has a local term
\(\lambda\ell\). It kills both copies and \(X\) as *source*
inputs, but the local output term is still present at the
copies. Subtract their normalized equations, using
\(\ell_j/v_j=\ell_p/v_p\) and \(D_p-D_j\ne0\); this
pays the defect \(g\) comparison. Removing that comparison
from the original individual \(j\) equation leaves
\[
 M_1-XM_0=\lambda\ell_j/v_j,\qquad
 M_i=\sum_{t=1,b,c}t^i D_t(t-z)m_t(z).
\]
In particular this proof does **not** solve for \(X\) by a
pure mean. It cleanly reproduces just the valid local
norm portion of the
[historical proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-fourth-copy-interposed-exterior-mean/README.md)
as an independent, byte-pinned arithmetic source. No withdrawn
manifest is an executable dependency.

Both exact modes reconstruct the degree-\((2,5)\) determinant
and coefficient table from independent cardinal/Gaussian
moment solves and resultant/subset expansion. No native Lean,
floating fit or stronger stage count is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

