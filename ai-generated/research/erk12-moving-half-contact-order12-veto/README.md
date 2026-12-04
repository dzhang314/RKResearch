# The moving half-contact state-lift chart stops before ordinary order twelve

This result applies to a precise class containing the real 19-stage order-eleven tableau in the companion packet. It is **not** an exclusion of arbitrary 19-stage ERK12 methods.

Retain the nine-stage forward decoder scaled by \(1/2\) and the ten honest suffix stages with the earlier unit at index 3, the penultimate half at 8, and the terminal unit at 9 (zero-based). Keep all eight other suffix labels distinct, off the forward contacts, with live weights, and retain the exact eleven-node scalar quadrature rule and \(\int XN=-1/9513504\) of the state-lift construction. The first two suffix adjoints are the companion chart's \(q_0=b_S(I-C)\) and \(q_1=b_S(I-C^2)/2\) except for the causal half-contact discrepancy; the contact row kills \(H_9\). The two true \(H_6\) states are \(K\) times polynomials of degree at most four on the first eight suffix positions, as in that state-lift branch. There is no prescription of the other moving clocks, strict suffix taps, or their signs.

## Order twelve first forces a constant-cardinal half-contact

Write \(E^\mathsf T\) for late-half minus forward-half evaluation. The full first marked residual \(b^\mathsf TCA-b^\mathsf T(I-C^2)/2\) equals \(b_8E^\mathsf T/8\), by the exact decoder contact and the allocated half mass. This coefficient is nonzero, and the order-twelve rooted identities would force \(E^\mathsf T F_t=0\) through tree size ten.

Let \(N_8\) be the nodal polynomial of the first eight suffix clocks. Since \(B_8\) annihilates \(H_9=K\mathbb R[X]_{\le5}\), its taps have the form
\[
 B_{8,j}=\frac{\ell_0+\ell_1c_j}{K(c_j)N_8'(c_j)}\quad (0\le j<8).
\]
For each \(h\in H_6\), the required half equality at tree size ten includes an outer unary extension of the host with source \(t\) and two additional leaves. Its actual half difference is proportional to \(B_8 C^2 B h(c)\). Indeed the forward polynomial discrepancy from the exact \(C^2 I h\) term vanishes at the three decoder contacts and lies in \(H_9\), so the contact row kills it. This is genuinely an original rooted comparison, including each shape representing \(h\).

If the actual source state is \(Bh(c)_j=K(c_j)p_h(c_j)\) for \(j<8\), the comparison becomes
\[
 \sum_{j<8}\frac{(\ell_0+\ell_1c_j)c_j^2p_h(c_j)}{N_8'(c_j)}
 =\ell_1[p_h]_{X^4}.
\]
This is the ordinary interpolation identity for the leading coefficient in degree seven. The two degree-four coefficients cannot both vanish. The primary state \(h=K\) has leading Cramer numerator a nonzero multiple of \(264t^3-462t^2+217t-16\), where \(t=c_0\). For the companion source \(K[(4X-1)^2-(4t-1)^2]\), use the vanishing first two receiving sites and its degree-four scalar moment compatibility \(G_4\). The replay takes the resultant in \(c_1\) of this moment determinant and the companion leading Cramer numerator, and verifies it is coprime to the primary cubic. Thus some leading mode is nonzero and \(\ell_1=0\). The remaining cardinal row is nonzero, since its last tap is fixed and live by \(q_0,q_1\) and causality.

## Original H7 states give a pure scalar sieve

For \(h\in H_7\), the half comparisons through size ten give \(B_8Bh(c)=B_8CBh(c)=0\), from one-level hosts with no leaf and with one extra leaf. The contact now has constant cardinal numerator, so \(Bh(c)_j/K(c_j)\) on the first eight nodes is given by a polynomial of degree at most five.

Set \(t=c_0,\ y=c_1,\ w=c_2\), and let \(a,b,c\) be their elementary symmetric functions. Put \(h_0=K(X-t)(X-y)\), \(h_1=Xh_0\), and \(D_*=h_1-wh_0=K(X^3-aX^2+bX-c)\). For either \(h_0\) or \(h_1\) the first three receiving values are zero by strictness. Hence the first eight state values are samples of \(D_*Q_2\), \(\deg Q_2\le2\). The half receiving value is zero, and the terminal unit can add one scalar correction. The first five actual state moments are \(\int X^s I h\), \(0\le s\le4\). Subtract consecutive moments to remove the terminal correction. Because scalar quadrature is exact through eleven and has degree-12 defect \(\sigma=\int XN\), the resulting four equations have coefficient matrix
\[
 M_{rj}=\int (1-X)X^{r+j}D_*+\sigma\,{\bf 1}_{(r,j)=(3,2)},
 \qquad 0\le r\le3,\quad 0\le j\le2,
\]
with right-hand side \(T(h)_r=\int(1-X)X^r I h\).

It suffices to impose the 4-by-4 determinant for \(h_0\), because the next condition also pays the state of \(D_*=h_1-wh_0\). This last source vanishes at all first three donors, so receiving row 3, the early unit, is zero as well. Thus its state additionally satisfies \(Q_2(1)=0\). All four 3-by-3 augmented minors vanish on the two coefficient columns \(M_{\cdot,1}-M_{\cdot,0}\), \(M_{\cdot,2}-M_{\cdot,1}\) with target \(T(D_*)\). These are actual necessary chronological equations regardless of degeneracy of a minor.

The remaining equation is the already required \(G_4(t,y)=0\) for the companion \(H_6\) state. Use its determinant form, with denominators cleared. Since \(t,y\) are the roots of \(T^2-(a-w)T+(b-aw+w^2)\), reduce this determinant modulo that quadratic and take its norm. The norm vanishes for the actual ordering, so no ordering is assumed in this step.

## Exact scalar contradiction

The verifier performs the rational elimination of these polynomial equations, with the cubic equation for \(w\). It certifies
\[
\begin{split}
 Q(a)&=66a^4-396a^3+876a^2-846a+301=0,\\
 b&=(11a^2-22a+14)/11,\qquad
 c=(a-1)(11a^2-33a+25)/11 .
\end{split}
\]
In fact the initial eliminant is \(Q(a)^2\); only its zero set is used. The verifier then checks the exact polynomial identity modulo \(Q(a)\):
\[
 66(X^3-aX^2+bX-c)(X-(2-a))=W(X),
 \qquad W(X)=66X^4-132X^3+84X^2-18X+1 .
\]
Thus \(W(t)=0\) for the first donor \(t=c_0\). This contradicts the primary actual \(H_6\) state fit. Its first four scalar moment comparisons have determinant a nonzero constant times \(W(t)\), while replacing its last column by the true target yields a nonzero constant times \(264t^3-462t^2+217t-16\). Those polynomials are coprime. A consistent singular system cannot have a nonzero such replacement determinant. This contradiction does not assume that the primary fit was invertible.

Replay with Python and SymPy. Computation is exact rational polynomial arithmetic; the separate modular experiments are not used. The conclusion closes this moving half-contact architecture with its reconstructed \(H_6\) states, not unrelated layouts, other unit chronologies, or unrestricted real 19-stage tableaux.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python3 -B replay.py | cmp - replay.receipt.txt
