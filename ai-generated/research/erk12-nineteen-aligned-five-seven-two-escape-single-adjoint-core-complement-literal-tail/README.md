# The complementary localized cubic has an exact five-site reverse tail

**Theorem.** In the aligned full-spread single-clock two-escape core chart, retain the [complementary localized cubic census](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-interior/README.md): \(\alpha=0,\delta=1\), the true terminal multiplier \(N_1\) is nonzero affine with shared interior root \(\xi\) of \(D_5\), and the first real reverse resonance break is there. Then the first reverse ordinary score at nonzero reflected clock is literal physical stage 18. Put \(x=(1+\xi)/2\).

* If \(\beta=0\), physical stages 15 through 19, in forward order, have clocks \((\xi,\xi,x,a,1)\), with \(a\) the forward \(h\)-clock. Stage 15 is the actual break; stages 15–17 are clean. This includes both \(\lambda=0\) and \(\lambda\ne0\).
* If \(\beta\ne0\), the same ordered five stages occur at the end except that the other \(h\)-active \(v\)-peer at \(a\) can be inserted between literal stage 18 and the break in **reverse** order, without changing the order of the two earlier third-adjoint scores. The actual break is stage 14 if that insertion occurs, and stage 15 otherwise.
* The actual row identity is \(gA=g(C-xI)\) in all three resonance alternatives, without a weighted reflection of the tableau. The first breaking row is proportional by a nonzero scalar to \(gA^2\).

At the forward end, stage 5 is clean and has \(w_5=c_2c_3^4/3\ne0\); its clock \(2c_3\) is neither \(\xi\) nor a root of \(F=XD_5\). At the scalar level, multiplying the ordinary measure difference from the fixed Lobatto rule by \(F/N_1\) gives exactly the third-adjoint measure weighted by \(T_2\) in \(Bw=\eta_0h+gT_2(c)\). In particular \(T_2(0)=0\). These are exact necessary conditions, not a full exclusion. The unrestricted real ERK12 interval remains **19–20**. Written original-coordinate proof and a small exact fixed-half check, not native Lean.

## 1. Count physical sites, not just scores

Use the three forms of the [actual reverse resonance theorem](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md). Normalize the reflected variable to \((1-c)/(1-a)\). In case I the earlier two independent \(g\)-scores are the new feature at normalized clock 1 followed by the first score at normalized 2. In II they are the first score at normalized \(1/2\) followed by the new feature at 1. In III they are the first scores at normalized \(y\) and \(z=2y\). Thus in original forward coordinates, the two earlier nonzero \(g\)-scores are at \(x,\xi\), in that reverse order. The \(g\)-score at \(\xi\) is not the failing repeat itself.

Before the break the unique continuing equations of that theorem allow nonzero \(g\) only on these two numerical labels. They apply also at physical rows with zero ordinary weight. All escaping raw cubic sites \(D\) lie strictly **before** the break in forward physical order, by the complementary census. The only other nonclean physical possibilities are literal stage 2, and the \(h\)-active nonclean peer or peers described in that census. Literal stage 2 precedes the break since there are at least four nonorigin \(D\)-sites strictly preceding it.

For clarity, let \(j\) be the first reverse nonzero ordinary score at nonzero reflected clock, equivalently the last original \(h\)-active position. The equivalence follows from the normalized exact quadratic primitive: before the first nonzero ordinary score its value is zero by strictness, and at that score it is \(-b_j/2\ne0\). The two earlier \(g\)-scores and the break all occur later than \(j\) in reverse order. At clean nonterminal sites other than the special repeated groups, each numerical label occurs once and its \(g\)-pool is nonzero, so each such site has a nonzero \(g\)-read. Consequently there are no other singleton clean labels between \(j\) and the break in reverse order, or before \(j\).

The exceptional clean groups do not leave additional zero-score slots. The two host peers in I/III are the earlier score at \(\xi\) and the failing repeat. In II with nonclean \(h\), its two clean host peers are the new feature and the failing repeat. In II with clean \(h\), the three clean host peers are \(j\), the new feature, and the failing repeat. In I with clean \(h\) the two clean peers at the distinct \(h\)-clock are \(j\) and the half-clock new feature. In III with clean \(h\), both peers on the distinct \(h\)-clock cannot precede the break in reverse order: the continuing profile has \(g=0\) at that clock, but its pool over the two clean peers is nonzero. One is \(j\), so the other is before the break in forward order. In the corresponding nonclean-\(h\) alternative, the clean \(h\)-clock singleton has nonzero \(g\)-read and hence cannot add an uncounted zero-score site. These counts concern clean **nonterminal** groups; the literal terminal is counted separately even if a numerical value 1 recurs.

Thus the literal terminal is the only site later than \(j\) in forward order: every possible nonclean site later than \(j\) was already excluded by \(D\)'s chronology, by being literal 2, or by being \(h\)-active. It follows that \(j=18\). After the break in forward order there are exactly four required sites: the earlier host score, the half-clock score, stage 18, and stage 19. The only possible additional site there is the second nonclean living \(h\)-peer when \(\beta\ne0\). If instead \(\lambda\ne0\), the other nonclean \(h\)-peer is literal stage 2, because the two nonzero \(d\)-peers are precisely the two living \(h\)-peers. A clean \(h\) was accounted for already. This proves both physical tail assertions.

In the normalized reverse equations, the established true grade-four identity is \(\widehat N\widehat g=k(Y-y_0 I)\widehat g\) with \(y_0\) the first \(g\)-score clock. The three source formulas for \(k\) are \(1/(3-2y)\), \(y/(3y-2)\), and \(y/(3y-2z)\), respectively. In the exceptional cases \(y=2,\ y=1/2,\ z=2y\), each equals \(-1\). Returning to original row coordinates gives \(gA=g(C-xI)\). The normalized new row \(\widehat N(Y-y_0 I)\widehat g\) is a nonzero scalar multiple of \(g(C-xI)A=gA^2\).

## 2. The first forward clean row cannot have the host clock

Use the [genuine forward first-five reserve](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-cubic/README.md):
\[
 t=c_3\ne0,\quad c_4=c_5=2t,\quad
 v_3=-c_2t^2/4,\quad v_4=c_2t^2,\quad
 Av=(tI-C)v,\quad w=A((C-tI)v),\quad w_5\ne0.
\]
The uniform square forces \(v_5=0\). If \(\lambda=0\), the \(d\)-support is just literal stage 2 by the complementary census. If \(\lambda\ne0\), the two \(d\)-peers have equal \(w\)-read, zero at stage 2, so stage 5 cannot be the other one. Thus stage 5 is clean and, since stages 3 and 4 have \(v\ne0\), its only prior \(d\)-peer is stage 2. The equation \(v_5=(Ad)_5=0\) gives \(A_{52}=0\). The equation \((Av)_5=0\) gives \(A_{53}=4A_{54}\). Finally \((Ac)_5=c_5^2/2\) gives \(A_{54}=t/3\). Therefore
\[
                         w_5=A_{54}t v_4=c_2t^4/3 .
\]
Stage 5 is not a host peer: the actual clean host peers occur in the above break/score groups, all at the tail (and the break is their earliest forward stage). The genuine marker at this clean nonterminal stage is \(F(2t)=w_5N_1(2t)\), so \(F(2t)\ne0\).

## 3. A Cauchy relation on just the ten clean labels

Let \(\nu\) be the ordinary measure with mass \(\sum_{c_i=y} b_i\) at \(y\), and let \(\nu_*\) be the fixed seven-node Lobatto measure satisfying the same moments through degree eleven. Let \(\gamma\) have masses \(\sum_{c_i=y}g_i\). The ten distinct nonterminal clean labels carry all its nonzero masses; the literal terminal and the nonclean sites have zero individual \(g\)-read. Write \(J_5=F/N_1\), which is a polynomial because the actual affine root is shared.

On every nonterminal clean site away from \(\xi\), the true marker gives \(w_i=J_5(c_i)\). The total ordinary mass at nonclean sites is zero after pooling. Indeed such sites are raw except for possible \(h\)-active peers, whose ordinary weights are proportional to \(h_i\) with a common factor by \(Bd=\lambda h\) or \(Bv=\beta h\), and the entire \(h\)-support is then nonclean. The same cancellation of nonclean \(Bw\)-pools follows from \(Bw=\eta_0h+gT_2(c)\), because \(g\) vanishes on nonclean. Therefore the measure
\[
                        J_5(\nu-\nu_*)-T_2\gamma
\]
is supported only at \(\xi,1\). Here the fixed atoms at all other Lobatto nodes vanish under multiplication by \(J_5\), and the pooled \(\eta_0h\)-measure is zero. The first seven moments of the difference vanish by the ordinary order (degree five plus six) and the paid \(g\)-moments (degree two plus six). The two-point Vandermonde thus gives the exact measure identity
\[
                        J_5(\nu-\nu_*)=T_2\gamma .
\]
The literal origin is clean and belongs to the ten nonzero pools, so its mass in \(\gamma\) is nonzero. Since \(J_5(0)=0\) and \(\xi\ne0\), we obtain \(T_2(0)=0\).

One useful further consequence uses the monic hull \(H_{10}\) of the ten clean numerical labels. The Cauchy transform of \(\gamma\) is \(\Gamma/H_{10}\) for some \(\Gamma\ne0\), by its moments through degree eight. Write \(J_5=XJ_4,\ T_2=XL_1\), with \(L_1\) of degree at most one. Taking transforms in the measure identity gives
\[
             \sum_y\frac{(\nu-\nu_*)(\{y\})}{X-y}
                  =\frac{\Gamma L_1(X)}{J_4(X)H_{10}(X)}.
\]
Multiplication by the polynomials commutes with these transforms here because all polynomial-quotient correction terms vanish by the same ordinary and \(g\)-moments. The expression allows cancellation if a fixed root of \(J_4\) is among the ten labels.

The half-clock \(x=(1+\xi)/2\) never equals a Lobatto node. For the five possible \(\xi\), reduction at good split prime 491 tests this claim with the exact polynomial \(D_5\) and its six simple roots after adjoining 0; 1 is checked separately. Hence the true clean half-clock score has \(w=J_5(x)\ne0\), an additional nondegenerate row for the remaining affine numerator \(L_1\).

## Replay

The symbolic portions are direct identities above. The Python standard-library check certifies the five fixed-half noncollisions at a simple split prime.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
