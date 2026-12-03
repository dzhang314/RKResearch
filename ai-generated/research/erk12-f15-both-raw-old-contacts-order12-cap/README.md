# Order-twelve obstruction when both early raw clocks are old

In the guarded F15 attachment with four further strict rows at \(a,b,w,1\), suppose that **both** \(a,b\) are literal contacts with distinct old evaluation labels. The actual order-twelve conditions are incompatible. The proof uses the original rooted discrepancies and three reflected moments; it applies also to signed masses, exterior clocks and zero pooled masses. It does not exclude arbitrary nineteen-stage tableaux.

## 1. Physical scope and required rooted comparisons

Keep the original F11 lower decoder and its four later old evaluations \(h,e,z,w\). Let \(K_5\) be the monic polynomial through the five original scalar labels, one of which is \(0\), and \(K_9=K_5(X-h)(X-e)(X-z)(X-w)\). These nine labels are distinct, none equals \(1\), and all nonzero old weights are at the nine actual evaluation rows. The four raw rows strictly follow them, with distinct clocks \(a,b,w,1\) and nonzero individual weights \(\lambda_i\). Both \(a,b\) belong to the eight old evaluation labels other than \(w\). The equal-clock old and raw rows are retained, not merged. The actual old and raw weights at any shared label may have zero sum. Write \(B_c\) for the pooled scalar mass, \(\widehat I\) for this actual scalar rule, \(I=I_1\) and \(I_X p=\int_0^X p(u)\,du\). Assume its exactness through degree eleven, already necessary by the ordinary bushes, and let \(\epsilon_{12}=\widehat I(X^{12})-1/13\).

Here are the exact other hypotheses on the source architecture (they are not generic assertions for fifteen-stage heads):

* For an original rooted input \(t\), let \(p_t=D\Phi_t|_{\rm old}\), the degree-at-most-eight polynomial of its true nine old evaluation values. Let \(f_t=\Phi_t|_{a,b,w}-p_t|_{a,b,w}\). The old unary acts as \(\operatorname{rem}_{K_9} I_Xp_t-L_t\) on the old evaluations. The correction \(L_t\) uses the two actual lower primitive columns and four actual high columns \(L_0,\ldots,L_3\); every column has degree at most eight. For high source \(F\in K_5\mathbb R[X]_{\le3}\), the linear high column is \(\operatorname{rem}_{K_9} I_XF\) minus a sum of actual strict \(h,e,z\)-to-later taps \(F(q)C_s\) with \(q<s\) in the listed old chronology \(h,e,z,w\). Here \(C_s\) is the true old cardinal at \(s\), and \(L_i\) corresponds to \(K_5X^i\). The degree-eight coefficient of \(p_t\) is the actual coefficient of \(L_3\) in the high correction for \(t\).
* The original raw rows attach the continuous degree-three raw cardinals \(\kappa_i\) with corrections \(V_i(L)-L(c_i)\), where \(V_i(L)=I(\kappa_i L)/\lambda_i\). Their strict raw-to-raw block is \(N\) and the literal old decoder baseline is \(I_{c_i}D-\sum_{j<i}N_{ij}\operatorname{ev}_{c_j}D\). Thus on the nonterminal slots
  \[
                      f_{[t]}=V(L_t)+N f_t .
  \]
  In general the formula has the extra \([X^8]p_t\,K_9|_{\rm raw}/9\), here zero on all three displayed slots. Also, adjoining one leaf to the same root gives \(f_{t+\mathrm{leaf}}=C f_t\), with \(C=\operatorname{diag}(a,b,w)\): multiplication and reduction by \(K_9\) agree at these literal old contacts.
* The true evaluations through size six are honest, with the actual size-six source contrasts spanning the two lower columns and no high contribution. The true safe inputs through size seven give the high span \(K_5\mathbb R[X]_{\le1}\) after lower subtraction. The true size-eight and size-nine bushes have respectively the next unit \(L_2,L_3\) coefficient with no larger high coefficient. These bushes have zero input discrepancies, since all their children are leaves. At least one true size-seven mixed input has \([X^8]p_t\ne0\). No stronger rank at size nine is presumed.

Use \(T=1-X\) and \(d_j=\lambda T^jN-\lambda T^{j+1}/(j+1)\) as raw covectors, restricted to \(a,b,w\) for \(j\ge1\). The terminal coefficient vanishes. Actual ordinary order twelve gives
\[
 \eta f_t=0\quad(|t|\le10),\qquad
 \rho f_t=0\quad(|t|\le9),\qquad
 d_3 f_t-\frac{13}{36}\epsilon_{12}[X^8]p_t=0\quad(|t|\le8),
 \quad \eta=d_1,\ \rho=d_2.                                    \tag{1}
\]
Indeed each is the original unary with \(T^j\) on the root minus the marked original input with \(T^{j+1}/(j+1)\). Its maximum size is \(|t|+j+1\). The ordinary exact values obey the same identity by integration. On the actual attachment the pure correction terms cancel because \(\lambda T^j V(L_t)=I(T^jL_t)=\widehat I(T^jL_t)\) for \(j=1,2,3\). The removable polynomial \(K_9\) is zero at all nonterminal evaluated labels, and \(T^j\) kills the terminal. The remaining primitive terms have the Fubini identity for \(I\); only at \(j=3\) can degree twelve appear, with leading coefficient \(-[X^8]p_t(1/9+1/4)\). Thus (1) is not a new independent set of imposed shape equations.

## 2. Every live support gives a common line at size nine

We prove \(f_t=0\) for all \(|t|\le8\), and that all true size-nine discrepancies lie in a single space \(H\) of dimension at most one. The third comparison in (1) on the live mixed input then gives \(\epsilon_{12}=0\).

The \(w\) entry of \(\eta\) equals \(-\lambda_w(1-w)^2/2\ne0\), because the only later raw clock is \(1\). For a support of size \(m\) on the three nonterminal slots, the first \(m\) marks \(\eta C^k f_t=0\), \(0\le k<m\), kill every component on that support by Vandermonde. They are available when \(|t|+m-1\le10\).

* **All three live.** The three marks kill \(f_t\) through eight. At size nine it lies in the common kernel of the independent \(\eta,\eta C\), a line.
* **Only \(w\) live.** The \(w\) component is zero through ten. The true lower inputs and safe bushes through size nine, followed by their actual unaries, force \(V_w\) to kill all six primitive columns. Hence the actual incoming \(\nu=(N_{w,a},N_{w,b})\) annihilates the earlier two entries of \(f_t\) through size nine. The identity \(\eta_b=0\) gives \(\lambda_w(1-w)N_{w,b}=\lambda_b(1-b)^2/2\ne0\). If \(\nu_a\ne0\), the one-leaf mark of \(\nu f_t=0\) kills both earlier entries through eight and leaves its line at size nine. If \(\nu_a=0\), both \(b,w\) are quiet through nine, the case below.
* **Only \(a,w\) live.** The two marks kill \(a,w\) through nine. The true lower inputs and safe bushes with their unaries through size ten force \(\eta V(L)=0\) on all six columns: those inputs have zero discrepancy and their stated lower/high spans are actual. Then \(\eta f_{[t]}=0\) for \(|t|\le9\) gives \(\eta_wN_{w,b} f_t(b)=0\). The same \(\eta_b=0\) identity gives \(N_{w,b}\ne0\), so every component is zero through nine.
* **Only \(b,w\) live.** The two marks give the quiet pair through nine.

It remains to show the assertion for a quiet pair \(b,w\) through nine. Here \(f_t\) is supported on \(a\) through nine; if either \(\eta_a\) or \(\rho_a\) is nonzero, (1) kills it. Suppose both coefficients are zero. Set \(A=1-a,\ B=1-b,\ S=1-w\) and \(M_{ji}=\lambda_jN_{ji}/\lambda_i\). The two actual \(a\)-column equations give
\[
 M_{b,a}=\frac{A^2(3S-2A)}{6B(S-B)},\qquad
 M_{w,a}=\frac{A^2(2A-3B)}{6S(S-B)}.
\]
They cannot both vanish since \(BM_{b,a}+SM_{w,a}=A^2/2\). The quiet unaries from the true lower and safe sources through size eight give \(V_b,V_w=0\) on the lower columns and \(L_0,L_1,L_2\). For one genuine mixed size-seven input write \(v_a=-f_t(a)/[X^8]p_t\) and \(U=\lambda_a v_a\). Its quiet unary then gives \(V_b(L_3)=N_{b,a}v_a,\ V_w(L_3)=N_{w,a}v_a\). Put
\[
 P_\star=\frac{K_9}{X-w},\quad G_\star=I_XP_\star-K_9/9,\qquad
 D_3=A^2((B+S)A/3-BS/2-A^2/4).
\]
The unit leading high combination from \(P_\star\) has **no** earlier old tap, because \(P_\star(h)=P_\star(e)=P_\star(z)=0\). Thus \(V_b,V_w\) give the same two values on \(G_\star\) as on \(L_3\). The third equation of (1) gives \(D_3 U+13\epsilon_{12}/36=0\).

To keep this an undivided comparison, put \(J(t,D)=ADt/2-(A+D)t^2/3+t^3/4\), \(U_w=B_w S P_\star(w)\),
\(D_b=B(b-a)(b-w)\) and \(D_w=S(w-a)(w-b)\). The actual continuous unnormalized \(b,w\) cardinal integrals of \(G_\star\) are
\[
 J(S,S)U_w-13\epsilon_{12}/36,\qquad
 J(S,B)U_w-13\epsilon_{12}/36,
\]
respectively. For example the first kernel comes from integrating \(T(X-a)(X-w)\) from the inner variable to \(1\), and factoring out \(T\). The primitive coefficient \(+1/4\) at degree twelve gives \(-\epsilon_{12}/4\) on replacing the scalar rule by \(I\). The subtracted \(K_9/9\) gives \(-\epsilon_{12}/9\), since its weighted polynomial has leading coefficient \(-1\) and zero true scalar sum. The **only** weighted atom of \(TP_\star\) is at \(w\); in particular both \(a,b\) are actual roots. The integrals are equal to \(D_bM_{b,a}U,D_wM_{w,a}U\). Substitution of the undivided third equation and \(D_3-D_bM_{b,a}=-A J(A,S)\), \(D_3-D_wM_{w,a}=-A J(A,B)\) yields a two-by-two system in \(-AU,U_w\), with determinant
\[
         J(A,S)J(S,B)-J(A,B)J(S,S)=-A^2 S(A-S)^2(B-S)/24\ne0 .
\]
Therefore \(U=U_w=0\), including when \(D_3=0\). Now \(V_b,V_w\) also kill \(L_3\), and their quiet unary on every \(|t|\le8\) implies \((N_{b,a},N_{w,a})f_t(a)=0\); at least one of those taps is nonzero. This finishes the line assertion in every case and proves \(\epsilon_{12}=0\). No individual weight or nonterminal clock difference removed a live pooled-mass or zero-adjoint branch.

## 3. Three actual reflected moments force three more dead scalar masses

Because \(f_t=0\) through eight, the actual lower and safe unaries give \(V(L_0)=V(L_1)=0\) on the three nonterminal slots. The size-eight bush unary has \(f_{[t]}\in H\), hence \(V(L_2)\in H\). The genuine mixed size-seven unary, with its nonzero \(L_3\) coefficient, then gives \(V(L_3)\in H\). This last use of rank is an original mixed tree, not a replacement virtual direction.

Use the invertible map from three actuator values to
\[
 {\bf m}(L)=\bigl(I(TL),I(T^2 L),I(T^3 L)\bigr).
\]
Its entries are \(\sum_i\lambda_i T_i^{j+1}V_i(L)\), \(0\le j\le2\), by actual four-cardinal interpolation. The nonterminal frame is invertible because the three \(T_i\) are nonzero and distinct and the three weights are nonzero. Let \(H'\) be the image of \(H\) in this frame. For a node \(c\) write \(t_c=1-c\),
\[
   k(t)=(t/2,t^2/3,t^3/4)^{\mathsf T},\qquad
   d(t)=(1,t,t^2)^{\mathsf T}.
\]
Then \({\bf m}(C_c)=B_c t_c d(t_c)\) by true scalar exactness, and
\[
 {\bf m}(I_XF)=\sum_c B_c t_c F(c)\,k(t_c)
\]
for the polynomials \(F\) used next, by Fubini and scalar exactness in degrees at most twelve. This uses the **continuous** primitive, not a guessed raw response. Also \({\bf m}(K_9)=0\), now using the earned degree-twelve exactness for its third entry.

Write \(R=K_5(X-h)\), \(P=(X-e)R\), \(P_\star=(X-z)P\). Strictness of the actual \(h,e,z,w\) taps gives precisely the following **necessary** conditions:
\[
 \begin{array}{rcl}
 {\bf m}(I_XP_\star)&\in&H',\\
 {\bf m}(I_XP)&\in&H'+\operatorname{span}\{{\bf m}(C_w)\},\\
 {\bf m}(I_XR)&\in&\operatorname{span}\{{\bf m}(C_z),{\bf m}(C_w)\}.
 \end{array}                                                    \tag{2}
\]
For the first line the correction is \(G_\star\) and \({\bf m}(K_9)=0\); for the second the only possible tap comes from \(z\) into \(w\); for the third only \(e,z\) can feed a later row, and \(R\) combines \(L_0,L_1\), which are both zero under \(V\). In the sums for these three primitives only \(w\), then \(z,w\), then \(e,z,w\) can occur, respectively. All listed nodal values are nonzero by distinctness. The elementary determinant
\[
                \det(k(s),d(s),k(t))=\frac{s^2t(t-s)^2}{24}
\]
is nonzero for \(s,t\ne0,\ s\ne t\). In particular \(k(s),d(s)\) are independent. Its sign plays no role.

If \(B_w\ne0\), the first line of (2) pins \(H'=\mathbb R k(t_w)\); the second line and the determinant force \(B_z=0\). The third line now puts the \(e,w\) primitive sum on \(d(t_w)\); the same determinant first forces \(B_e=0\) and then independence makes the live \(w\) contribution impossible. Hence \(B_w=0\). If \(B_z\ne0\), the second line alone now pins \(H'=\mathbb R k(t_z)\). The third line puts the \(e,z\) primitive sum on \(d(t_z)\), again forcing \(B_e=0\) and contradicting live \(z\). Thus \(B_z=0\) too. The third line then makes the single \(e\) primitive contribution zero, so \(B_e=0\).

Only \(0,1\) and five other distinct old sites can remain. The polynomial \(X(1-X)\prod_{c}(X-c)^2\), the product over those five possible sites, has degree twelve and zero actual scalar sum. Its continuous integral is strictly positive, even with exterior \(c\) or signed weights. This contradicts the earned degree-twelve scalar exactness. Neither a missing output mass at an old node nor equality of two old/raw clock labels was used as a physical row deletion.

## Replay

Python 3 and SymPy. The short symbolic replay reconstructs the true raw cardinals, the exceptional undivided two-recipient equations, and the reflected determinant before any factor division. The independent exact Fraction replay separately constructs the cardinals and integrates from several signed or exterior atoms, including zero clock, to check the physical moment frame, the determinant and the terminal vanishing polynomial. It is a functional identity replay, not a putative order-twelve tableau.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B rational.py | cmp - rational.log
