# Generic live explicit fifth: no sixth without a proper repeated interposition

**Standalone causal obstruction.** Let \(T\) be a real lower triangular array with literal first origin of zero head and a head vector \(h\), in its actual physical order. Suppose the genuine scalar/head laws
\[
                   Tp-Jp\in h\mathcal P_2\quad(\deg p\le6),
                  \qquad Th,T(Ch)\in h\mathcal P_2
\tag{1}
\]
hold for actual clock evaluations and \(Jp(X)=\int_0^X p(x)\,dx\). Assume an uninterrupted physical prefix consisting of the literal origin and five distinct nonzero clocks, all five proper heads live, with the fifth diagonal zero. Suppose a sixth distinct proper clock exists, and the only possible additional physical row between those fifth and sixth proper debuts is a numeric origin with nonzero head. Then the array is impossible.

This is a **generic** sixth obstruction: it does not require a fixed rational numerator/denominator of the head, sign restrictions, or a live sixth head. Its exact cross identity below eliminates the sixth even without using a separate fixed-head polynomial at that stage.

**Main application.** The entire real \(C(2)\) fifteen-live nonterminal \((13,15,19)\) five-ghost chart is now excluded. The [census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md) already excludes the first-dirty five-ghost option. For the literal-first-ghost option the [fixed-Legendre prefix](../dirk14-fifteen-live-first-ghost-fixed-legendre-prefix/README.md) gives the uninterrupted first five, first four live, fifth explicit; its [dead-fifth exclusion](../dirk14-fifteen-live-first-ghost-dead-fifth-exclusion/README.md) forces the fifth head live. Since all fifteen dirty labels are singleton, the only possible extra retained row before the sixth is a dirty at numeric zero; its head is nonzero. Hence the generic theorem applies. This completes that census cell, **not the other fifteen-live or unrestricted width-20 charts**.

## 1. Actual first-five moments and guarded head interpolation

Normalize clocks and \(T\) by the nonzero fifth clock, and use \(X\) for the normalized variable, so the fifth proper clock is one. Let \(t_1,\ldots,t_4\) be the other four proper clocks in their original chronology. The generic first-five divided-difference argument in §1 of the [explicit-fifth comparison](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-complete/README.md#1-an-explicit-fifth-forces-the-resonance-directly) uses only (1), the uninterrupted prefix, nonzero first-five heads and explicit fifth. It gives the common endpoint and reciprocal parameters. By the real Rolle and finite moment argument of §§1--2 of the [late silent analysis](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-late-exclusion/README.md), independently of its former fixed numerator, the actual normalized four- and five-node sums have moments
\[
          m_j=(2)_j/(2-\sigma)_j,\quad 0\le j\le6,\qquad
          n_j=(2)_j/(1-\sigma)_j,\quad 0\le j\le7
\tag{2}
\]
for \(\sigma\notin\{-1,0,1,\ldots,7\}\). The earlier proof obtains the seventh moment from the exact relation between the two barycentric sums, not an order-seven stage primitive. Their actual normalization factors are nonzero. Here \((a)_j\) denotes the rising factorial.

Write the monic four-node hull \(U=X^4+aX^3+bX^2+cX+g\), set \(l=(\sigma-7)a\), and let \(V=(X-1)U=\sum_{j=0}^{5}v_jX^j\). By the four-node orthogonality equations of (2) as verified in the fixed-Legendre prefix packet,
\[
 \begin{split}
 b&=\frac{12(l-10)}{(\sigma-7)(\sigma-6)},\\
 c&=\frac{12(3l-40)}{(\sigma-7)(\sigma-6)(\sigma-5)},\\
 g&=\frac{24(l-15)}{(\sigma-7)(\sigma-6)(\sigma-5)(\sigma-4)} .
 \end{split}
\tag{3}
\]
No positivity of the moment functional is required for this rational identity. Since all four clocks are nonzero, \(g=U(0)\ne0\) and \(l\ne15\). Also \(U(1)\ne0\).

The normalized five-node quadrature numerator is the degree-four polynomial
\[
             N(X)\coloneqq\sum_{j=1}^5 v_j
                                 \sum_{k=0}^{j-1}n_k X^{j-k-1}.
\tag{4}
\]
In fact at a node \(t_i\), its normalized five-node quadrature weight is \(N(t_i)/V'(t_i)\): apply the actual finite functional to its ordinary cardinal polynomial \(V(X)/(X-t_i)/V'(t_i)\). These five weights in the original recurrence are proportional to \(t_i/(h_i V'(t_i))\), and therefore all nonzero. Hence \(N(t_i)\ne0\) at **all five actual nodes**. After a common nonzero rescaling of the head we may assume \(h_i=t_i/N(t_i)\) at them. Rescaling leaves (1) unchanged.

Put \(K_4=(\sigma-7)(\sigma-6)(\sigma-5)(\sigma-4)\), \(K_5=K_4(\sigma-3)\), and define the fixed degree-four polynomial
\[
 \begin{split}
 Q_4(X)={}&120+240(\sigma-4)X+120(\sigma-5)(\sigma-4)X^2\\
           &+20(\sigma-6)(\sigma-5)(\sigma-4)X^3+K_4X^4 .
 \end{split}
\tag{5}
\]
The exact quotient identity from (3)--(5) is
\[
                     NK_5 Q_4
                    \equiv144\sigma(\sigma+1)(l-20)\pmod V .
\tag{6}
\]
It proves the necessary denominator guard \(l\ne20\) **before using any inverse depending on that factor**: if \(l=20\), evaluating (6) at the five actual clocks and using \(N(t_i)\ne0\) would make the nonzero degree-four polynomial \(Q_4\) vanish at five distinct clocks, impossible. Its leading coefficient \(K_4\) is nonzero by the earned \(\sigma\) guards. Therefore the ordinary scalar polynomial
\[
                        W(X)\coloneqq
        \frac{K_5}{144\sigma(\sigma+1)(l-20)}\,XQ_4(X)
\tag{7}
\]
has degree five, is zero at origin, and matches the actual head at all five proper nodes, by (6). This supplies a specialization-regular interpolant instead of an unguarded symbolic inverse.

## 2. No additional numeric origin before the sixth

Let \(f=XV\) (degree six). For scalar polynomials \(p\) with \(p(0)=0\), define
\[
                        R_p=\operatorname{rem}_V(NJp/X).
\tag{8}
\]
The three multipliers needed below are \(R_f,R_W,R_{XW}\); their degrees are at most two by (1) and the actual first-five zero-input comparisons, also checked by exact arithmetic. In particular the exact formula at zero is
\[
                    R_{XW}(0)=
                 \frac{4(l-15)}{21(\sigma-2)(\sigma-1)(l-20)}\ne0.
\tag{9}
\]
Its nonzero guard uses the actual nonzero proper clocks and (6).

Suppose an additional numeric origin with nonzero head occurs before the sixth proper debut. The compensated numerical input \(XW-Ch\) is zero at every earlier row and at this extra origin: at the proper nodes \(W\) matches the head exactly, and both terms vanish on both zero clocks. Its \(T\)-outputs there are zero by triangularity. By (1), the discrepancy for its scalar primitive \(J(XW)\) is quadratic times the actual head (degrees at most six). Its multiplier is \(R_{XW}\) by the five live proper comparisons. The primitive at the additional numeric origin is zero, so its nonzero head would force \(R_{XW}(0)=0\), contradiction. Thus the sixth proper row follows the fifth without this extra origin. If an earlier proper repeated row were allowed before the sixth, this argument alone would not justify the zero numerical prefix; that case is explicitly outside the standalone scope.

## 3. The generic undivided sixth identity

Let \(z\) be the sixth distinct nonzero proper clock, normalized as above, and \(\delta\) its actual diagonal, with no assumption on its head. The three numerical inputs \(f,\ W-h,\ XW-Ch\) vanish through the entire preceding retained prefix. Their true \(T\)-outputs at \(z\) are \(\delta f(z),\delta(W(z)-h_z),\delta z(W(z)-h_z)\). Their scalar discrepancies are in the quadratic band, by (1) and the actual first-head marks. At the five live nodes those multipliers are exactly the remainders in (8). Consequently
\[
 \begin{split}
 Jf(z)-h_zR_f(z)&=\delta f(z),\\
 JW(z)-h_zR_W(z)&=\delta(W(z)-h_z),\\
 J(XW)(z)-h_zR_{XW}(z)&=\delta z(W(z)-h_z).
 \end{split}
\tag{10}
\]
There is no division by the sixth head, the sixth diagonal, or any new scalar error multiplier.

Set \(B=XR_W-R_{XW}\) and \(G=J^2W\). The last two equations give \(G(z)=h_z B(z)\), by eliminating \(\delta\). Also the first and second imply
\[
                f(JW-h_zR_W)-(Jf-h_zR_f)(W-h_z)=0
\]
at \(z\). Multiply this identity by \(B(z)^2\) and use \(G(z)=h_zB(z)\). The polynomial
\[
        \mathcal C\coloneqq f(JW B-GR_W)B-(Jf B-GR_f)(WB-G)
\tag{11}
\]
must vanish at \(z\), even if \(B(z)=0\).

The exact generic identity, computed from (3)--(8) with ordinary polynomial integration and division, is
\[
 \boxed{\displaystyle
          \mathcal C(X)=
        \frac{5(\sigma-3)K_4^2}{10584\,\sigma(\sigma-2)(\sigma-1)^2
                           (\sigma+1)(l-20)^2}
                         X^4(X-1)^4U(X)^2 .}
\tag{12}
\]
Every factor in its constant numerator is nonzero by the inherited parameter guards; every denominator has been paid, including \(l-20\) by (6). All polynomial remainders in (8) are taken modulo the monic \(V\) and specialize regularly, since \(W,N\) have explicit coefficients with the stated unit denominators. Thus (12) applies to **every actual real allowed prefix**, not merely a generic one.

At the sixth distinct nonzero proper clock, \(z\ne0,1\) and \(U(z)\ne0\). The right side of (12) is nonzero, contrary to (11). This excludes the sixth without a fixed mesh identity \(Dh=H\), and even if the sixth head or diagonal vanishes. Together with §2 it proves the stated generic theorem.

## 4. Exact chart consequences and scope

In the first-ghost fifteen-live fixed-Legendre chart, the principal exterior array omits the other four literal axes in \(F_6\), so the true scalar errors through degree six and the marked head images lie in the quadratic band (1). The [prefix reduction](../dirk14-fifteen-live-first-ghost-fixed-legendre-prefix/README.md) pays the uninterrupted proper first five and explicit fifth; the [dead-fifth proof](../dirk14-fifteen-live-first-ghost-dead-fifth-exclusion/README.md) pays the fifth head live. The fifteen dirty labels are singleton; only the literal ghost origin could have a later dirty with that same clock, and such a later origin has nonzero head from \(H(0)=L_7(0)\ne0\) and its nonzero actual denominator. No proper repeat can intervene. Thus §2 pays the retained sixth prefix and §3 excludes it. At least fourteen distinct proper dirty labels are present, so this is impossible. Hence the entire literal-first-ghost five-ghost option of the fifteen-live census is now ruled out. The first-dirty five-ghost option was already excluded there. This completes that body of cases without narrowing the other remaining mask counts by assertion.

The generic argument also excludes a live-fifth prefix in another four-mask **singleton** chart whenever its actual first-five uninterrupted and explicit-fifth hypotheses and absence of a proper repeated interposition before the sixth are separately verified. It does not by itself exclude a dead fifth with a different numerator, a proper repeated interposition, the higher exterior rank bands, or another rank tuple. The unrestricted real DIRK14 stage lower bound is unchanged by this scoped completion.

## Replay

The shared verifier pins the generic five-node recurrences and the first-ghost debts. The short exact symbolic replay over \(\mathbb Q(a,\sigma)\) verifies (6), (9) and (12), with a second route using ordinary Euclidean quotient inversion and independent primitive integration. All specialized denominator guards used in the proof are explicit. No numerical root sampling or new native Lean theorem is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
