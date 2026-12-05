# Sharp unrestricted half-power residual decay at eight explicit stages

With the same coefficient cap \(M\) and maximum factorial-cleared order residual \(\delta\) as in the [sharp seven-stage theorem](../erk-near-order-seven-sharp-two-thirds), every real eight-stage explicit Runge–Kutta tableau satisfies
\[
                             \boxed{M\delta^2\ge K_8>0.}
\tag{1}
\]
No lower-order constraints need be exact. The [general constructive family](../erk-near-order-balanced-hermite-confluent/extensions/README.md) attains \(\delta=\Theta(R^{-1/2})\) under the cap \(M\le R\). Thus the unrestricted exponent is sharp at eight as well as five, six and seven.

The argument develops a general reduction of clock-limit geometries, followed by six short exclusions at order eight. It involves no numerical optimization and does not change the ordinary exact-order stage minima.

## 1. General reductions at the conjectured exponent

Let \(p\ge7\) and suppose along a sequence of real explicit \(p\)-stage tableaux that
\[
                   M^2\delta^{p-4}\to0.
\tag{2}
\]
Put \(q=\lceil(p-4)/2\rceil\); then \(M\delta^q\to0\). In particular \(\delta\to0\). We use the established uniform [tall-clock identity and leading-five estimates](../erk-near-order-general-linear), in the notation
\[
 \mathbf c=A\mathbf1,\quad C=\operatorname{diag}(\mathbf c),
 \quad (c_1,c_2,c_3,c_4,c_5)=(0,u,v,k,w),\quad
 \boldsymbol\beta_m^T=p!\,\mathbf b^TA^{p-m}.
\]
They give
\[
 |c_i(c_{i+2}-1)|=O_p(\delta(1+|c_i|)(1+|c_{i+2}|)).
\tag{3}
\]
If \(\delta/|u|\to0\), put \(\tau=\delta(1+|u|)/|u|\), and let \(B=(\beta_5)_5a_{54}\). Then \(c_j=1+O_p(\tau)\) for \(4\le j\le p\), and
\[
 \frac{M|uB|}{1+|u|}=O_p(M^2\delta\tau^{p-5});
\]
on this same large-ratio regime the left-hand side cannot tend to zero. If \(|u|\) were bounded away from zero along a subsequence, \(\tau=O(\delta)\) would contradict (2). Hence \(u\to0\). Unless all clocks after stage three tend to one, \(u=O(\delta)\) by the same large-ratio tail implication.

Take an extended-real limit subsequence of all clocks. As in the seven-stage theorem, (3) implies that each parity has initial zeros, then possibly a single nonendpoint, then ones. Nonendpoints can be infinite. If a parity has a nonendpoint, every endpoint in that parity is regular (within \(O(\delta)\) of its limit). Otherwise only the last zero and first one at a transition need be marked slow; their deviations have product \(O(\delta)\). In an all-zero or all-one parity, only the last zero or first one, respectively, is marked slow. Clock one is regular, and \(u\) can be marked regular whenever the preceding large-ratio implication applies.

Let \(e\in\{0,1,2\}\) be the number of nonendpoint clocks, \(P\) the number of slow transition pairs, and \(r_0,r_1\) the regular endpoint counts. Before optional extra regularity markings, \(r_0+r_1=p-2-P\). This is because each parity contributes either one nonendpoint, one unpaired slow endpoint, or a pair of slow endpoints. Write \(n_0,n_1\) for all endpoint counts (including slow nodes).

The ordinary degree-\((p-1)\) clock moments integrate polynomials up to error \(O_p(\delta)\) times their coefficient norm. Normalize every nonendpoint factor by \(1+|c_j|\) to allow unbounded limits. We obtain the following general exclusions.

* **No nonendpoints.** At a regular clock, the product of all other clock factors has constant-sign nonzero limiting integral. Its isolated value requires \(M\delta^{r_z-1}\prod_{j\text{ slow at }z}(|c_j-z|+\delta)\gtrsim1\). If \(r_1=0\), then \(r_0\ge p-4\) and this contradicts (2). Otherwise multiply the two endpoint requirements: the paired slow products contribute \(O_p(\delta^P)\), giving \(M^2\delta^{r_0+r_1-2+P}=M^2\delta^{p-4}\gtrsim1\), again impossible. Use the original regularity markings for this count.
* **Too many regular clocks.** If \(r_z\ge q+e+1\) for an endpoint \(z\), form the polynomial \((t-z)^q\) times all factors for clocks outside that regular cluster (normalizing the nonendpoint factors). Its degree is \(q+p-r_z\), leaving at least \(e\) extra degrees. Its moment, and its moment times any polynomial of degree at most \(e\), tend to zero by \(M\delta^q\to0\). The limiting polynomial is a fixed-sign endpoint density times the nonendpoint factors, of degree at most \(e\) after removing the endpoint density (infinite factors become constants). Multiplying by this remaining product itself gives a nonzero positive or negative integral, a contradiction.
* **One nonendpoint, two critical means.** A regular cluster with \(r_z-1\ge q\) requires the degree-\((p-1)\) isolated clock mask to have zero limiting integral. For a single nonendpoint with limit \(a\), this forces \(a=n_0/p\) at zero, or \(a=(n_0+1)/p\) at one, by beta integration; an infinite limit cannot make either integral zero. If both endpoint counts satisfy \(r_z-1\ge q\), the two required means are different.

The next exclusion uses triangular structure rather than just root quadrature.

**Prefix Newton lemma.** Suppose \(c_1,\ldots,c_m\to0\) for \(m\ge3\), while the next clock \(a_0=c_{m+1}\) is bounded away from zero, possibly unbounded. Then
\[
                     M\left|u\prod_{i=3}^m(u-c_i)\right|\gtrsim1.
\tag{4}
\]
Consequently if \(u\) is regular and this zero prefix contains at least \(q+1\) regular clocks, (2) is impossible.

To prove (4), set \(\boldsymbol\gamma^T=\boldsymbol\beta_m^T\), \(\boldsymbol\alpha^T=\boldsymbol\beta_{m+1}^T\), so \(\boldsymbol\gamma^T=\boldsymbol\alpha^TA\). Their effective moment targets are the established unary-extension formulas
\[
     \boldsymbol\beta_j^T\boldsymbol\Phi_t(A)
       =\frac{p!|t|!}{(|t|+p-j)!\,t!}(1+O_p(\delta))\quad(|t|\le j).
\tag{5}
\]
The top masks in the \(m\)-clock prefix give
\[
                  \gamma_i c_i\prod_{2\le j\le m,\,j\ne i}(c_i-c_j)
                                  \to(m-1)!\quad(2\le i\le m).
\tag{6}
\]
All those clocks are eventually nonzero and distinct. Let \(P(t)=\prod_{i=2}^m(t-c_i)\), \(G_s(t)=(P(t)-P(s))/(t-s)\). The ratios \(\alpha_i/\gamma_i\) at those clocks agree exactly with the smooth rational function
\[
         r(s)=\frac{\boldsymbol\alpha^T C(C-a_0I)G_s(C)\mathbf1}
                 {(s-a_0)\boldsymbol\gamma^T CG_s(C)\mathbf1}.
\]
The polynomial part of the denominator tends at zero to \((m-1)!\) and has bounded coefficients. The numerator's coefficients are \(O_p(1+|a_0|)\). Since \(a_0\) is away from zero, the function and its first \(m-3\) derivatives stay uniformly bounded on a fixed small interval containing the prefix clocks, even if \(a_0\) is unbounded.

Interpolate \(r\) at \(c_m,c_{m-1},\ldots,c_3\) in that reversed Newton order. Each coefficient is uniformly bounded by the mean-value theorem for divided differences. Its basis polynomial \(g_\ell(t)=\prod_{j=\ell+1}^m(t-c_j)\) kills all output stages after \(\ell\). By triangularity
\[
 \boldsymbol\gamma^T g_\ell(C) A\mathbf e_2
 =\frac{\boldsymbol\gamma^T g_\ell(C)A
          [\mathbf c\prod_{j=3}^{\ell-1}(\mathbf c-c_j\mathbf1)]}
         {u\prod_{j=3}^{\ell-1}(u-c_j)} .
\]
The numerator is a bounded combination of moments of grade at most \(m\). Dividing by \(\gamma_2\) and using (6), each such term is \(O_p(|\prod_{j=\ell}^m(u-c_j)|)\to0\). It follows that \(\sum_{i=3}^m\alpha_i a_{i2}=o(\gamma_2)\). The last weight \(\alpha_{m+1}\) is bounded by its degree-\(m\) top mask (its denominator is comparable to \(|a_0|^m\), its moment bounded), even for unbounded \(a_0\). The second-coordinate equation \(\gamma_2=\sum_{i=3}^m\alpha_i a_{i2}+\alpha_{m+1}a_{m+1,2}\) now gives \(\gamma_2=O(M)\). Equation (6) proves (4). This extends the [earlier reversed-Newton argument](../erk-near-order-general-newton-collapse) to the general separated-prefix limit geometry; it does not require \(M\delta\to0\).

## 2. All remaining order-eight geometries

Now \(p=8\), \(q=2\), and we assume \(M\delta^2\to0\). Denote the last three clocks by \(x=c_6,y=c_7,z=c_8\). The even parity has four positions, the odd parity three, and the second clock tends to zero. There are 49 parity limit geometries: the exact enumeration and regularity markings are in the companion replay.

The exclusions of §1 eliminate 16 endpoint-only patterns, 19 patterns by excessive regular counts, seven more by the prefix lemma, and one more by the two incompatible critical means. In applying the prefix lemma, the second clock is regular in every eliminated case, checked explicitly. This leaves the following six, writing \(a,b\) for nonendpoint limits.

| Geometry | Regular zero indices | Regular one indices | Slow indices |
|---|---|---|---|
| `00a01111` | 1,2 | 5,7,8 | 4,6 |
| `00a01011` | 1,2,4 | 5,7 | 6,8 |
| `000a1111` | 1,2 | 6,7,8 | 3,5 |
| `00ab1111` | 1,2 | 5,6,7,8 | none |
| `00a01b11` | 1,2,4 | 5,7,8 | none |
| `00a0101b` | 1,2,4,6 | 5,7 | none |

In particular \(u=O(\delta)\) in every remaining case. The last three cases have two nonendpoints.

## 3. Some leading-five identities

We give their precise constants at \(p=8\). Put \(\boldsymbol\beta^T=\boldsymbol\beta_5^T\), and write
\[
 \mathbf d=A\mathbf c,\quad \mathbf g=A\mathbf c^2,\quad
 D=d_3=a_{32}u,\quad E=d_4=a_{42}u+a_{43}v,
 \quad B=\beta_5a_{54},\quad\chi=\beta^T A^2\mathbf d.
\]
The univariate powers of \(\mathbf c\) are entrywise. The [leading-five support identities](../erk-near-order-six-quadratic), with \(a=(\boldsymbol\beta^TA^2\mathbf c^2-u\boldsymbol\beta^TA\mathbf d)/\chi\to2\), give
\[
\begin{aligned}
 \chi&=Ba_{43}D\to1,\
 v(v-u)&=aD,\
 Bk(k-u)(k-v)&=6-16(u+v)+56uv+O(\delta(1+|u|)(1+|v|)),\
 BE(k-v)&=3-8v+O(\delta(1+|v|)),\
 a_{42}u(v-u)&=E(v-u)-a\chi/B .
\end{aligned}
\tag{7}
\]
The grade-five clock and mixed masks isolate
\[
\begin{aligned}
 \beta_5 w(w-u)(w-v)(w-k)&=\boldsymbol\beta^TC(C-uI)(C-vI)(C-kI)\mathbf1,\\
 \beta_5 d_5(w-v)(w-k)&=\boldsymbol\beta^T(C-vI)(C-kI)\mathbf d.
\end{aligned}
\tag{8}
\]
By (5), effective ideal moments integrate against density \(6720(1-t)^3\). The first mask uses moments \(\boldsymbol\beta^T\mathbf c^j\) for \(j=1,2,3,4\), with targets \(336,112,48,24\), and the second has target \(12-24(v+k)+56vk\). As in the seven-stage proof,
\[
\begin{aligned}
 \beta_5d_5&=\beta_5a_{52}u+\beta_5a_{53}v+Bk,\\
 \beta_5g_5&=v\beta_5d_5+Bk(k-v)+\beta_5a_{52}u(u-v),\\
 (w-k)\beta_5g_5+\beta_3(v-k)g_3&=8-16k+O(\delta(1+|k|)),\\
 \beta_3(v-k)g_3&=\frac{u}{a(v-w)}\boldsymbol\beta^TC(C-uI)(C-kI)(C-wI)\mathbf1 .
\end{aligned}
\tag{9}
\]
The last formula is used only when the divisor is nonzero. It follows from \(g_3=uD\), so the third-row contribution divided by \(1+|k|\) tends to zero if \(v\) stays away from one and \(w\to1\).

If \(x,y,z\to1\), the alternative effective row
\[
              \boldsymbol\beta'{}^T=6720\,\mathbf b^T(xI-C)(yI-C)(zI-C)
\tag{10}
\]
has the same limiting grade-five moments as \(\boldsymbol\beta\), and \(\beta'_5/\beta_5=\chi'/\chi\to1\) by their common unique-path factor. In particular, if all \(w,x,y,z=1+O(\delta)\), then \(\beta_5=O(M\delta^3)\).

There is also a general comparison useful if all final \(p-5\) clocks tend to one, and precisely one of them, say \(x\), may be slow. For arbitrary \(p\ge6\), use the analogous polynomial row
\(\boldsymbol\beta'=p!\mathbf b^T\prod_{j=6}^p(c_jI-C)/(p-5)!\).
Within the first five stages, \(Af(\mathbf c)\) for \(f(t)=t(t-u)(t-v)\) and \(A^2\mathbf d\) are both supported only at stage five. Their exact pairing identity is
\[
             \chi\,\boldsymbol\beta'{}^TAf(\mathbf c)
                       =\chi'\,\boldsymbol\beta^TAf(\mathbf c).
\tag{11}
\]
In the ideal integrals let
\(J(t)=t^4/4-(u+v)t^3/3+uvt^2/2\), \(X(t)=t^4/24\), and
\(T=6-2p(u+v)+p(p-1)uv\).
All the other final factors equal \(1-t\) plus \(O(\delta)\) coefficient errors, so the target difference in (11) is
\[
 (x-1)\frac{p!}{(p-5)!}\int_0^1(1-t)^{p-6}(J(t)-T X(t))\,dt
                             +O_p(\delta(1+|v|)).
\]
The integral with its prefactor equals \(2p[u+v-(p-1)uv]/(p-5)\) by beta integration. When \(u\to0\) and \(|v|\) is bounded away from zero, including unbounded \(v\), this coefficient has magnitude comparable to \(1+|v|\). Since the actual difference is zero, **the potentially slow final clock is regular**:
\[
                               x=1+O_p(\delta).
\tag{12}
\]

## 4. The three one-nonendpoint cases

**Geometry `00a01111`.** Here \(v\) has nonendpoint limit, and all final clocks \(x,y,z\to1\), only \(x\) potentially slow. Relation (12) forces \(x\) regular, so all four one-clocks are regular. This is already excluded by the excessive-regular-count argument in §1 with \(q=2,e=1\).

**Geometry `00a01011`.** Here \(k=O(\delta)\), \(w\to1\), \(v\) nonendpoint. The first mask of (8) shows \(\beta_5=O(1)\), including unbounded \(v\): its numerator is \(O(1+|v|)\) and its denominator comparable to that quantity. Thus \(B=O(M)\). The cubic in (7), divided by \(1+|v|\), has left side \(O(M\delta^2)\to0\), forcing \(v\to3/8\). But the zero cluster has three regular clocks and \(n_0=4\), hence requires the distinct critical mean \(v\to4/8\).

**Geometry `000a1111`.** Here \(v\to0\), \(k\) nonendpoint, \(w\to1\) potentially slowly, and \(x,y,z=1+O(\delta)\). The one cluster has three regular clocks and \(n_0=3\), so its critical mean forces \(k\to(3+1)/8=1/2\). The cubic in (7) gives \(B\to6/(1/2)^3\ne0\). The first mask of (8), the second mask, and (9) give respectively
\[
                   \beta_5\to0,\qquad
                   \beta_5 d_5\to0,\qquad
                   \beta_5 g_5\to0
\]
because their limiting numerators are \(24-48/2=0\), \(12-24/2=0\), and \(8-16/2=0\), and all necessary stage-five denominator factors are bounded away from zero. The full expansion \(\beta_5 g_5=\beta_5a_{52}u^2+\beta_5a_{53}v^2+Bk^2\) implies \(\beta_5a_{53}v^2+Bk^2\to0\), since \(u=O(\delta)\), \(\beta_5\) stays bounded and \(M\delta^2\to0\). Multiplying the first line of (9) by \(v\) shows
\[
                          \beta_5a_{52}uv\to12\ne0.
\tag{13}
\]

However, let \(F(t)=t(t-u)(t-v)(t-k)\), \(h=|w-1|+\delta\). The degree-seven ordinary masks
\[
 N_5=b_5F(w)(w-x)(w-y)(w-z),\qquad
 N_6=b_6F(x)(x-w)(x-y)(x-z)
\]
have difference exactly \((w-x)\mathbf b^TF(C)(C-yI)(C-zI)\mathbf1=O(h)\). The second isolated value is \(O(M\delta^2h)\), and \(F(w)\to1/2\). Equations (10) and the unique-path comparison thus give \(\beta_5=O((1+M\delta^2)h)=O(h)\). The tall-clock identity (3) gives \(|v|h=O(\delta)\). This bounds the left-hand side of (13) by \(O(M\delta^2)\to0\), a contradiction.

## 5. The three two-nonendpoint cases

Here every endpoint is regular. Let the two observed nonendpoint clocks be \(a_0,b_0\) and consider
\[
 f(t)=t^2(1-t)^2\frac{(t-a_0)(t-b_0)}{(1+|a_0|)(1+|b_0|)}.
\]
Its degree is six, and both \(f\) and \(tf\) have moments tending to zero, since both vanish at the two nonendpoints and are \(O(\delta^2)\) at all other clocks. The limiting normalized nonendpoint product cannot have degree less than two: otherwise its orthogonality to both 1 and \(t\) against \(t^2(1-t)^2\) would contradict integration of its square. Thus both nonendpoint limits are finite, and the monic quadratic with their roots is orthogonal to 1 and \(t\) against that density. The consecutive normalized moments of this density are \(1,1/2,2/7,5/28\), giving
\[
                         a_*+b_*=1,\qquad a_*b_*=3/14.
\tag{14}
\]
The roots are distinct and nonendpoint.

In each geometry `00a01b11` and `00a0101b`, the fourth clock is a regular zero and the fifth tends to one. The cubic and mask argument just used in `00a01011` again forces \(v\to3/8\). Neither root of \(t^2-t+3/14\) equals \(3/8\). This excludes both cases.

Finally, in `00ab1111`, the nonendpoints are \(v,k\), and all \(w,x,y,z\) are regular ones. By (10), \(\beta_5=O(M\delta^3)\to0\), and \(\beta_5a_{52}u=O(M^2\delta^4)\to0\). By (14), the second mask of (8) has target tending to \(12-24+56(3/14)=0\); its denominator stays away from zero, so \(\beta_5d_5\to0\). The first two lines and last two lines of (9) therefore give simultaneously
\[
             \beta_5g_5=Bk(k-v)+o(1),\qquad
             \beta_5g_5=\frac{8-16k}{1-k}+o(1).
\]
Using the cubic from (7), their limiting compatibility reads \((6-16v_*)(1-k_*)=k_*(8-16k_*)\). Equation (14) implies \(v_*=1-k_*\), so compatibility forces \(k_*=5/9\). This is not a root of \(t^2-t+3/14\) (its value there is \(-37/1134\)). Contradiction.

This exhausts the six remaining geometries, and hence every hypothetical sequence with \(M\delta^2\to0\). The infimum in (1) is positive. The already published constructive rate at order eight is the matching one, completing the sharp exponent statement.

## Verification

The exact replay independently checks the entire 49-pattern enumeration and regularity markings, symbolic support comparison and moment targets, general integral coefficient in (12), and every critical rational identity in the six final exclusions. The general, finite-case and limiting arguments above are mathematical proofs with exact arithmetic checks, not Lean-native certificates.

Independent mathematical review passed all five sections, including the 49-case classification and regularity flags, the separated-prefix Newton argument, the uniform treatment of unbounded clocks, the alternative-row comparison and all six residual exclusions. The exact replay passed independently.
