# Correlation-preserving signed coefficient-conversion tail certificate

**Scope.** Fix an analytic autonomous vector field, an initial state, an explicit RK tableau and its known finite-precision stored coefficients. The objective here is to certify the stored-minus-intended exact mathematical **one-step** map, over a step interval, with a tail bound proportional to the coefficient perturbation. It is not an arithmetic roundoff model, an intrinsic error score, or a new application count. The previous signed local-tail certificate compares one method to exact flow. Merely subtracting two independent certified map enclosures generally destroys their common small perturbation factor.

## 1. Paired signed coefficients

Let the intended tableau be \((A,\mathbf b)\) and the represented tableau be \((\widehat A,\widehat{\mathbf b})=(A+u\dot A,\mathbf b+u\dot{\mathbf b})\), with \(u>0\). In the rounding application u is 2 raised to minus the significand precision, and the dotted coefficients are the actual scaled differences, not generic relative perturbations.

Fix y and write \(f(\mathbf y+\mathbf x)=\sum_{m\ge0}T_m(\mathbf x,\ldots,\mathbf x)\), where the symmetric multilinear coefficients include the Taylor factorials. Let \(g(w)=\sum_{m\ge0}\gamma_mw^m\) for nonnegative \(\gamma_m\ge\|T_m\|\), using the corresponding induced multilinear operator norms. Require g and its first two derivatives to converge on the arguments used below; a strict interior radius is sufficient.

Write the intended stage displacement as \(X_i(z)\) and its scaled change as \(V_i(z)=(\widehat X_i(z)-X_i(z))/u\). Both have zero constant term. The exact coupled formal recurrences are

\[
 \begin{aligned}
 X_i&=z\sum_{j<i}a_{ij}f(\mathbf y+X_j),\\
 V_i&=z\sum_{j<i}\left(\widehat a_{ij}\frac{f(\mathbf y+X_j+uV_j)-f(\mathbf y+X_j)}u+\dot a_{ij}f(\mathbf y+X_j)\right).
 \end{aligned}\tag{1}
\]

The scaled output difference is the same second row with output weights replacing the stage row. Compute the coefficients of (1) through degree N using pairs \((x,v)\) representing x and x+uv. Addition is componentwise and

\[
 (x,v)(y,w)=(xy,xw+vy+uvw).\tag{2}
\]

Thus ordinary truncated polynomial or analytic series operations retain the signed scaled difference directly, without subtracting two order-one numerical values. Formula (2) is multiplication in \(\mathbb R[\tau]/(\tau^2-u\tau)\); when u=0 it becomes ordinary dual-number differentiation. We take u=0 by continuity and use the directional derivative in (1).

## 2. Tail recurrence preserving the perturbation factor

Let \(P_i\) and \(D_i\) be the degree-N truncations of \(X_i\) and \(V_i\). For a vector series use the coefficient mass

\[
 \|Z\|_r\coloneqq\sum_{n\ge0}\|[z^n]Z\|r^n.\tag{3}
\]

At a fixed positive radius r, put \(s_i=\|P_i\|_r\), \(d_i=\|D_i\|_r\). Let \(E_i=X_i-P_i\) and \(H_i=V_i-D_i\). Their grades start at N+1. We construct certified e_i and h_i with

\[
 \|E_i\|_r\le e_i,\qquad \|H_i\|_r\le h_i.\tag{4}
\]

The following composited slope tail bounds depend only on the retained signed polynomials, not on the unknown tails:

\[
 \begin{aligned}
 B_i&\ge\|\Pi_{\ge N} f(\mathbf y+P_i)\|_r,\\
 M_i&\ge\left\|\Pi_{\ge N}\frac{f(\mathbf y+P_i+uD_i)-f(\mathbf y+P_i)}u\right\|_r.
 \end{aligned}\tag{5}
\]

For polynomial f these finite coefficients can be computed by (2) without rooted-tree enumeration. For analytic f, let \(s_i(z)=\sum_n\|[z^n]P_i\|z^n\) and likewise \(d_i(z)\) for D_i. Positive coefficientwise majorants for the two slope series in (5) are respectively

\[
 g(s_i(z)),\qquad d_i(z)g'(s_i(z)+ud_i(z)).\tag{6}
\]

Indeed, the exact coefficientwise bound of the scaled difference is \([g(s+ud)-g(s)]/u\), which is coefficientwise at most \(d\,g'(s+ud)\) by expansion in the nonnegative powers of u. Formula (6) avoids subtracting two close O(1) majorants. Its upper grade tail at r is obtained from its value at r minus its retained positive coefficients, with outward enclosures if necessary.

The composition estimates in coefficient mass are

\[
 \begin{aligned}
 \|f(\mathbf y+P+E)-f(\mathbf y+P)\|_r
 &\le g'(s+e)e,\\
 \left\|\frac{[f(\mathbf y+P+E+uD+uH)-f(\mathbf y+P+E)]-[f(\mathbf y+P+uD)-f(\mathbf y+P)]}{u}\right\|_r
 &\le g'(s+e+u(d+h))h+g''(s+e+ud)ed.
 \end{aligned}\tag{7}
\]

For the second estimate, first vary H at fixed P+E+uD. The scaled cost is bounded by the first derivative term. The remaining four-term mixed difference equals, after dividing by u,

\[
 \int_0^1\int_0^1 D^2f(\mathbf y+P+\lambda E+\mu uD)[E,D]\,d\lambda\,d\mu.\tag{8}
\]

The induced coefficient-mass derivative estimates follow by termwise multilinear expansion of the absolutely convergent Taylor series; the majorant argument is valid in the Banach space of vector series with finite mass (scalar coefficient convolution is submultiplicative). Bound the double integral by the second derivative term in (7). This is the crucial cancellation: every unscaled difference term retains u; no independent error bound for the two complete maps is added.

Define \(F_i\coloneqq B_i+g'(s_i+e_i)e_i\) and \(G_i\coloneqq M_i+g'(s_i+e_i+u(d_i+h_i))h_i+g''(s_i+e_i+ud_i)e_id_i\). The explicit row recurrence is

\[
 \begin{aligned}
 e_i&=r\sum_{j<i}|a_{ij}|F_j,\\
 h_i&=r\sum_{j<i}(|\widehat a_{ij}|G_j+|\dot a_{ij}|F_j).
 \end{aligned}\tag{9}
\]

Start both bounds at zero on the first stage. The majorant arguments are checked after each row, with \(s_i+e_i+u(d_i+h_i)\) inside the certified analytic radius. Induction also proves convergence of both actual stage series at r: the arguments for each earlier stage and their Taylor compositions have finite absolute mass; the explicit next row therefore does as well. No unknown full-series convergence is assumed in advance. The fact that multiplication by z shifts degree one gives (9) directly from (1), (5), and (7).

## 3. Signed enrichment

For polynomial f, use the complete finite polynomial

\[
 L(z)\coloneqq z\sum_i\left(\widehat b_i\frac{f(\mathbf y+P_i+uD_i)-f(\mathbf y+P_i)}u+
 \dot b_i f(\mathbf y+P_i)\right).\tag{10}
\]

Compute it by the paired arithmetic (2), combine all signed output coefficients before taking the norm, and retain the full polynomial. The actual scaled output difference equals L through grade N+1. Its remaining coefficient mass is at most

\[
 J\coloneqq r\sum_i\left[
 |\widehat b_i|\bigl(g'(s_i+e_i+u(d_i+h_i))h_i+g''(s_i+e_i+ud_i)e_id_i\bigr)
 +|\dot b_i|g'(s_i+e_i)e_i
 \right].\tag{11}
\]

Indeed, the omitted H correction and base E correction start in grade N+1 before the output z multiplication; the mixed E,D term starts in grade N+2. Hence for |h|<=r

\[
 \left\|\widehat\Psi_h(\mathbf y)-\Psi_h(\mathbf y)-uL(h)\right\|
 \le uJ(|h|/r)^{N+2}.\tag{12}
\]

In particular the desired exact conversion error is enclosed by evaluating one signed polynomial and a tail **proportional to u**. No true-flow reference is needed. For an analytic field retain (10) through any degree M>=N+1, and bound the additional omitted composed-polynomial tail by the grade >=M+1 tail of the positive series from (6) with z output and absolute weights. This has its own exponent M+1 and also carries u.

For bounded dotted coefficients and an intended-stage certificate with strict analytic margin, the retained D_i are uniformly bounded as u approaches zero (by finite paired recurrence); by induction so are h_i and J, since the majorants and their derivatives are continuous there. Thus (12) retains the correct O(u) dependence uniformly for small perturbations even if the intended local truncation error is many orders of magnitude larger. This does not assume round-to-nearest perturbations converge to one directional derivative: their scaled directions may vary with q. At u=0 the same finite coefficients and recurrence give the first directional sensitivity tail.

This result is most valuable when a reusable grade-resolved leakage certificate matters. At one fixed step, paired direct evaluation with rigorous coefficient enclosures may be simpler. The result is autonomous (or consistent time-clock augmentation), says nothing about independent clocks, and is entirely distinct from actual floating arithmetic/RHS evaluation errors. The following extension supplies that separate branch argument.

## 4. General implicit tableau: simultaneous supersolution

The formal recurrences (1) are meaningful with sums over all stages because every row has an outer z. Formal coefficient degree m depends only on stage degrees less than m; the unique stages of zero constant term and their scaled differences can therefore be computed through any finite degree for an arbitrary tableau.

Keep the definitions (3)–(7). Instead of the explicit forward recursion, suppose nonnegative proposed bounds \(e_i,h_i\) satisfy all the simultaneous inequalities

\[
 \begin{aligned}
 e_i&\ge r\sum_j|a_{ij}|
    \bigl(B_j+g'(s_j+e_j)e_j\bigr),\\
 h_i&\ge r\sum_j\left[
 |\widehat a_{ij}|\left(M_j+g'(s_j+e_j+u(d_j+h_j))h_j+
 g''(s_j+e_j+ud_j)e_jd_j\right)
 +|\dot a_{ij}|\bigl(B_j+g'(s_j+e_j)e_j\bigr)
 \right].
 \end{aligned}\tag{13}
\]

Assume the same strict analytic-radius margins. Induct on the largest degree m of the finite coefficient sums of the unknown tails, simultaneously for all stages. At m=N the tail masses are zero. To reach m+1, the stage equations require only the previous stage coefficients through m. Their partial remainders satisfy the proposed bounds by induction. Evaluate the corresponding absolutely convergent compositions of these finite polynomials using (5)–(7); the coefficient mass through m+1 in each next-stage remainder is at most the right-hand side of (13). Thus every finite partial sum satisfies the proposed bounds. Monotone convergence of the nonnegative coefficient sums yields convergent stage series at radius r and validates (4). Their analytic germs solve the stage equations since composition and the finite row sums preserve absolute convergence. The Jacobian of the stage equations with respect to their stage displacements is the identity at z=0, giving the unique analytic germs at the origin by the analytic implicit-function theorem. The same argument applies to u=0 for the derivative equations.

The output enrichment (10)–(12) then holds without change; its proof uses only the established tail bounds. This certifies the intended and represented **analytic branches continuing the zero-step stages**, not all distant implicit solutions, global uniqueness, or convergence of any implemented stage iteration. Existence of a suitable supersolution is a sufficient certificate; it is not a necessary condition for a well-defined branch at a larger step.


## 5. Real smooth fields: weighted pointwise tail variant

For explicit stages, a real Taylor version requires no convergence of the formal Taylor series. It suffices to have the indicated finite derivatives on certified real tubes. Write the physical step as \(H\theta\), where \(H>0\) and \(\theta\in[0,1]\), use the retained stage polynomials P_i,D_i through degree N obtained from the local smooth Taylor coefficients, and let e_i,h_i now denote bounds satisfying

\[
 \|X_i(\theta)-P_i(\theta)\|\le e_i\theta^{N+1},\qquad
 \|V_i(\theta)-D_i(\theta)\|\le h_i\theta^{N+1}.\tag{14}
\]

Let \(F_i(\theta)=f(\mathbf y+P_i(\theta))\) and \(G_i(\theta)=[f(\mathbf y+P_i(\theta)+uD_i(\theta))-f(\mathbf y+P_i(\theta))]/u\), with the directional derivative at u=0. Through any degree M>=N, their Taylor polynomials can be obtained by (2). Crucially, a real Taylor remainder for G_i need not be bounded by subtracting two unscaled remainders. It can be bounded using

\[
 G_i(\theta)=\int_0^1 Df(\mathbf y+P_i(\theta)+\lambda uD_i(\theta))[D_i(\theta)]\,d\lambda.\tag{15}
\]

Enclose the \((M+1)\)-st theta derivative divided by \((M+1)!\) uniformly over \(\theta,\lambda\in[0,1]\); derivatives through M+2 of f suffice. Then for Taylor polynomials \(F_{i,M},G_{i,M}\) the real Taylor remainder bounds have the form

\[
 \|F_i-F_{i,M}\|\le C_i\theta^{M+1},\qquad
 \|G_i-G_{i,M}\|\le K_i\theta^{M+1}.\tag{16}
\]

The constants are computable e.g. by interval derivatives on theta subintervals and the whole lambda interval using ordinary directional differentiation, or separate certified lambda subintervals whose weighted bounds are added. No implementation/roundoff model enters (15).

Put \(d_i=\sum_{n=1}^N\|[\theta^n]D_i\|\). For each stage choose bounds L_i and M_i on the first and second induced derivative norms of f on a real tube containing the line segments and mixed rectangles in (7)–(8). In particular a coordinate interval enclosure of \(\mathbf y+P_i(\theta)\), enlarged by \(e_i+u(d_i+h_i)\) in the state norm, suffices uniformly on the interval. The real mean-value estimates give scaled slope corrections bounded by

\[
 L_ie_i\theta^{N+1},\qquad
 L_ih_i\theta^{N+1}+M_ie_id_i\theta^{N+2},\tag{17}
\]

respectively, since \(D_i(\theta)=O(\theta)\) with norm at most \(d_i\theta\). Set

\[
 \begin{aligned}
 B_i&=\sum_{n=N}^M\|[\theta^n]F_{i,M}\|+C_i,\\
 Q_i&=\sum_{n=N}^M\|[\theta^n]G_{i,M}\|+K_i.
 \end{aligned}\tag{18}
\]

Multiplication by H theta proves (14) inductively along the explicit rows when

\[
 \begin{aligned}
 e_i&=H\sum_{j<i}|a_{ij}|(B_j+L_je_j),\\
 h_i&=H\sum_{j<i}\{ |\widehat a_{ij}|(Q_j+L_jh_j+M_je_jd_j)+|\dot a_{ij}|(B_j+L_je_j)\}.
 \end{aligned}\tag{19}
\]

Bounds L_i,M_i,C_i,K_i computed after e_i,h_i are known are valid for all later rows. If any real branch/tube or derivative bound is unavailable, this certificate is unresolved, not a nonexistent step.

Use the signed scaled output Taylor polynomial \(L(\theta)=H\theta\sum_i(\widehat b_i G_{i,M}+\dot b_i F_{i,M})\). Combining (16)–(17) **before** discarding the signs of the retained coefficients yields a two-term remainder for the actual unscaled conversion error:

\[
 \begin{aligned}
 \|\widehat\Psi_{H\theta}-\Psi_{H\theta}-uL(\theta)\|
 &\le uH\theta^{N+2}\sum_i\bigl[
 |\widehat b_i|(L_ih_i+M_ie_id_i)+|\dot b_i|L_ie_i\bigr]\\
 &\quad+uH\theta^{M+2}\sum_i(|\widehat b_i|K_i+|\dot b_i|C_i).
 \end{aligned}\tag{20}
\]

At finite smoothness the retained signed output is exact through degree N+1 and all claims refer to a real step interval; they do not assume analyticity. This also explains a practical way to validate analytic nonpolynomial fields using the prior real Taylor derivative infrastructure. The extra derivative order in (15) is essential. The same exact algebra can compute the signed finite-difference Taylor coefficients in (18) without loss of u. The explicit method proof does not presume analytic convergence or inverse implicit branches.


## 6. Why the real remainder is essential: a flat coefficient-conversion control

The prior nonanalytic flat control concerned truncation versus exact flow. Here it reveals a separate issue for coefficient conversion. Let

\[
 f(y)\coloneqq\begin{cases}1+e^{-1/y^2},&y>0,\\1,&y\le0.\end{cases}
 \qquad
 A=\begin{pmatrix}0&0\\2/3&0\end{pmatrix},
 \qquad \mathbf b=\begin{pmatrix}1/4\\3/4\end{pmatrix}.\tag{21}
\]

The tableau satisfies both order-two conditions exactly. Start at y=0. Store only a=2/3 in binary round-to-nearest with any q>=2; its stored value \(a_q\in[1/2,1]\) differs from a, while both weights remain exact. Every Taylor coefficient of the exact mathematical output difference is zero at h=0, because the field is flat beyond its constant term there. Nevertheless for every h>0,

\[
 \widehat\Psi_h(0)-\Psi_h(0)
 =\tfrac34 h\left(e^{-1/(a_qh)^2}-e^{-1/(ah)^2}\right)\ne0.\tag{22}
\]

For 0<h<=1/2, the derivative of the flat term is nonnegative and increasing on [h/2,h], because the second derivative of that flat term has sign \(2-3y^2\). The mean-value theorem and the rounding inequality \(|a_q-a|\le u a\le u\) give

\[
 |\widehat\Psi_h(0)-\Psi_h(0)|
 \le\tfrac32u h^{-1}e^{-1/h^2}.\tag{23}
\]

This is nonzero but smaller than any fixed power of h times u as h tends to zero. A purely formal signed leakage series therefore cannot certify its finite-step error for arbitrary smooth fields. The real derivative remainder in (15)–(20) provides the appropriate extra term. This is an exact analytical control, not a new application observation or a claim that generic rounded-coefficient tree conditions remain satisfied; the field simply annihilates all higher local elementary differentials at this point.


## 7. Exact nonpolynomial rounding-scale regression

A simple nonpolynomial regression illustrates the scale separation exactly. With \(f(y)=e^{-y}\), initial zero, \(a=a_{21}=2/3\), and \(b_1=1/4,b_2=3/4\), the two-stage order-two intended method has exact weights in every binary format. The stored abscissa \(a_q\) has \(|\dot a|=|(a_q-a)/u|=1/3\), alternating sign with q. Its scaled conversion error is

\[
 \frac{b_2h(e^{-a_qh}-e^{-ah})}{u}
 =-b_2\dot a h^2\int_0^1e^{-(a+\lambda u\dot a)h}\,d\lambda.\tag{24}
\]

Both stage polynomials are already exact at N=1. If the slope difference is retained through degree M, the paired real Taylor remainder for (24), with \(a_*=max(a,a_q)\), is bounded by

\[
 b_2|\dot a|h^2\frac{(a_*h)^M}{M!}.\tag{25}
\]

Indeed, use the ordinary Taylor remainder for the exponential through degree M−1 under the integral; every derivative of the negative-argument exponential has magnitude bounded by its corresponding power of the positive coefficient. The sum of independent slope remainders, in scaled units, is instead bounded by

\[
 \frac{b_2h}{u}\frac{(ah)^{M+1}+(a_qh)^{M+1}}{(M+1)!}.\tag{26}
\]

The ratio of (25) to (26) is \(u(M+1)/4+O(u^2)\) as u tends to zero for each fixed M. Exact rational alternating-series exponential enclosures verify both bounds for 72 cases (six formats up to q512, three step sizes, four retained slope degrees). The paired bound resolves a norm interval ratio at most 1.01 in every case already at M=2; the independent bound never does so at any tested M<=8 for q>=113. This mathematical control is not an application benchmark.
