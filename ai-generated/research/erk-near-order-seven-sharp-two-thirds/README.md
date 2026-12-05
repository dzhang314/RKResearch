# Sharp unrestricted two-thirds exponent at seven explicit stages

For a real seven-stage explicit Runge–Kutta tableau let
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le7}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
\]

**Theorem.** There is an absolute constant \(K>0\) such that every such tableau obeys
\[
                             \boxed{M^2\delta^3\ge K.}
\tag{1}
\]
No lower-order condition is required to hold exactly. Together with the [rational two-thirds construction](../erk-near-order-seven-two-thirds), this gives the sharp unrestricted residual decay at coefficient cap \(R\):
\[
             \inf_{M\le R}\delta=\Theta(R^{-2/3})\qquad(R\to\infty).
\tag{2}
\]
The constants are existential. This does not change the ordinary exact-order stage minimum. In particular, the upper construction does not assert exact order six.

The proof combines polynomial masks in the clocks with triangular identities. Most limit geometries are excluded by ordinary clock moments alone. The remaining exceptional geometries require some additional tree moments; two of them are excluded by a rank obstruction in a tail Hankel matrix constructed from the weights, clocks and a single additional weight vector.

## 1. Identities used throughout

Write \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), \(\mathbf d=A\mathbf c\), \(\mathbf g=A\mathbf c^{\odot2}\), with powers of vectors understood entrywise. Denote the clocks in stage order by
\[
                        (0,u,v,k,w,x,y).
\]
Define the effective rows
\[
                  \boldsymbol\beta_m^T\coloneqq7!\,\mathbf b^TA^{7-m}
                    \qquad(1\le m\le7),\qquad
                  \boldsymbol\beta^T\coloneqq\boldsymbol\beta_5^T .
\tag{3}
\]
The row \(\boldsymbol\beta_m^T\) is supported on the first \(m\) stages. Its moment on an order-\(n\) tree (\(n\le m\)) is
\[
  \boldsymbol\beta_m^T\boldsymbol\Phi_t(A)
          =\frac{7!n!}{(n+7-m)!\,t!}(1+O(\delta)).
\tag{4}
\]
For polynomial expressions of the requisite grades, the ideal moment of \(\boldsymbol\beta_m^T\) is integration with density \(7!(1-t)^{7-m}/(7-m)!\). For example the ideal functions associated to \(\mathbf c,\mathbf d,\mathbf g\) are \(t,t^2/2,t^3/3\), respectively. The error in a polynomial combination is bounded by a fixed constant times \(\delta\) times the sum of absolute coefficients. This convention applies also to polynomials in possibly unbounded observed clocks. It follows directly from the relevant individual rooted-tree identities and does not assume the individual vector entries are bounded.

We use the leading-five identities from [the preceding general near-order work](../erk-near-order-six-quadratic). Write
\[
\begin{gathered}
 D=d_3=a_{32}u,\quad E=d_4=a_{42}u+zv,\quad z=a_{43},
 \quad B=\beta_5a_{54},\quad
 \chi=\boldsymbol\beta^TA^2\mathbf d=BzD=1+O(\delta),\\
 a=\frac{\boldsymbol\beta^TA^2\mathbf c^2-u\boldsymbol\beta^TA\mathbf d}{\chi}
       =2-7u+O(\delta(1+|u|)).
\end{gathered}
\]
The exact support relations and their targets are
\[
\begin{aligned}
 v(v-u)&=aD,\\
 B k(k-u)(k-v)&=6-14(u+v)+42uv+O(\delta(1+|u|)(1+|v|)),\\
 B E(k-v)&=3-7v+O(\delta(1+|v|)),\\
 \boldsymbol\beta^T C A\mathbf d
       &=w\boldsymbol\beta^TA\mathbf d+(k-w)\beta_4\chi/B.
\end{aligned}
\tag{5}
\]
In the last line the two moments on the left and right have limits 4 and 7. In particular all chain factors are eventually nonzero whenever \(\delta\to0\). Another support relation, obtained from the first line and the tall chain, is
\[
       a_{42}u(v-u)=E(v-u)-a\chi/B.
\tag{6}
\]
The stage-five masks, used below, follow from (4) since the corresponding vectors are supported there within the effective row:
\[
\begin{aligned}
 \beta_5 w(w-u)(w-v)(w-k)
  &=\boldsymbol\beta^T C(C-uI)(C-vI)(C-kI)\mathbf1,\\
 \beta_5 d_5(w-v)(w-k)
  &=\boldsymbol\beta^T(C-vI)(C-kI)\mathbf d .
\end{aligned}
\tag{7}
\]
For the second mask the target is \(12-21(v+k)+42vk\). For the first mask one can use the ordinary effective moments
\[
 (\boldsymbol\beta^T\mathbf c,\boldsymbol\beta^T\mathbf c^2,
  \boldsymbol\beta^T\mathbf c^3,\boldsymbol\beta^T\mathbf c^4)
                      \simeq(210,84,42,24).
\tag{8}
\]
Here and below the notation \(\simeq\) for a fixed moment denotes its listed target up to \(O(\delta)\).

We also use two established uniform implications:
\[
 |c_i(c_{i+2}-1)|\le C_7\delta(1+|c_i|)(1+|c_{i+2}|)
                        \qquad(2\le i\le5),
\tag{9}
\]
from the [tall-clock identity](../erk-near-order-general-linear); and the large-second-clock estimate from the leading-five work. If \(\delta/|u|\to0\), put \(\tau=\delta(1+|u|)/|u|\). Then
\[
 c_j=1+O(\tau)\ (4\le j\le7),\qquad
 \frac{M|uB|}{1+|u|}=O(M^2\delta\tau^2),
\tag{10}
\]
and a sequence on which \(\delta/|u|\to0\) and \(M|uB|/(1+|u|)\to0\) is impossible. The previously proved implication (10) is conditional, with precisely this large-second-clock hypothesis.

Suppose, seeking a contradiction to (1), that \(M^2\delta^3\to0\) along a sequence. Then \(\delta\to0\), \(M\delta^{3/2}\to0\), \(M\delta^2\to0\). We may pass to subsequences freely. Exact zero residuals are impossible by the ordinary stage barrier. Necessarily \(u\to0\): otherwise \(\tau=O(\delta)\) on a subsequence with \(|u|\) bounded away from zero, and (10) would imply \(M|uB|/(1+|u|)\to0\). Moreover, unless all four clocks \(k,w,x,y\) tend to one, (10) implies \(u=O(\delta)\) on the chosen subsequence. An unbounded ratio \(|u|/\delta\) would have a subsequence tending to infinity, giving the forbidden limit geometry.

Whenever \(x,y\to1\), the alternative row
\[
                   \boldsymbol\beta'{}^T
                  \coloneqq2520\,\mathbf b^T(xI-C)(yI-C)
\tag{11}
\]
is supported on the first five stages, and has the same limiting target moments as \(\boldsymbol\beta\) through effective order five. If \(x,y=1+O(\delta)\), the errors are \(O(\delta)\) by integrating against \((x-t)(y-t)\). The unique tall path gives
\[
       \frac{\beta'_5}{\beta_5}=\frac{\chi'}{\chi}\to1,
       \quad \chi'=\boldsymbol\beta'{}^T A^2\mathbf d.
\tag{12}
\]
In particular if also \(w=1+O(\delta)\), then \(\beta_5=O(M\delta^2)\). The relations in (5) are valid for the primed row as exact support identities with its own moments and leading quantities. We will use its last identity for the limiting values of the fourth physical weight.

For later use, a further support comparison when \(x,y\to1\) sharpens (9). Let \(f(t)=t(t-u)(t-v)\). Within the first five stages, \(Af(\mathbf c)\) and \(A^2\mathbf d\) are supported only at stage five. Hence
\[
              \chi\,\boldsymbol\beta'{}^T A f(\mathbf c)
                 =\chi'\,\boldsymbol\beta^T A f(\mathbf c).
\tag{13}
\]
Define \(J(t)=t^4/4-(u+v)t^3/3+uvt^2/2\), \(X(t)=t^4/24\), and \(T=6-14(u+v)+42uv\). Their ideal effective integrals satisfy
\[
 2520\int_0^1(1-t)^2J(t)\,dt=T,qquad
 2520\int_0^1(1-t)^2X(t)\,dt=1.
\]
Using these targets in (13), expanding \((x-t)(y-t)\) around \((1-t)^2\), and setting \(\sigma=x-1,\eta=y-1\) gives
\[
 7(\sigma+\eta)(u+v-6uv)
       +42\sigma\eta(2u+2v-11uv)=O(\delta(1+|v|)).
\tag{14}
\]
The two coefficients are, respectively, \(2520\int(1-t)(J-TX)\) and \(2520\int(J-TX)\). This error is uniform when \(u\to0\) and \(x,y\to1\), even if \(v\) is unbounded. If \(|v|\) is bounded away from zero and \(y=1+O(\delta)\), the coefficient \(|u+v-6uv|\) is bounded below by a constant times \(1+|v|\). Therefore (14) implies \(x=1+O(\delta)\).

## 2. Ordinary clock masks and all possible limit geometries

Take a subsequence on which every clock has a limit in the extended real line. The two parity chains \((c_2,c_4,c_6)\) and \((c_3,c_5,c_7)\) each have initial zeros, then possibly one nonendpoint limit (not 0 or 1), then ones, by (9). A nonendpoint may be infinite. If a chain has a nonendpoint, every other clock in that chain is within \(O(\delta)\) of its endpoint. Otherwise, mark the following clocks as potentially slow:

* In a direct transition from zero to one, mark the last zero and the first one. Their deviations from the endpoints have product \(O(\delta)\), by (9).
* In an all-zero chain mark its last zero, and in an all-one chain mark its first one.

All unmarked clocks at zero or one are **regular**, meaning their deviations are \(O(\delta)\). We may additionally mark \(u\) regular wherever (10) requires it. Clock \(c_1=0\) is always regular. These assertions follow by dividing (9) by \(|c_i|/(1+|c_i|)\) or \(|c_{i+2}-1|/(1+|c_{i+2}|)\) when the quotient is bounded below.

For every clock polynomial of degree at most six with bounded coefficients, ordinary order moments give
\[
                  \mathbf b^Tf(\mathbf c)=\int_0^1 f(t)\,dt+O(\delta).
\tag{15}
\]
Normalize each factor \(t-c_j\) of a nonendpoint clock by \(1+|c_j|\) whenever it occurs. This ensures bounded coefficients and coefficientwise limit, including infinite clocks. For a regular clock \(i\), the degree-six mask formed by the product of all six other clock factors kills all other stages. If its limiting integral is nonzero, its isolated value implies
\[
 M\delta^{r_z-1}\prod_{j\text{ slow at }z}(|c_j-z|+\delta)
                   \gtrsim1,\qquad z\in\{0,1\},
\tag{16}
\]
where \(r_z\) is the number of regular clocks at its endpoint. Here \(X\gtrsim1\) means \(|X|\) is bounded below by a positive constant eventually. Factors from the other endpoint or normalized nonendpoint clocks are uniformly bounded. If there is one nonendpoint with finite limit \(a_0\), and \(n_0,n_1\) are the numbers of endpoint clocks, the limiting zero-endpoint and one-endpoint mask integrals can vanish only at
\[
                         a_0=n_0/7,\qquad a_0=(n_0+1)/7
\tag{17}
\]
respectively. Indeed these are the weighted means of \(t\) under the respective beta densities \(t^{n_0-1}(1-t)^{n_1}\) and \(t^{n_0}(1-t)^{n_1-1}\). An infinite nonendpoint never makes such an integral zero.

If there are at least four regular clocks at the same endpoint and just one nonendpoint, we can rule out the geometry at once. Take the product of factors for every clock outside that regular group, times \(t^2\) or \((t-1)^2\) as appropriate. Its degree is at most five. At every unmasked clock its value is \(O(\delta^2)\), so both its moment and its moment multiplied by \(t\) tend to zero. Its limiting polynomial is a constant-sign endpoint density times one normalized linear factor for the nonendpoint. If this factor is constant (infinite limit), the first integral is nonzero. If it is linear, both integrals cannot vanish: their linear combination gives a positive integral of its square against the nonzero endpoint density. This contradicts (15).

### No nonendpoint

Let \(P\) be the number of marked zero-to-one transition pairs (0, 1 or 2). Before any optional extra regular classifications, the total number of regular clocks is \(r_0+r_1=5-P\), and the unpaired slow deviations are bounded. Every isolated endpoint mask has constant-sign nonzero limit. If \(r_1=0\), then \(r_0\ge3\) and (16) contradicts \(M\delta^2\to0\). Otherwise \(r_0,r_1>0\). Multiply (16) for the two endpoints. Each marked pair has product of its deviations plus \(\delta\) bounded by \(O(\delta)\) since both deviations are bounded. The product gives \(M^2\delta^{r_0+r_1-2+P}=M^2\delta^3\gtrsim1\), a contradiction.

### One or two nonendpoints: a finite complete list

We may write a limit geometry as a seven-character string in stage order, using 0 and 1 for endpoint limits and letters for nonendpoints. Since \(u\to0\), the two parity patterns leave exactly the lists below; the companion replay independently checks their enumeration. In all listed geometries except `00a1111`, \(u=O(\delta)\) by (10). The arguments following the tables handle every entry (including unbounded letters unless a mask requires a finite critical value).

| One nonendpoint geometry | Exclusion |
|---|---|
| `0000a01`, `000000a`, `000001a`, `000101a`, `000a010`, `00000a0`, `00000a1` | At least four regular zeros; preceding polynomial argument. |
| `0001a11`, `000a011` | First three clocks regular zeros, fourth away from zero; §3(a). |
| `0000a11` | First four clocks vanish, second and third regular; §3(b). |
| `00a0101`, `00001a1` | Leading-five cubic with regular fourth zero and separated fifth clock; §3(c). |
| `00a0111` | Alternative-row comparison and fifth-stage mask; §4(a). |
| `000a111` | Two critical values and slow-pair estimates; §4(b). |
| `001a111` | Three regular final ones and fifth-stage compatibility; §4(c). |
| `00101a1` | Leading-five mask with regular fourth zero; §4(d). |
| `00a1111` | Four-stage tail Hankel obstruction; §5. |

| Two nonendpoint geometry | Exclusion |
|---|---|
| `000ab11`, `000a01b` | First three clocks regular zeros, fourth away from zero; §3(a). |
| `0000ab1` | First four clocks regular zeros, fifth nonendpoint; §3(b) or direct cubic. |
| `00a01b1` | Leading-five cubic and root polynomial; §3(d). |
| `00000ab` | Positive polynomial mask; §3(d). |
| `00ab111` | Three-stage tail Hankel obstruction; §6. |

## 3. Preliminary exclusions

(a) Suppose \(u,v=O(\delta)\), with \(k\) bounded away from zero, possibly unbounded. The second identity in (5) gives \(B=O(1)\) (the denominator has magnitude comparable to \(|k|^3\)). Since \(D=v(v-u)/a=O(\delta^2)\), the chain \(BzD\to1\) contradicts \(M\delta^2\to0\).

(b) Suppose \(u,v=O(\delta)\), \(k\to0\), and \(w\) bounded away from zero. We give the shortened reversed-Newton argument for this particular four-stage prefix. Put \(\boldsymbol\gamma^T=\boldsymbol\beta_4^T=\boldsymbol\beta^TA\). Its top clock masks (4) give, for \(i=2,3,4\),
\[
            \gamma_i c_i\prod_{2\le j\le4,\,j\ne i}(c_i-c_j)\to6.
\tag{18}
\]
Consequently these clocks are eventually nonzero and pairwise distinct. By the first mask of (7), \(\beta_5=O(1)\), even if \(w\) is unbounded.

For \(i=2,3,4\) set \(r_i=\beta_i/\gamma_i\). These values are given by a rational function of a variable near zero, whose value and first derivative are uniformly bounded there: with \(P(t)=\prod_{j=2}^4(t-c_j)\), \(G_s(t)=(P(t)-P(s))/(t-s)\), the function is
\[
    r(s)=\frac{\boldsymbol\beta^T C(C-wI)G_s(C)\mathbf1}
                {(s-w)\boldsymbol\gamma^T CG_s(C)\mathbf1}.
\]
This follows by evaluating the masks at \(s=c_i\). The denominator polynomial apart from \(s-w\) tends at zero to 6 and has bounded coefficients, by (4); the numerator has coefficients \(O(1+|w|)\). Since \(w\) is away from zero, both boundedness claims follow by differentiation on a fixed small interval containing the head clocks.

Now the contribution to \(\gamma_2\) from stages 3 and 4 of \(\boldsymbol\beta\) is
\[
           \beta_3 a_{32}+\beta_4 a_{42}
             =r_4\boldsymbol\gamma^TA\mathbf e_2
                  +(r_3-r_4)\gamma_3 a_{32}.
\]
By triangularity, \(\boldsymbol\gamma^TA\mathbf e_2\) can be evaluated using \(\mathbf c(\mathbf c-v\mathbf1)/[u(u-v)]\) in place of \(\mathbf e_2\), since they agree on stages 1–3. Its numerator is a bounded combination of moments of grade at most four. Dividing by \(\gamma_2\) and using (18) shows this term is \(O(|u-k|)=o(1)\) relative to \(\gamma_2\). Also
\[
             (v-k)\gamma_3a_{32}
                 =\boldsymbol\gamma^T(C-kI)A\mathbf c/u,
\]
again by triangular support. Its numerator is bounded; the mean-value theorem gives \(|r_3-r_4|=O(|v-k|)\). The second term normalized by \(\gamma_2\) is thus \(O(|u-v||u-k|)=o(1)\). The exact column equation \(\gamma_2=\beta_3a_{32}+\beta_4a_{42}+\beta_5a_{52}\) now forces \(|\gamma_2|=O(M)\). This contradicts (18) for \(i=2\), because \(M|u(u-v)(u-k)|=O(M\delta^2)\to0\).

(c) In `00a0101`, the fourth zero is regular, the fifth clock tends to one, and \(v\) has a nonendpoint limit. The first mask of (7) gives bounded \(\beta_5\), also when \(v\) is unbounded (its numerator is \(O(1+|v|)\) and its denominator comparable to \(1+|v|\)). Thus \(B=O(M)\). Divide the cubic identity in (5) by \(1+|v|\); its left side is \(O(M\delta^2)\), forcing \(v\to3/7\). But the zero cluster contains three regular zeros and has \(n_0=4\), so (16) and (17) already required \(v\to4/7\). In `00001a1`, \(v\to0\), \(k=O(\delta)\), \(w\to1\); the same mask gives \(\beta_5=O(1)\). Then the cubic left side is \(O(M\delta^2(|v|+\delta))\to0\), whereas its right side tends to 6.

(d) In \(\mathtt{00a01b1}\), all endpoint clocks are regular, and \(v,x\) have nonendpoint limits. The argument of (c) using the cubic again forces \(v\to3/7\). For any two-nonendpoint geometry having both endpoints, the normalized polynomial
\[
 t^2(1-t)^2\frac{t-v_0}{1+|v_0|}\frac{t-k_0}{1+|k_0|}
\tag{19}
\]
where \(v_0,k_0\) are the two observed nonendpoint clocks, has degree six. It is zero at the two exceptional clocks and \(O(\delta^2)\) at every endpoint clock. Hence its integral tends to zero. For finite nonendpoint limits this says
\[
                  14 v_0 k_0-7(v_0+k_0)+4\longrightarrow0
\tag{20}
\]
(and the normalized relation always holds, including unbounded limits). Here \(v_0=v\to3/7\) forces the other limit to be one; an infinite limit also cannot satisfy the normalized relation. Contradiction. In the all-zero endpoint case \(\mathtt{00000ab}\), use \(t^2\) times the two squared normalized exceptional factors: it has degree six, its moment tends to zero, and its limiting integral is positive. This rules out that geometry.

## 4. Remaining one-nonendpoint geometries except the four-stage tail

Some useful relations for the following subcases are obtained simply by expanding the fifth entries of \(\mathbf d,\mathbf g\):
\[
\begin{aligned}
 \beta_5 d_5&=\beta_5a_{52}u+\beta_5a_{53}v+Bk,\\
 \beta_5 g_5&=v\beta_5 d_5+Bk(k-v)+\beta_5a_{52}u(u-v).
\end{aligned}
\tag{21}
\]
The additional moment
\[
 (w-k)\beta_5 g_5+\beta_3(v-k)g_3
                  =\boldsymbol\beta^T(C-kI)\mathbf g
                  =8-14k+O(\delta(1+|k|))
\tag{22}
\]
is valid since \(\mathbf g\) vanishes on the first two stages. Also \(g_3=uD\). A useful uniform estimate when \(v\) stays away from the fifth clock is obtained from the degree-four clock mask isolating \(\beta_3\):
\[
 \beta_3(v-k)g_3
   =\frac{u}{a(v-w)}\boldsymbol\beta^T C(C-uI)(C-kI)(C-wI)\mathbf1.
\tag{23}
\]
This shows the contribution divided by \(1+|k|\) tends to zero when \(u\to0\), \(w\to1\), and \(v\) stays away from one, including when \(v\) or \(k\) is unbounded.

### (a) Geometry \(\mathtt{00a0111}\)

Here \(u=O(\delta)\), \(v\) nonendpoint, \(k\to0\), \(w,y=1+O(\delta)\), \(x\to1\). Relation (14) gives \(x=1+O(\delta)\). All three one-clocks are now regular. Their top mask (16) with (17), using \(M\delta^2\to0\), forces \(v\to4/7\) (\(n_0=3\)). By (12), \(\beta_5=O(M\delta^2)\). The second mask in (7) gives \(\beta_5 d_5\to0\), because its target tends to \(12-21(4/7)=0\) and its stage factors are bounded away from zero. Therefore (21) gives
\[
                 \beta_5 g_5=Bk(k-v)+o(1),
\]
since \(|\beta_5a_{52}u(u-v)|=O(M^2\delta^3)\). The cubic identity (5) requires \(Bk(k-u)(k-v)\to-2\), so \(|Bk(k-v)|\to\infty\). This contradicts the bounded value of \(\beta_5 g_5\) from (22)–(23).

### (b) Geometry \(\mathtt{000a111}\)

Here \(u=O(\delta)\), \(v\to0\), \(k\) nonendpoint, \(w\to1\), \(x,y=1+O(\delta)\), \(|v(w-1)|=O(\delta)\). There are two regular nodes in each endpoint cluster and one slow transition pair. If both mask integrals were nonzero, the product (16) would give \(M^2\delta^3\gtrsim1\). Thus (17) forces the finite limit \(k_*=3/7\) or \(4/7\).

For either limit, (5) gives \(B\to6/k_*^3\ne0\), \(E\to k_*^2/2\); (6) then shows \(M\delta|v-u|\gtrsim1\). Since \(M\delta^2\to0\), we have \(|v|/\delta\to\infty\), and \(M\delta|v|\gtrsim1\).

If \(k_*=3/7\), the one-cluster top mask has nonzero integral. Equation (16) gives \(M\delta(|w-1|+\delta)\gtrsim1\). Since \(|v|(|w-1|+\delta)=O(\delta)\), this forces \(|v|=O(M\delta^2)\), contradicting \(M\delta|v|\gtrsim1\).

If \(k_*=4/7\), masks (7) and (22)–(23) give \(\beta_5\to0\), \(\beta_5 d_5\to0\), \(\beta_5 g_5\to0\): their respective target numerators tend to \(24-42(4/7)=0\), \(12-21(4/7)=0\), \(8-14(4/7)=0\). These masks have stage-five denominators tending to nonzero values. Because \(\beta_5\) stays bounded and \(M\delta^2\to0\), the exact expansion \(\beta_5 g_5=\beta_5a_{52}u^2+\beta_5a_{53}v^2+Bk^2\) implies \(\beta_5a_{53}v^2\to -Bk^2\) in the sense that their sum tends to zero, and \(Bk^2\) has nonzero limit. Multiplying the first identity in (21) by \(v\) now gives
\[
                         \beta_5a_{52}uv\to 6/k_*\ne0.
\tag{24}
\]
To contradict this, set \(F(t)=t(t-u)(t-v)(t-k)\), \(h=|w-1|+\delta\). The ordinary degree-six masks
\[
 N_5=b_5F(w)(w-x)(w-y),\qquad
 N_6=b_6F(x)(x-w)(x-y)
\]
differ exactly by \((w-x)\mathbf b^TF(C)(C-yI)\mathbf1\), a bounded moment times \(O(h)\). Also \(N_6=O(M\delta h)\), since \(x,y=1+O(\delta)\). Since \(F(w)\to1-k_*\ne0\), (11)–(12) give
\[
                      \beta_5=O((M\delta+1)h).
\]
Using \(|v|h=O(\delta)\) in this estimate shows \(|\beta_5a_{52}uv|=O(M^2\delta^3+M\delta^2)\to0\), contradicting (24).

### (c) Geometry \(\mathtt{001a111}\)

Here \(u=O(\delta)\), \(v\to1\) possibly slowly, \(k\) nonendpoint, and \(w,x,y=1+O(\delta)\). The one-cluster top mask with three regular clocks and \(n_0=2\) forces \(k\to3/7\). By (12), \(\beta_5=O(M\delta^2)\to0\). The degree-four masks isolating \(\beta_2,\beta_4\) imply \(\beta_2u=O(1)\) and \(\beta_4=O(1)\) since all their other factors stay away from zero. The degree-three moment with polynomial \(t(t-u)(t-k)\), which isolates stages 3 and 5, then shows \(\beta_3=O(1)\) since \(\beta_5\to0\), \(v\to1\), \(k\to3/7\).

The first three identities in (5) give \(D\to1/2\), \(B\) tending to a nonzero finite value, and \(E\to(3/7)^2/2\). The difference \(\boldsymbol\beta^T(\mathbf d-\mathbf c^2/2)\to0\), with the second-stage contribution \(\beta_2u^2\to0\), implies \(\beta_5d_5\to0\). Equation (21) and \(M^2\delta^3\to0\) now give \(\beta_5g_5=Bk(k-v)+o(1)\to -8/(3/7)\). But (22), using \(g_3=uD\to0\) and bounded \(\beta_3\), gives \(\beta_5g_5\to(8-14(3/7))/(1-3/7)=7/2\), a contradiction.

### (d) Geometry \(\mathtt{00101a1}\)

Here \(u,k=O(\delta)\), \(v\to1\), \(w,y=1+O(\delta)\), \(x\) nonendpoint. The zero cluster has three regular nodes and \(n_0=3\), so the top zero mask forces \(x\to3/7\). The cubic identity (5) gives \(|B|\gtrsim\delta^{-2}\), since its target tends to \(-8\) and \(|k(k-u)(k-v)|=O(\delta^2)\). By (7), \(|\beta_5(w-v)|=O(1)\) (all other factors stay away from zero); multiplying by \(|a_{54}|\le M\) shows \(|w-v|=O(M\delta^2)\). Hence \(|v-1|+\delta=O(M\delta^2+\delta)\). The one cluster has two regular nodes and \(n_0=3\), with a nonzero top-mask integral at \(x=3/7\) (its exceptional value would be \(4/7\)). Applying (16) gives
\[
                    1\lesssim M\delta(|v-1|+\delta)
                          =O(M^2\delta^3+M\delta^2)\to0,
\]
a contradiction.

## 5. Tail Hankel obstruction and geometry \(\mathtt{00a1111}\)

We state the precise linear algebra needed here and in §6. For a tail of \(n\) stages, define \(r_i=c_i-1\) on those stages and moments
\[
 m_j\coloneqq\sum_{\rm tail}b_i r_i^j,\quad
 h_j\coloneqq\sum_{\rm tail}b_i r_i^j g_i,\quad
 Q\coloneqq\sum_{\rm tail}b_i g_i^2 .
\]
Let \(H=(m_{i+j})_{0\le i,j<n}\), \(\mathbf h=(h_0,\ldots,h_{n-1})^T\). The exact polynomial identity
\[
                  \mathbf h^T\!\operatorname{adj}(H)\mathbf h
                                 =\det(H)Q
\tag{25}
\]
follows by writing \(H=V\operatorname{diag}(b_i)V^T\), \(\mathbf h=V\operatorname{diag}(b_i)\mathbf g_{\rm tail}\) with the square Vandermonde matrix \(V\). For invertible Vandermonde and nonzero weights it follows from matrix inversion; as a polynomial identity it extends to all clocks and weights, including repetitions and zeros.

Suppose \(m_0,\ldots,m_{n-2}\) are bounded, \(m_{n-2}\) tends to a nonzero number, and \(m_{n-1},\ldots,m_{2n-2}\to0\). After passing to a subsequence, \(H\) converges to a matrix with last row and column zero and invertible leading \((n-1)\)-square: the latter is anti-triangular with nonzero anti-diagonal \(m_{n-2}\). Thus its adjugate has only the bottom-right entry nonzero. If all \(h_0,\ldots,h_{n-1}\) are bounded, \(h_{n-1}\) has nonzero limit, and \(Q\) is bounded, (25) is impossible. This argument uses no positivity or separation assumptions.

For \(\mathtt{00a1111}\), \(u\to0\) is allowed to be slow, \(v\) a nonendpoint, \(k\to1\) possibly slowly, \(w,x,y=1+O(\delta)\). With three regular clocks at one and \(n_0=2\), (16)–(17) force \(v\to3/7\). Use the four-stage tail (stages 4–7) and \(F(t)=t(t-u)(t-v)\), which kills all preceding stages. Its ordinary moment with \((t-1)^2\) has nonzero limiting integral
\[
                  \int_0^1 t^2(t-3/7)(1-t)^2\,dt\ne0.
\]
The contribution of the three regular tail nodes is \(O(M\delta^2)\to0\); hence \(b_4 r_4^2\) tends to a finite nonzero number, since \(F(k)\to4/7\). It follows that \(m_2\) has that same nonzero limit, \(\sum_{\rm tail}|b_i|r_i^2\) stays bounded, and \(m_j\to0\) for \(3\le j\le6\). The two moments with polynomials \(F(t)(t-1)\) and \(F(t)\) show boundedness of \(m_1,m_0\): expand \(F\) at one and use the bounded sum with \(r_i^2\) (\(F(1)\) stays away from zero).

The head has \(g_1=g_2=0\), \(g_3=u D\to0\) by (5) and \(v\to3/7\). Also \(b_3=O(1)\) by its ordinary degree-six isolating mask, whose limiting denominator is nonzero because \(v\) is distinct from both endpoints. Therefore the order-seven moments \(\mathbf b^T(C-I)^j\mathbf g\) for \(0\le j\le3\) show that all \(h_j\) are bounded and
\[
                  h_3\to\int_0^1(t-1)^3t^3/3\,dt=-1/420\ne0.
\]
The order-seven tree with two order-three stars as root children gives \(\mathbf b^T\mathbf g^{\odot2}\to1/63\), so \(Q\) is bounded, again because the head contribution is bounded. These are exactly the excluded conditions for (25) with \(n=4\).

## 6. Geometry \(\mathtt{00ab111}\): three-stage tail Hankel obstruction

Here \(u=O(\delta)\), \(v,k\) have nonendpoint limits, \(w,x,y=1+O(\delta)\). The root polynomial (19) gives the normalized relation
\[
                \frac{14vk-7(v+k)+4}{(1+|v|)(1+|k|)}\to0.
\tag{26}
\]
In particular the nonendpoint limits cannot coincide, and cannot both be infinite, since the limiting polynomial in (19) would then have strictly positive or strictly negative integral. If one is infinite the other must tend to \(1/2\).

The alternative row (12) gives \(\beta_5=O(M\delta^2)\to0\). The mask for \(d_5\) in (7) gives \(\beta_5 d_5\to0\): its ideal target is three times the numerator of (26), while the two denominator factors \((w-v)(w-k)\) have magnitude comparable to \((1+|v|)(1+|k|)\). Its error normalized by that same quantity is \(O(\delta)\). Relation (21), divided by \(1+|v|\), thus gives
\[
        \frac{\beta_5g_5-Bk(k-v)}{1+|v|}\to0,
\]
since \(|\beta_5a_{52}u(u-v)|/(1+|v|)=O(M^2\delta^3)\to0\). But (22)–(23) give
\[
                 \beta_5g_5=\frac{8-14k}{w-k}+o(1),
\tag{27}
\]
even if either nonendpoint is unbounded. The cubic identity (5) supplies \(Bk(k-v)=[6-14(u+v)+42uv+O(\delta(1+|v|))]/(k-u)\). If \(v\) is unbounded, \(k\to1/2\) and this last quantity divided by \(1+|v|\) stays bounded away from zero, whereas the right side of (27) divided by \(1+|v|\) tends to zero. If \(k\) is unbounded, \(v\to1/2\), the cubic quotient tends to zero, whereas (27) tends to 14. Both cases are impossible.

We now denote the two finite, distinct, nonendpoint limits by \(v_*,k_*\). The compatibility just proved implies
\[
\begin{aligned}
 14v_*k_*-7(v_*+k_*)+4&=0,\\
                (6-14v_*)(1-k_*)&=k_*(8-14k_*).
\end{aligned}
\tag{28}
\]
Eliminating \(v_*\) gives \(7k_*(k_*-v_*)=1\) and \(14k_*^3-14k_*^2+2k_*+1=0\). In particular \(v_*\ne3/7\), because the first relation would give \(k_*=1\). Also \(k_*\ne4/7\), because the first relation would give \(v_*=0\).

We apply (25) to the last three stages. The ordinary mask for either of \(b_3,b_4\) gives boundedness since the corresponding clocks tend to distinct nonendpoints. Moreover (5) gives \(B\to B_*\ne0\), \(D\to v_*^2/2\), \(g_3=uD\to0\), and
\[
  g_4=a_{42}u^2+zv^2\longrightarrow 2/B_*,
\]
using \(M\delta^2\to0\). Apply the last support identity in (5) to the primed row, for which \(B'/B\to1\) from (12). The limiting moment targets give \(\beta'_4/B'\to3/(1-k_*)\). Since \(\beta'_4=2520 b_4(x-k)(y-k)\), we obtain
\[
                       b_4 g_4\longrightarrow
                                 \frac1{420(1-k_*)^3}.
\tag{29}
\]

Every last-three-stage deviation is \(O(\delta)\), so \(m_2,m_3,m_4\to0\) and \(\sum_{\rm tail}|b_i|r_i^2\to0\). For \(F(t)=t(t-u)(t-v)(t-k)\), the polynomials \(F(t)(t-1)\) and \(F(t)\) kill the whole head, and their order moments imply boundedness of \(m_1,m_0\), by expanding at one as above. In fact
\[
     m_1\longrightarrow
       -\frac{\int_0^1 t^2(t-v_*)(t-k_*)(1-t)\,dt}
                    {(1-v_*)(1-k_*)}.
\]
This limit is nonzero. The numerator vanishes only if
\(5v_*k_*-3(v_*+k_*)+2=0\). Eliminating \(v_*\) with the first equation in (28) then gives \(-7k_*^2+8k_*-2=0\); its resultant with \(14k_*^3-14k_*^2+2k_*+1\) is \(-119\ne0\).

For \(0\le j\le2\), the tail moments \(h_j\) stay bounded because their full tree moments do and the head contributions are bounded. Using (29),
\[
                h_2\longrightarrow
                \frac1{180}-\frac1{420(1-k_*)}\ne0,
\]
where \(1/180=\int_0^1t^3(1-t)^2/3\,dt\). Nonvanishing follows from \(k_*\ne4/7\). The square moment \(Q\) is bounded by the full grade-seven moment \(\mathbf b^T\mathbf g^{\odot2}\), whose head contributions are bounded. This is exactly the contradiction to the three-stage Hankel identity (25).

All limit geometries have now been excluded. Hence the infimum of \(M^2\delta^3\) over seven-stage real explicit tableaux is positive, proving (1). The independently constructed rational family with \(\delta=\Theta(h^2)\), \(M=\Theta(h^{-3})\) realizes the exponent in (2).

## Verification and scope

The companion replay verifies the algebraic support identities, all ideal moments used above, the polynomial comparisons and critical integral values, the complete parity list and regularity classifications, the stated resultant, and the exact Hankel adjugate identity. The proof is a written mathematical argument, with exact arithmetic replay and independently proved input lemmas; it is not a numerical fit, a chart-dependent upper bound, or a Lean-native certificate.

Independent mathematical review passed all six sections, including the complete parity enumeration, the reversed Newton masks, all exceptional-clock and unbounded-clock limits, the coefficient-cap estimates, and the three- and four-stage Hankel rank arguments. A separate exact replay of all symbolic and rational checks also passed.
