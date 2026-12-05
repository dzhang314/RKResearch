# Excluding monotone one-nonendpoint geometries at every odd order

For real \(p\)-stage explicit Runge–Kutta tableaux, retain
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
\]

**Theorem.** For every odd \(p=2m+1\ge9\), no sequence with \(M^2\delta^{p-4}\to0\) can have either monotone one-nonendpoint clock-limit geometry
\[
                 0^{m-1}a1^{m+1},\qquad0^m a1^m .
\tag{1}
\]
Here \(0^h\) means an initial group of \(h\) clocks tending to zero, \(1^N\) a terminal group tending to one, and \(a\) a single nonendpoint limit. The result also applies to the corresponding order-seven branches, already separately closed.

This is a component of the general optimal-exponent proof, complementing the [contiguous clock-limit classification and all-even theorem](../erk-near-order-contiguous-clock-sharp-even). It excludes precisely the two monotone odd geometries in that classification. The other two one-nonendpoint types (in which an extra zero or one is adjacent to the exceptional clock) and the two-nonendpoint geometries are separate arguments.

## 1. Setup and reusable moment facts

Write the geometry \(0^h a1^N\) with observed exceptional clock \(a\) (its limit is denoted \(a_*\)), slow candidate head clock \(v=c_h\), and slow candidate tail clock \(w=c_{h+2}\). Every other head clock is \(O(\delta)\) and every other tail clock is \(1+O(\delta)\), by the uniform distance-at-least-two identity of the cited classification theorem. In particular
\[
           H\coloneqq |w-1|+\delta,\qquad |v|H=O_p(\delta).
\tag{2}
\]
The ordinary degree-\((p-1)\) clock masks integrate with error \(O_p(\delta)\) times their coefficient norm. The top-mask argument in the classification gives just the critical limits:
* For the asymmetric geometry \((h,N)=(m-1,m+1)\), \(a_*=(h+1)/p\).
* For the balanced geometry \((h,N)=(m,m)\), \(a_*=h/p\) or \(a_*=(h+1)/p\).

Thus all clocks stay bounded; the exceptional clock stays away from zero and one.

For an effective prefix of length \(r\), put
\[
                        \boldsymbol\beta^T\coloneqq p!\,\mathbf b^TA^{p-r}.
\]
Its moment density is \(p!(1-t)^{p-r}/(p-r)!\), and its ideal clock-power moments are \(I_j=p!j!/(j+p-r+1)!\). If all clocks beyond \(r\) tend to one, the alternative polynomial row
\[
      \boldsymbol\beta'{}^T\coloneqq
       \frac{p!}{(p-r)!}\mathbf b^T\prod_{j>r}(c_j I-C),
                       \qquad C=\operatorname{diag}(\mathbf c),
\tag{3}
\]
has the same support and limiting moments through effective grade \(r\). Pairing both rows with the unique-path tall weight vector \(A^{r-1}\mathbf1\) gives \(\beta'_r/\beta_r\to1\). These facts hold for sums of tree weights with bounded scalar coefficients; no bounds on the intermediate weight-vector entries are presumed.

## 2. Asymmetric monotone geometry: a tail rank obstruction

Let \(p=2h+3\), \(N=h+2\), and \(a_*=(h+1)/p\). The cap assumption implies \(M\delta^h\to0\). Denote by \(T\) the final \(N\) stages, where only the first clock \(w\) can be slow. Set \(r_i=c_i-1\) for \(i\in T\), and define tail moments
\[
                         m_j\coloneqq\sum_{i\in T}b_i r_i^j.
\]
We first show \(m_h\) has nonzero finite limit, all lower moments are bounded, and all higher moments tend to zero.

Let \(E(t)=\prod_{j=1}^{h+1}(t-c_j)\). This polynomial kills every stage outside \(T\) and tends to \(t^h(t-a_*)\). The ordinary moment of \(E(t)(t-1)^h\), of degree \(2h+1\le p-1\), tends to
\[
                      \int_0^1 t^h(t-a_*)(t-1)^h\,dt\ne0,
\]
because the beta density \(t^h(1-t)^h\) has mean \(1/2\ne a_*\). Every regular tail node contributes \(O(M\delta^h)\to0\). Since \(E(w)\to1-a_*\ne0\), we conclude \(b_{h+2}(w-1)^h\) tends to a nonzero finite value. In particular \(m_h\) has that limit and \(\sum_{i\in T}|b_i||r_i|^h\) stays bounded. As \(\max_{i\in T}|r_i|\to0\), all higher absolute moments tend to zero. The ordinary moments of \(E(t)(t-1)^j\) for \(0\le j<h\) show boundedness of \(m_j\) by backward induction: expand \(E\) around one, with leading term \(E(1)m_j\), where \(E(1)\) stays away from zero.

Now choose the actual head-annihilator polynomial
\[
 P(t)\coloneqq\prod_{j=1}^{h}(t-c_j),\qquad
                  \mathbf g\coloneqq A P(\mathbf c).
\tag{4}
\]
The vector \(\mathbf g\) has grade at most \(h+2\), and is supported entirely in \(T\): every input to any earlier stage is killed by \(P\). Its ideal function is \(t^{h+1}/(h+1)\) in the limit, since \(P(t)\to t^h\). Define
\[
       h_j\coloneqq\sum_{i\in T}b_i r_i^j g_i\quad(0\le j\le h+1),
           \qquad Q\coloneqq\sum_{i\in T}b_i g_i^2.
\]
Their entire sums are ordinary available tree moments, because \(\mathbf g\) is supported in \(T\); their maximum mixed grade is \(h+2+h+1=p\), and their square grade is \(2(h+2)-1=p\). Thus all are bounded, and the highest mixed moment has nonzero limit
\[
                  h_{h+1}\to \frac1{h+1}\int_0^1
                                     t^{h+1}(t-1)^{h+1}\,dt\ne0.
\]

Consider the tail Gram matrix for the \(N+1\) vectors
\[
        \mathbf1,\ (c_i-1)_{i\in T},\ldots,
             ((c_i-1)^{h+1})_{i\in T},\ (g_i)_{i\in T},
\]
using the signed diagonal weights \(b_i\) on \(T\). It is of the form
\[
              \begin{pmatrix} H_m&\mathbf h\\\mathbf h^T&Q\end{pmatrix},
                           \qquad H_m=(m_{i+j})_{0\le i,j\le h+1},
\]
and has rank at most \(N=h+2\) at every tableau, since it factors through the \(N\) tail coordinates. After taking a subsequence of bounded moments, its limit has a leading \((h+1)\)-square invertible anti-triangular block with nonzero anti-diagonal \(m_h\), and the last row and column of \(H_m\) vanish. Eliminating that invertible block leaves the two-by-two block
\[
                               \begin{pmatrix}0&h_{h+1}\\h_{h+1}&*\end{pmatrix}
]
with nonzero determinant. Hence the limiting rank is \(h+3>N\), a contradiction to the closedness of rank at most \(N\). This uses neither positivity nor a nonzero-weight assumption. It excludes the asymmetric geometry for every odd order.

## 3. Balanced monotone geometry, head-critical value

Here \(p=2h+1\), \(N=h\), so the cap assumption gives \(M^2\delta^{2h-3}\to0\) and \(M\delta^{h-1}\to0\). First suppose \(a_*=h/p\). Then the top ordinary mask at a regular one-clock has nonzero limiting integral: its critical exceptional value would instead be \((h+1)/p\). Since there are \(h-1\) regular ones and the remaining one is the possibly slow \(w\), its isolated value forces
\[
                            M\delta^{h-2}H\gtrsim1 .
\tag{5}
\]
Here and in this proof \(X\gtrsim1\) denotes a positive lower bound along the sequence. Combining (2) and (5) gives \(|v|=O(M\delta^{h-1})\).

The separated-zero-prefix Newton lemma from the classification theorem, applied to the \(h\) head clocks and the next clock \(a\), requires
\[
                     M\left|c_2\prod_{j=3}^h(c_2-c_j)\right|\gtrsim1 .
\]
All but the last head clock are regular and \(h\ge3\). Consequently the left side is bounded above by
\[
             O(M\delta^{h-2}(|v|+\delta))
                   =O(M^2\delta^{2h-3}+M\delta^{h-1})\to0 .
\]
Contradiction.

## 4. Balanced monotone geometry, tail-critical value

Suppose instead \(a_*=(h+1)/p\). We use the effective row for \(r=h+2\) (the first tail stage), so there are \(h-1\) regular tail clocks beyond it. The proof parallels the even one-nonendpoint argument but keeps its exact cap exponents.

First sharpen the bound on \(\beta_r\) in (3). Use \(E(t)=\prod_{j=1}^{h+1}(t-c_j)\) and \(x=c_{r+1}\), the next tail clock. The ordinary top masks at stages \(r,r+1\) isolate
\[
         N_r=b_r E(w)\prod_{j>r}(w-c_j),\qquad
         N_{r+1}=b_{r+1}E(x)(x-w)\prod_{j>r+1}(x-c_j).
\]
Their difference is exactly
\[
                 N_r-N_{r+1}=(w-x)\mathbf b^T E(C)
                               \prod_{j>r+1}(C-c_j I)\mathbf1=O_p(H),
\]
because the polynomial moment has degree \(p-2\) and bounded coefficients. Also \(N_{r+1}=O_p(MH\delta^{h-2})\), since its differences with all later regular ones are \(O(\delta)\). Since \(E(w)\to1-a_*\ne0\), (3) and the shared tall factor imply
\[
                        \beta_r=O_p((1+M\delta^{h-2})H).
\tag{6}
\]
We do not assume \(M\delta^{h-2}\to0\), which is not implied by the target odd cap.

Let \(u=c_{h-1}=O(\delta)\) be the last regular head clock. Use successive head masks
\[
     F(t)\coloneqq\prod_{j=1}^{h-2}(t-c_j),\qquad
     G(t)\coloneqq(t-u)F(t),\qquad J(t)\coloneqq(t-v)G(t).
\]
The following identities use exact triangular support and require no distinctness among the head clocks:
\[
\begin{aligned}
 \boldsymbol\beta^T(C-vI)(C-aI)AF(\mathbf c)
     &=\beta_r(w-v)(w-a)(AF(\mathbf c))_r,\\
 \boldsymbol\beta^T(C-aI)AG(\mathbf c)
     &=\beta_r(w-a)(AG(\mathbf c))_r,\\
 \boldsymbol\beta^T AJ(\mathbf c)
     &=\beta_r(AJ(\mathbf c))_r.
\end{aligned}
\tag{7}
\]
All have effective grade at most \(r\), and their ideal limits are
\[
          (I_{h+1}-a_* I_h)/(h-1)=0,\qquad
          (I_{h+1}-a_* I_h)/h=0,\qquad I_{h+1}/(h+1)=h!,
\]
using \(I_h=p h!\), \(I_{h+1}=(h+1)!\). The first two stage factors in (7) stay away from zero.

Define the only three surviving inputs to \(AF(\mathbf c)\) at the first tail stage, weighted by \(\beta_r\):
\[
          L_u=\beta_r a_{r,h-1}F(u),\quad
          L_v=\beta_r a_{r,h}F(v),\quad
          L_a=\beta_r a_{r,h+1}F(a).
\]
Expanding (7) gives
\[
 L_u+L_v+L_a\to0,\qquad
 (v-u)L_v+(a-u)L_a\to0,\qquad
 (a-u)(a-v)L_a\to h!.
\]
The third forces \(L_a\) to have a nonzero finite limit. The second gives a nonzero limit for \((v-u)L_v\). Multiplying the first by \(v-u\to0\) then gives a nonzero limit for \((v-u)L_u\).

But \(F(u)=O(\delta^{h-2})\), and (2) gives \((|v|+\delta)H=O(\delta)\), so (6) bounds this very product by
\[
 \begin{aligned}
 |(v-u)L_u|&=O_p\bigl((1+M\delta^{h-2})H M\delta^{h-2}(|v|+\delta)\bigr)\\
           &=O_p(M\delta^{h-1}+M^2\delta^{2h-3})\longrightarrow0.
 \end{aligned}
\]
Contradiction. This excludes the last monotone one-nonendpoint critical value and completes the theorem.

## Verification and scope

The companion exact verification checks the head-annihilator support, all effective mask target integrals and grade budgets, the root beta means, the augmented-tail rank closure, and the decisive cap exponents. The preceding all-even packet already independently verifies the identities shared with that proof. This is a written real-coefficient proof with exact arithmetic replay, not a Lean-native certificate, and does not claim a different ordinary exact-order stage bound.

Independent mathematical review passed all four sections, including the pure-tail weight-vector support and grade budgets, the augmented Hankel rank argument, and the exact balanced head-critical and tail-critical coefficient-cap estimates. A separate exact replay passed.
