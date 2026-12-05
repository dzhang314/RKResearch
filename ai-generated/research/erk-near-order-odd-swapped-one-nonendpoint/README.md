# General odd-order sharp-cap obstruction: the two swapped one-nonendpoint geometries

Status: full written proof, exact standalone replay passes, and independent benchmark audit passes all sections (undivided slow-zero identity and cap exponent; rescaled signed tail moments, mixed/square grade and weight guards, augmented rank). This complements the independently reviewed odd two-nonendpoint and odd monotone proofs. It closes the two remaining swapped geometries of the common contiguous-clock reduction.

## Setup

Write the odd order as (p=2h+3), (h\ge3) (orders five and seven have separate sharp results). Suppose a sequence of real (p)-stage explicit tableaux satisfies
[
M=\max(1,\max|a_{ij}|,\max|b_i|),\qquad
\delta=\max_{|t|\le p}|t!b^T\Phi_t(A)-1|,
\qquad M^2\delta^{2h-1}\to0.
]
In particular (M\delta^h\to0). The preceding general contiguous-clock theorem and count/ordinary-mask reductions leave two swapped one-nonendpoint cases with the following clock limits:
[
\text{(A)}\quad 0^h\ a\ 0\ 1^{h+1},\quad a=(h+2)/p,
\qquad
\text{(B)}\quad 0^h\ 1\ a\ 1^{h+1},\quad a=(h+1)/p.
]
Each first head block of (h) zeros and final tail block of (h+1) ones is regular, meaning clock deviations are (O(\delta)). Only the extra zero or one adjacent to the nonendpoint may be slow, and its clock tends to that endpoint with no rate assumption. We prove both impossible. Scalar clock letters are not output weight rows.

We use the exact ordinary moment rule and effective row
[
\beta_m^T=p!b^T A^{p-m}.
]
The ideal density for the latter is (p!(1-t)^{p-m}/(p-m)!); applying an (A) to a formal tree-vector polynomial corresponds to integrating its ideal scalar function from zero to (t). For all allowed grades, errors in a bounded-coefficient polynomial combination of moments are (O_p(\delta)). This is just the unary extension and root-sum tree factorial rule.

## 1. A nonendpoint followed by a slow zero

Let (v=c_h) be the last regular head clock, (a_\nu=c_{h+1}\to(h+2)/p), (b_\nu=c_{h+2}\to0) the slow extra zero, and (w=c_{h+3}\to1) the first regular tail clock. Set (m=h+3) and (eta=\beta_m). As in the preceding odd two-nonendpoint proof, the alternative row
[
\beta'{}^T=\frac{p!}{h!}b^T\prod_{j=m+1}^p(c_jI-C)
]
has the same effective moments to (O_p(\delta)), since its (h) final factors are regular one clocks. Testing both rows on the unique tall path (A^{m-1}\mathbf1) gives (\beta'_m/\beta_m\to1); hence the real coefficient cap and regularity at (w) give (|\beta_m|=O_p(M\delta^h)).

Define
[
F(t)=\prod_{j=1}^{h-1}(t-c_j),\quad G(t)=(t-v)F(t),\quad
D_0=\beta^T(C-a_\nu I)(C-b_\nu I)AF(c),\quad
D_1=\beta^T(C-b_\nu I)AG(c),\quad
D_2=\beta^TA[(C-a_\nu I)G(c)].
]
Each has effective grade at most (m=h+3), and exact support isolates stage (m). The same shifted-mask identity as in the preceding odd two-nonendpoint argument is purely algebraic and does not require (b_\nu) to be separated from zero. To spell out the undivided form, let
[
S_0=D_0/[(w-a_\nu)(w-b_\nu)],\quad
S_1=D_1/(w-b_\nu),\quad
L_v=\beta_m a_{m,h}F(v),\quad
L_a=\beta_m a_{m,h+1}F(a_\nu),\quad
L_b=\beta_m a_{m,h+2}F(b_\nu).
]
The divisors defining (S_0,S_1) tend to nonzero numbers. Exact expansions are
[
S_0=L_v+L_a+L_b,
\qquad S_1=(a_\nu-v)L_a+(b_\nu-v)L_b,
\qquad D_2=(b_\nu-a_\nu)(b_\nu-v)L_b .
]
Consequently
[
D_2=(b_\nu-v)[S_1-(a_\nu-v)(S_0-L_v)].
\tag{1}
]
All observed clocks are bounded. The effective moment targets bound (S_0,S_1), and (L_v=O_p(M^2\delta^{h+h-1})\to0) by the coefficient cap, since every head difference in (F(v)) is (O(\delta)). The bracket in (1) is bounded and (b_\nu-v\to0), so (D_2\to0).

On the other hand (G(t)\to t^h), and its ideal integrated target in (D_2) is (t^{h+2}/(h+2)-a t^{h+1}/(h+1)). The effective top power moments are ((h+2)!) and (p(h+1)!). Therefore
[
D_2\longrightarrow h!(h+1-pa)=-h!\ne0 ,
]
a contradiction. No division by the slow zero or by any pair of head clocks has been used.

## 2. A slow one preceding the nonendpoint: rescaled tail moment rank

Use observed clocks (w=c_{h+1}\to1) (the extra slow one), (a_\nu=c_{h+2}\to a=(h+1)/p) (the nonendpoint), and denote the regular terminal (N=h+1) stages by (T\), with clocks (1+O(\delta)). Write (\varepsilon=w-1), (G_\nu(t)=\prod_{i=1}^h(t-c_i)), and (E_\nu(t)=G_\nu(t)(t-a_\nu)). This polynomial annihilates all stages except the slow one and (T\), and (E_\nu(1)\to1-a\ne0).

### 2.1. The slow clock has a nonvanishing rescaled output weight

The ordinary moment of (E_\nu(t)(t-1)^h), degree (2h+1\le p-1), tends to
[
(-1)^h\int_0^1 t^h(1-t)^h(t-a)dt
=(-1)^h(1/2-a)\int_0^1 t^h(1-t)^hdt\ne0 .
]
The regular tail contribution vanishes by (M\delta^h\to0); every head node and the nonendpoint are killed exactly. Thus
[
b_{h+1}\varepsilon^h\longrightarrow\lambda\ne0,
\quad
\lambda=\frac{(-1)^h(1/2-a)}{1-a}\int_0^1t^h(1-t)^hdt.
\tag{2}
]
In particular (\varepsilon\ne0) eventually, (M|\varepsilon|^h\gtrsim1), and (\delta/|\varepsilon|\to0) as a consequence of (M\delta^h\to0). No sign assumption on (\varepsilon) or the weights is needed.

Define ordinary regular-tail moments (m_j=\sum_{i\in T}b_i(c_i-1)^j), and total one-cluster moments
[
U_j=b_{h+1}\varepsilon^j+m_j.
]
For (j=h), (U_j\to\lambda); for (j>h), (U_j\to0), by (2) and the cap on the regular tail. All lower (U_j) converge by descending induction: the moment of (E_\nu(t)(t-1)^j), degree at most (p-1) for (j<h), equals (E_\nu(1)U_j) plus a linear combination of known higher (U_k), with bounded convergent polynomial coefficients. Its actual ordinary moment converges, and (E_\nu(1)\) stays away from zero. This argument does not suppose the individual lower (m_j) remain bounded.

It follows that the rescaled regular-tail moments satisfy
[
\widetilde m_j=\varepsilon^{h-j}m_j\longrightarrow
\begin{cases}
-\lambda&0\le j<h,\\
0&j\ge h.
\end{cases}
\tag{3}
]
For (j<h) this follows by subtracting (b_{h+1}\varepsilon^h) from (\varepsilon^{h-j}U_j); for (j=h) use (m_h\to0). For (j>h) the explicit bound
[
|\widetilde m_j|\le C_p M\delta^h(\delta/|\varepsilon|)^{j-h}\to0
]
holds for every fixed needed degree. Signed powers of (\varepsilon) in (3) are well-defined since it is nonzero eventually.

### 2.2. A tall vector has a nonzero last mixed moment

Use (f=A^{h+1}\mathbf1), of order (h+2). By strict triangularity it vanishes on all first (h+1) stages, in particular the slow one, and is supported only at the nonendpoint and (T\).

The ordinary physical weight at the nonendpoint has a finite nonzero limit: isolate it by the degree-((p-1)) product of every other observed clock factor. The factor at (a_\nu) tends to (a^h(a-1)^{h+2}\ne0); the limiting ordinary integral of that polynomial is (\int_0^1t^h(t-1)^{h+2}dt\ne0).

The degree-(N=h+1) product of all regular tail clock factors, multiplied by (f), has grade ((h+2)+N=p) and isolates its nonendpoint contribution. Its ideal integral is (\int_0^1t^{h+1}/(h+1)!\,(t-1)^Ndt=(-1)^N W), where (W=(h+1)!/p!). Consequently
[
b_{h+2} f_{h+2}\longrightarrow W/(1-a)^N
]
and (f_{h+2}\) is bounded and convergent. The unscaled tail mixed moments (k_j=\sum_{i\in T}b_i(c_i-1)^j f_i), (0\le j\le h), converge by the corresponding ideal integral and subtracting this one non-tail contribution. The last one has the explicit limit
[
k_h\longrightarrow k_*=(-1)^h W\left(\frac{p}{h+1}-\frac1{1-a}\right)
=(-1)^h W\frac{p}{(h+1)(h+2)}\ne0 .
\tag{4}
]
The full squared moment of (f) has grade (2(h+2)-1=p), so its tail squared moment converges as well, since the only non-tail term is bounded and convergent.

### 2.3. Rescaled tail Gram matrix

On the regular tail use the scaled coordinates (x_i=(c_i-1)/\varepsilon) and scaled signed weights (widetilde b_i=\varepsilon^h b_i). Form the Gram matrix of functions (1,x,\ldots,x^h,f) using only these (N=h+1) tail stages and scaled weights. It factors through their (N) coordinates, so its rank is at most (N) for every tableau.

Its polynomial block entries are exactly (\widetilde m_{i+j}). By (3) their limit has invertible top-left (h\times h) anti-triangular block (antidiagonal (-\lambda\ne0)) and last row/column zero. Its mixed last-vector entries are (\varepsilon^{h-j} k_j), which tend to zero for (j<h) and to (k_*\ne0) for (j=h). Its final diagonal entry is (\varepsilon^h\sum_{i\in T}b_i f_i^2\to0). Thus its limiting matrix has rank (h+2): eliminating the invertible size-(h) polynomial block leaves the invertible matrix (\begin{pmatrix}0&k_*\\k_*&0\end{pmatrix}).

This contradicts rank at most (h+1=N), a closed condition. Hence the second swapped geometry is also impossible. The rescaling was essential: the unscaled lower terminal-cluster moments can diverge because they cancel the slow-one contribution.

## Exact replay (symbolic)

See `verify.py` for the exact symbolic replay.

Scope: every real (p)-stage tableau with all grade-(le p) residuals allowed, in the two exact clock-limit geometries of the common reduction. No assumption of bounded coefficients, nonnegative weights, distinct endpoint clocks, or exact lower order is made. Together with odd monotone and two-nonendpoint exclusions this closes the odd sharp-cap obstruction after independent audit.
