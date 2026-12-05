# General odd-order sharp-cap obstruction: two nonendpoint clocks

Status: full written proof, exact standalone SymPy replay passes, and independent benchmark audit passes all sections (including shifted mixed identity, unbounded normalization, Gauss resultants, tail moment/square grades and augmented rank). Uses the colleague's shifted Newton masks to avoid a duplicate longer asymmetric rank proof and a tail Hankel rank obstruction in the remaining balanced case. This packet is only the odd two-nonendpoint branch, to complement the general chronology and all-even proof.

## Statement and input lemmas

Let (p=2r+1), (r\ge3), and let a sequence of real (p)-stage explicit Runge–Kutta tableaux satisfy
[
M=\max(1,\max|a_{ij}|,\max|b_i|),\quad
\delta=\max_{|t|\le p}|t!b^T\Phi_t(A)-1|,\quad
M^2\delta^{p-4}\to0.
]
There is no such sequence with two nonendpoint clock limits. The newer uniform distance-at-least-two tall-clock identity implies the two nonendpoints are contiguous between initial zeros and terminal ones, all other clocks regular (within (O(\delta)) of their endpoints). We also use the independently reviewed separated zero-prefix Newton cap and excessive regular clock count, as well as effective row
[
\beta_m^T=p!b^TA^{p-m}.
]
Its support ends at stage (m), and for weight vectors through order (m) the ideal scalar integration density is (p!(1-t)^{p-m}/(p-m)!); a polynomial combination of those targets has error (O_p(\delta)) times its coefficient norm. This follows directly by unary extension of each tree. Ordinary clock moments integrate every polynomial of degree at most (p-1) with the same norm-controlled error.

Write (h) for the number of leading zero clocks, (N=p-h-2) for the number of final one clocks, and (a_\nu=c_{h+1}, b_\nu=c_{h+2}) for the two exceptional clocks along the sequence. Let (a,b) denote their extended-real limits. These scalar letters denote clocks rather than the output weight row. All head clocks are (O(\delta)), all tail clocks (1+O(\delta)). In particular (M\delta^{r-1}\to0) follows from the cap assumption.

The separated-prefix cap forces (h\le r-1) (if (h\ge r), its coordinate mask would require (M\delta^{h-1}\gtrsim1)). The excessive regular clock argument with two nonendpoints forces (N\le r+1). Since (h+N=2r-1), the only cases are
[
(h,N)=(r-2,r+1)\quad\text{or}\quad(r-1,r).
]
The argument below also works at (p=7), where the sharp exponent is already separately established.

## 1. Ordinary and effective masks imply a common compatibility equation

Put (m=h+3) and (w=c_m\to1) (the first tail clock). Within the effective row (\beta=\beta_m) use the alternative row
[
\beta'{}^T=\frac{p!}{(N-1)!}b^T\prod_{j=m+1}^p(c_j I-C),
\qquad C=\operatorname{diag}(c).
]
It has the same support and moment targets up to (O_p(\delta)) for grades at most (m), since the final (N-1=p-m) clocks are (1+O(\delta)). Pairing both rows with (A^{m-1}\mathbf1), which is supported only at stage (m) within this prefix, gives (\beta'_m/\beta_m\to1); both paired moments tend to one by their tree targets. Consequently
[
|\beta_m|=O_p(M\delta^{N-1}).
]

Define the observed head-node polynomials
[
F(t)=\prod_{i=1}^{h-1}(t-c_i),\qquad v=c_h,\qquad G(t)=(t-v)F(t).
]
They tend coefficientwise to (t^{h-1}) and (t^h), with errors (O(\delta)). Let
[
D_0=\beta^T(C-a_\nu I)(C-b_\nu I)A F(c),\quad
D_1=\beta^T(C-b_\nu I) A G(c),\quad
D_2=\beta^T A[(C-a_\nu I)G(c)] .
]
All three have effective order at most (m=h+3). By exact triangular support and the clock factors, each isolates stage (m). In particular (S_0=D_0/[(w-a_\nu)(w-b_\nu)]=\beta_m(AF(c))_m), (S_1=D_1/(w-b_\nu)=\beta_m(AG(c))_m). Distinctness of the nonendpoints from the endpoint limits guarantees the displayed divisors are eventually nonzero, even if a nonendpoint is unbounded.

Let (L_j=\beta_m a_{mj}F(c_j)) for (j=h,h+1,h+2), denoted (L_v,L_a,L_b). Earlier input stages are annihilated exactly by (F), so
[
S_0=L_v+L_a+L_b,\quad
S_1=(a_\nu-v)L_a+(b_\nu-v)L_b,\quad
D_2=(b_\nu-a_\nu)(b_\nu-v)L_b .
]
The regular head and tail factors give
[
L_v=O_p(M^2\delta^{N-1+h-1})=O_p(M^2\delta^{p-4})\to0.
]
Thus there is the exact identity
[
\frac{D_2}{b_\nu-v}=S_1-(a_\nu-v)(S_0-L_v).
\tag{1}
]
Here the divisor is eventually nonzero since (b) is a nonendpoint.

The ordinary polynomial
[
G(t)(1-t)^{N-1}\,
\frac{(t-a_\nu)(t-b_\nu)}{(1+|a_\nu|)(1+|b_\nu|)}
]
has degree (p-1). It kills all head and exceptional nodes, while its remaining values are (O(\delta^{N-1})). Since (N-1\ge r-1), its moment tends to zero. The effective target of (D_0/[(1+|a_\nu|)(1+|b_\nu|)]) is, up to an error tending to zero, a fixed nonzero constant times the integral of this polynomial: integrate (F\to t^{h-1}) once to (t^h/h\), and compare (G\to t^h). The normalized polynomial factors stay bounded, so this comparison and its moment error are uniform for unbounded exceptional clocks. It follows that (S_0\to0), since the two normalized factors (w-a_\nu,w-b_\nu) have absolute values bounded away from zero.

The other two effective moment targets are
[
D_1=h!(h+2-pb_\nu)+O_p(\delta(1+|b_\nu|)),\quad
D_2=h!(h+1-pa_\nu)+O_p(\delta(1+|a_\nu|)).
\tag{2}
]
For example, the integrated polynomial for (D_1) tends to (t^{h+1}(t-b_\nu)/(h+1)); for (D_2) to (t^{h+2}/(h+2)-a_\nu t^{h+1}/(h+1)). The effective top moments of (t^{h+2}) and (t^{h+1}) are ((h+2)!) and (p(h+1)!), giving (2).

Both nonendpoints cannot be unbounded: their normalized product would tend to a nonzero constant, contradicting the ordinary integral above. If only (b_\nu) is unbounded, the left side of (1) tends to zero by (2), while (S_1\to p h!\) and its other right-hand term tends to zero, contradiction. If only (a_\nu) is unbounded, divide (1) by (a_\nu): the left side tends to (-p h!/b\ne0), while the right side tends to zero. Thus both nonendpoints are finite. Taking limits in (1) now gives the central compatibility equation
[
\boxed{b(h+2-pb)=(1-b)(h+1-pa).}
\tag{3}
]
No nonzero output weight or clock separation assumption was needed to obtain this equation; all its divisors were guarded by the distinct endpoint limits.

## 2. Smaller head: (h=r-2,N=r+1,p=2h+5)

Use the ordinary polynomial (G(t)(1-t)^{h+1}(t-a_\nu)(t-b_\nu)) and its product by (t). Their degrees are (p-2,p-1); they kill the head and exceptional nodes and their tail values are (O(\delta^{h+1})=O(\delta^{r-1})). Their moments tend to zero, hence (P_2(t)=(t-a)(t-b)) is orthogonal to (1,t) against (t^h(1-t)^{h+1}).

For beta density (t^{A-1}(1-t)^{B-1}), its monic degree-two orthogonal polynomial has root sum (2(A+1)/(A+B+2)), product (A(A+1)/[(A+B+1)(A+B+2)]); these follow by solving its two moment equations using the first four beta moments. Here
[
a+b=\frac{2(h+2)}{p},\qquad ab=\frac{h+1}{2p}.
]
On replacing (a=(a+b)-b) in the left minus right of (3) and reducing modulo the displayed monic quadratic for (b), the remainder is (-(h+3)(2b-1)). Thus (3) requires (b=1/2), at which the quadratic has value (-1/(4p)\ne0). This rules out the smaller head.

## 3. Balanced head: (h=r-1,N=r=h+1,p=2h+3)

The ordinary integral in Section 1 says (P_2(t)) is orthogonal to (1) against the symmetric density (\rho(t)=t^h(1-t)^h); by its beta moments
[
2pab-p(a+b)+h+2=0,
\quad\text{equivalently}\quad
(a-1/2)(b-1/2)=-1/(4p).
\tag{4}
]
In particular (a,b) are distinct and neither is (1/2). They can still be outside ([0,1]).

Let (T) be the final (N=h+1) stages and (m_j=\sum_{i\in T} b_i(c_i-1)^j). For (j\ge h), the regular tail cap gives (m_j\to0). Lower moments converge by the triangular moment argument: the polynomial (E_\nu(t)=G(t)(t-a_\nu)(t-b_\nu)) kills all non-tail nodes, has bounded coefficients and (E_\nu(1)\to P_2(1)\ne0). The ordinary moments of (E_\nu(t)(t-1)^j) have degree at most (p-1) for (j\le h-1). Their expansions in (t-1), starting with (E_\nu(1)m_j), determine successive limits for (j=h-1,h-2,\ldots,0).

If (m_{h-1}\to0), its triangular moment target gives
[
\int_0^1 \rho(t)P_2(t)/(1-t)\,dt=0.
]
Together with (4), this is orthogonality to (1,t) against (\rho(t)/(1-t)=t^h(1-t)^{h-1}). Therefore (a+b=2(h+2)/p,\ ab=(h+2)/(2p)). Reducing (3) modulo this quadratic for (b) gives the remainder (-2(h+2)b+h+3). Its resultant with the monic quadratic is exactly
[
-\frac{h^2+4h+5}{2h+3}\ne0 .
]
Thus this critical vanishing tail moment is impossible.

It remains that (m_{h-1}\) has nonzero limit. The limiting Hankel matrix (H=(m_{i+j})_{0\le i,j\le h}) then has rank (h), with invertible anti-triangular top-left block of size (h) and last row/column zero.

Use the tall weight vector (f=A^{h+1}\mathbf1), of order (h+2), supported only at the second nonendpoint and tail. The physical weight at that second nonendpoint is bounded and bounded away from zero: use the ordinary moment of (\rho(t)(t-a_\nu)), degree at most (p-1). Its endpoint contributions vanish by the regular cap, first nonendpoint is killed, and its limiting integral is \((1/2-a)\int\rho\ne0) by (4). The factor (\rho(b)(b-a)\ne0).

Set (W=(h+1)!/p!) and (\theta=1-b\ne0). The degree-(N) product of tail clock factors, multiplied by (f), has tree grade ((h+2)+N=p). By exact support it isolates the second nonendpoint, and the ideal integral of (t^{h+1}/(h+1)!\,(t-1)^N) is ((-1)^N W). Thus (b_{h+2} f_{h+2}\to W/\theta^N), and (f_{h+2}) has finite limit. Its squared tail moment converges, since the full squared moment has grade (2(h+2)-1=p), and the off-tail squared term converges finitely.

For (0\le j\le h), the mixed tail moments with ((c-1)^j) converge by the ideal integral for (f) and subtracting its non-tail value. In particular the last coordinate of that mixed vector has limit
[
h_f=(-1)^h W\left(\frac{p}{h+1}-\frac1\theta\right)\ne0 .
]
Indeed its vanishing would give (b=(h+2)/p), which by (4) forces (a=0), excluded.

The augmented tail Gram matrix for the vectors (\mathbf1,c-\mathbf1,\ldots,(c-\mathbf1)^{\odot h},f) factors through the (N=h+1) tail coordinates with their signed diagonal weights, so has rank at most (h+1) at every tableau. All entries converge. In the limit, eliminate the invertible top-left size-(h) block of (H). Its remaining (2\times2) block is
[
\begin{pmatrix}0&h_f\\h_f&*\end{pmatrix}
]
with determinant (-h_f^2\ne0). Hence limiting rank is (h+2>N), contradicting the closedness of rank at most (N). This completes the balanced case and all odd two-nonendpoint geometries.

## Exact replay

The following self-contained SymPy script checks the beta quadratic, ideal target factorials, shifted-mask identity, both compatibility remainders and resultant, and the final nonzero projection. It is a supplement to the analytic estimates and rank proof, not an enumeration of orders.

See `verify.py` for the exact symbolic replay.

Independent mathematical review and exact symbolic replay passed.
