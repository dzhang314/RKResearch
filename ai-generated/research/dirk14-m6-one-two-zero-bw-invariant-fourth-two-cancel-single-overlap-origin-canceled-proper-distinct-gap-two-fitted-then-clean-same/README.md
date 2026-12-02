# Real DIRK14 M6 (1,2): two contacts, one new fitted successor, then the same-clock clean row

**Exact scope.** Use the original real ordinary width-19 order-14
M6 double gain \(E_7\to E_8\) with full \(E_{11}\),
\((k,z)=(1,2)\), all numerical \(bw\) pools zero, \(F_4=U_f\),
\(J_*=\gcd(G,S)\) rooted at \(0,a\) with \(a\) proper,
sole shared head \(\gcd(G,K)=x-a\), and actual reverse-core
clock \(\theta\ne a\). The distinct earlier \(h_a<i_a\)
has mismatch \(\Delta=f(a)+u(a) w_{h_a}\ne0\),
\(f=G/J_*,u=S/J_*\), and exactly two earlier exterior
contacts. After the required first later fitted head
\(r\), assume the second new actual \(E_7\) trace is the
literal clean \(i_a\). This branch is impossible for
**either** physical \(h_a\) diagonal. The distinct clean,
second fitted, other counts and \(\theta=a\) are separate.

## 1. Actual protected inputs, not a division of the uncorrected Y

Use the
[two-contact physical cut](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-gap-two-clean-first-and-fitted-cut/README.md).
In its notation \(R\) is the five other proper fixed
nodes, \(S_0=R\cup\{a\}\), \(f\) monic on \(R\),
\(\eta=a f(a)\ne0\), \(T=I[xf]\), and the new fitted
clock \(r\notin S_0\cup\{0\}\) has zero actual diagonal.
The protected \(E_6\) inputs \(\widetilde P'_v\) for
\(0\le v\le4\) and their actual advances are zero
through the true \(r\)-raw. Their scalar \(\widetilde p'_v\)
has anchor zero and fixed samples \(T(t)t^v/y'_t\) at
\(S_0\), and their actual weighted quotient model uses
\(\Omega'=(x-r)\Omega\), \(y'_t=y_t/(t-r)\).
Here \(\Omega'\) is their true earlier exterior hull of
degree three.
This does **not** divide \(Y=AR_6\) by \(x-r\), and
\(y'_a\) is a calibrated sample, not a wrong polynomial
evaluation under a nonzero \(h_a\) diagonal.

Suppose the next genuine trace after \(r\) is actual
clean \(i_a\) (exists before the terminal; the protected
\(v=0\) input has nonzero clean value).
Causality gives
\(I\widetilde p'_v(a)=A_{i_a i_a}\widetilde p'_v(a)\);
subtract \(a\) times one equation from the next.
With the scalar cardinals \(C_s\) on \(\{0,a\}\cup R\)
this yields four consecutive zero moments at \(s\in R\)
with weights \((s-a)T(s)I C_s(a)/y'_s\).
The \(a\) term cancels exactly even if the actual clean
diagonal is zero. Nonzero fixed primitive guards
\(I C_s(a)\ne0\) and the usual five-site leading
coefficients give, up to one genuine common nonzero scale,
\[
 y'_s=d_s=(s-a)T(s)I C_s(a) f'(s)\quad(s\in R).
\]
The calibrated \(q=y'_a\ne0\) is still free.
This normalization only rescales \(u\) with \(y'\) in
the necessary polynomial sampling \(\Omega'(t)=u(t)T(t)/y'_t\);
it does not alter any physical weight or clock.

## 2. A fixed cubic and the true lower primitive eliminate r

Let \(B_s\) be cardinals on \(R\) and \(O_t\) on \(S_0\).
The genuine degree-three cap on \(\Omega'\) forces the
nonzero affine or constant \(u(x)=u_0+u_1x\) into the
line
\[
 m_0u_0+m_1u_1=0,\qquad
 m_k=\sum_{s\in R}[x^4]B_s\, T(s)s^k/d_s.
\]
The two coefficients are not simultaneously zero by
exact fixed arithmetic. Thus its representative
\((m_1,-m_0)\) gives the fixed cubic
\[
 F(x)=\sum_{s\in R} B_s(x) (m_1-m_0 s)T(s)/d_s
\]
proportional to the actual \(\Omega'\), and \(F(r)=0\).
The leading coefficient is nonzero, and this does not
assume \(u\) has nonzero slope.

The physical-cut theorem provides the **grade-four**
source \(P_-=(C-a)(x\Omega(c)+g)\), with scalar
\(x(x-a)\Omega\) and true advance zero through \(r\).
The six samples of the true grade-five output quotient
after division by \(\Omega'\) have cap \(P_3\).
When \(F(r)=0\), the genuine scalar for this test is,
up to the same harmless normalization,
\[
 p_r(x)=x(x-a)\frac{F(x)}{x-r}
       =x(x-a)\frac{F(x)-F(r)}{x-r}.
\]
The second expression defines a polynomial in \(x,r\)
using the full difference quotient before evaluation.
It has degree at most four in \(x\) and two in \(r\);
there is no division by a possibly zero clock difference.
With \(\tau_t(r)=I p_r(t)/T(t)\),
the two forbidden coefficients of the six true
quotient samples are exactly
\[
 A_k(r)+q B_k(r)=0,\quad k=4,5,\qquad
 A_k(r)=\sum_{t\in R}[x^k]O_t\,d_t \tau_t(r),\quad
 B_k(r)=[x^k]O_a\,\tau_a(r).
\]
This is a true grade-four test with the **original**
factor \(x-a\); replacing it by \(x-r\) would change
the source. The determinant
\(D(r)=A_4 B_5-A_5 B_4\) of degree at most four is
necessary with no division by a slope, \(q\), or individual
primitive. In particular if a primitive at \(a\) were
zero, that value is not discarded by this determinant.
No original \(Y_r\) assumption or reverse cut is used.

The exact seven rows given by \(r^k F\) for \(0\le k\le3\)
and \(r^k D\) for \(0\le k\le2\) have rank seven in
degrees zero through six. Thus \(1\) is in their span
over the fixed characteristic-zero coefficient field,
excluding every root of \(F\) and \(D\) together.
No special real-root or repeated-root census is needed.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Standard uses modular Lagrange, exact polynomial gcd
and padded coefficient rank. Direct uses rational
Vandermonde, literally integrates each power of the
two-variable difference quotient and checks rank by
independent reverse elimination. The claim is lifted
from the fixed nonzero minors at all six assignments
over complete split primes 1237, 1361, 202751, 202987.
Leading 429, all root differences and primitive
denominators, \(d_s,T(s),\eta\), the line pivot,
and the cubic/quartic leading coefficients pass.
No physical unknown is reduced. No Lean and no
unrestricted width conclusion.
