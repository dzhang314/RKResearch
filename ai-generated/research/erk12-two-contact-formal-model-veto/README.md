# A full-profile obstruction to two consecutive cofactor contacts

This gives a general local obstruction for the two-pole order-twelve search. It excludes every choice of the fifth and sixth designated clocks once the actual profiles of the original first four designated stages have the stated full formal span. The proof uses neither a numerical approximation nor a fixed choice of the early mesh. In particular, the first scalar contact equation is a consequence of causality and the span hypothesis, not an ansatz. This does not exclude arbitrary 19-stage ERK methods.

## Statement

Use reflected clocks \(T=1-X\), and let
\[
 \boldsymbol\Psi_t\coloneqq \frac{t!}{|t|}\boldsymbol\Phi_t(A),
 \qquad
 (Jf)(T)\coloneqq \int_T^1 f(u)\,du.
 \tag{1}
\]
Let \(J_5\) be a polynomial of degree five with \(J_5(1)\ne0\). In the order-twelve application it is the monic Jacobi polynomial for \(T(1-T)\). Let \(R\ne0\) have degree at most two, and set
\[
 \mathcal W(T)\coloneqq J_5(T)/R(T),\qquad
 E_{t,i}\coloneqq (A\boldsymbol\Psi_t)_i-
             \frac{(1-T_i)^{|t|}}{|t|}.
 \tag{2}
\]
All stages and coefficients in this statement are real.

Consider a strictly lower-triangular prefix beginning with the origin at \(T=1\), containing four designated stages with distinct clocks other than \(1\), and \(e\) other stages. The other stages, called exceptional coordinates below, may have arbitrary profiles. In particular no output or mirror mass assumption is made about them. We seek an extension by two further consecutive physical stages at designated clocks \(s,r\), distinct from one another and the previous designated clocks, neither equal to \(1\). All six designated clocks avoid the zeros of \(J_5\) and \(R\).

Require the actual primitive traces at the designated stages to have the same cofactor polynomials:
\[
 E_{t,i}=\mathcal W(T_i)F_t(T_i),\qquad
 F_t=0\ (|t|\le3),\quad
 \deg F_t\le |t|-3\ (4\le|t|\le6).
 \tag{3}
\]
This is the literal lower and size-six trace required in the constant-multiplier two-pole order-twelve continuation. Only the lower traces through size five are needed to describe the profile model before the extension.

For every original tree with \(|t|\le6\), put \(f_t(T)=(1-T)^{|t|-1}\). Its weight vector on the designated stages has the form
\[
 \Psi_{t,i}=f_t(T_i)+\mathcal W(T_i)p_t(T_i),
       \qquad \deg p_t\le2.
 \tag{4}
\]
Indeed the normalized rooted recursion is a product of child primitives multiplied by their sizes. The children have total size at most five, so at most one of them has size at least four. Equation (3) for those children gives (4) with the degree asserted. The polynomial \(p_t\) is uniquely determined by its values on the first four designated clocks. At the origin the profile is \(f_t(1)\). The formula on a new designated stage is the same whenever the lower traces are retained.

Write \(\mathbf d_t\) for the deviations \(\Psi_{t,i}-f_t(T_i)\) at the \(e\) exceptional coordinates, and suppose that the actual tuples
\[
 (f_t,\mathbf d_t,p_t),\quad |t|\le6,
 \quad\text{span}\quad
 \mathbb R[T]_{\le5}\oplus\mathbb R^e\oplus\mathbb R[T]_{\le2}.
 \tag{5}
\]
This is a rank condition on the original tree profiles *and their ideal polynomial components*, not simply on their unaugmented physical vectors.

**Theorem.** Under (5), no such two-row extension satisfying (3) exists.

## Both causal contact equations

Let \(H_4\) be the monic nodal polynomial of the first four designated clocks. Put \(H_5(T)=(T-s)H_4(T)\). For the five designated stages including \(s\), define the functional
\[
 \Gamma_5(f)\coloneqq\sum_{H_5(u)=0}\gamma_u f(u),
 \qquad
 \gamma_u\coloneqq \frac{1}{\mathcal W(u)H_5'(u)}.
 \tag{6}
\]
The weights are nonzero. The divided-difference identity for (3) says that \(\sum\gamma_u E_{t,u}=0\) for every \(|t|\le6\). Thus, writing \(A_u\) for the full actual row at the indicated clock, the row
\[
 \mathbf L^\top\coloneqq \sum_{H_5(u)=0}\gamma_u A_u
 \tag{7}
\]
has \(\mathbf L^\top\boldsymbol\Psi_t=\Gamma_5(Jf_t)\). By (5), comparison of the independent three components of these linear identities gives the following:
* \(\mathbf L^\top\) vanishes at every exceptional coordinate;
* it annihilates the vectors supported on the first four designated stages with entries \(\mathcal W(u)p(u)\), for all \(p\) of degree at most two;
* its action on every scalar polynomial \(f\) of degree at most five is \(\Gamma_5(Jf)\).

Causality makes the coefficient of the fifth stage itself zero. The four weights \(L_u\mathcal W(u)\) on the first four designated stages annihilate all quadratics. Their common nullspace is one-dimensional, with elements proportional to \(1/H_4'(u)\). Consequently \(L_u=c(u-s)\gamma_u\) on those four stages for some scalar \(c\). The only other possible coefficient is the old origin's. On polynomials that vanish there, this proves the necessary first contact equation
\[
 \Gamma_5(Jf)=c\,\Gamma_5((T-s)f)
 \quad\bigl(f\in(T-1)\mathbb R[T]_{\le4}\bigr).
 \tag{8}
\]

For the second contact use the five-node subset consisting of the first four stages and the sixth stage \(r\), omitting \(s\). Define \(\Gamma'_5\) by (6) with \(H'_5(T)=(T-r)H_4(T)\) in place of \(H_5\). The corresponding causal row is the weighted sum of the rows of this subset. On all prior stages the formal data in (5) are unchanged: (4) still holds at the fifth stage with the same polynomial \(p_t\). Hence the causal row again annihilates the exceptional coordinates and the honest-coordinate values \(\mathcal W p\) for every quadratic \(p\). It may now have coefficients on all five prior designated stages. The five weights that annihilate the quadratics are precisely the rows
\[
 \frac{P_1(u)}{H_5'(u)}\quad(H_5(u)=0),\qquad
            \deg P_1\le1.
\]
Consequently
\[
 \Gamma'_5(Jf)=\Gamma_5(P_1f)
 \quad\bigl(f\in(T-1)\mathbb R[T]_{\le4}\bigr).
 \tag{9}
\]

With \(H_6(T)=(T-r)H_5(T)\), define \(\Gamma_6\) as in (6) using the six nodes and \(H_6\). Directly from the weights,
\[
 \Gamma_6((T-r)f)=\Gamma_5(f),\qquad
 \Gamma_6((T-s)f)=\Gamma'_5(f).
 \tag{10}
\]
Since \(r\ne s\), subtracting (8) from (9) gives an affine polynomial \(Q(T)=u+vT\) with
\[
 \Gamma_6(Jf)=\Gamma_5(Qf)
 \quad\bigl(f\in(T-1)\mathbb R[T]_{\le4}\bigr).
 \tag{11}
\]
The barycentric identities also give
\[
 \Gamma_5(J_5)=\Gamma_5(TJ_5)=0,\qquad
 \Gamma_6(J_5)=0.
 \tag{12}
\]
For example, \(\Gamma_5(TJ_5)=\sum uR(u)/H_5'(u)=0\), because the numerator has degree at most three. All these deductions depend on actual early profiles, rather than on a presumed higher adjoint.

## Contradiction when a signed Hankel matrix has rank three

First \(c\ne0\). Otherwise (8) would annihilate the subspace \(J((T-1)\mathbb R[T]_{\le4})=(T-1)^2\mathbb R[T]_{\le4}\). The latter space, together with \(J_5,TJ_5\), spans every polynomial of degree at most six: the classes of those two polynomials modulo the double root at \(1\) are independent since \(J_5(1)\ne0\). Equation (12) would therefore force \(\Gamma_5=0\) on all polynomials of degree at most four, contrary to its nonzero weights on five distinct nodes.

For polynomials \(f\) with \(f(1)=0\) and \(\deg f\le4\), we may use (8) and (11) on \(f,Tf,Jf\). The integration identity \(J(Tf)-J(Jf)=TJf\), together with (10) and (11), gives
\[
 \Gamma_5((1+Q)Jf)=\Gamma_5((T-r)Qf).
 \tag{13}
\]
The same integration identity applied with (8) yields
\[
 (1+c)\Gamma_5(TJf)=
             c\Gamma_5((T+cs)(T-s)f).
 \tag{14}
\]
Suppose \(c\ne-1\) and the bilinear pairing
\[
 (g,p)\longmapsto \Gamma_5((T-1)gp),
 \qquad g\in\mathbb R[T]_{\le3},\quad
        p\in\mathbb R[T]_{\le2},
 \tag{15}
\]
has rank three. Inserting (8) and (14) into (13) shows that the polynomial
\[
 (1+u)c(T-s)+\frac{vc}{1+c}(T+cs)(T-s)-(T-r)(u+vT)
 \tag{16}
\]
is annihilated against every first argument of (15). It has degree at most two, so must vanish identically. Its quadratic coefficient is \(-v/(1+c)\), giving \(v=0\). The linear coefficient now gives \(c(1+u)=u\); in particular \(u\ne0\). The constant coefficient gives \(u(r-s)=0\), contrary to the distinct clocks.

## All rank-drop exceptions

It remains to justify rank three or obtain a separate contradiction. Use \(X=1-T\), \(\ell=1-s\ne0\), and the moments
\[
 m_j\coloneqq\Gamma_5((T-1)X^j),\qquad d\coloneqq1/c.
 \tag{17}
\]
Equation (8) on \((T-1)X^j\) reads
\[
 (d+j+2)m_{j+1}=(j+2)\ell m_j,\qquad j=0,\ldots,4.
 \tag{18}
\]
The first five moments cannot all be zero: their measure has five nonzero weights \((T_i-1)\gamma_i\) at distinct nodes.

If \(d\notin\{-2,-3,-4,-5,-6\}\), then \(m_0\ne0\) and (18) determines the moments. The determinant of the first three rows and columns of the moment matrix, divided by \(m_0^3\ell^6\), is
\[
 \frac{24d^2(d+1)}
      {(d+2)^3(d+3)^3(d+4)^2(d+5)}.
 \tag{19}
\]
It is nonzero unless \(d=-1\), since \(d\ne0\). Thus (15) has rank three whenever this generic case does not have \(d=-1\); the preceding contradiction applies.

If \(d=-k\) for \(k=2,3,4,5,6\), then (18) forces \(m_0,\ldots,m_{k-2}=0\). For \(k=6\) this is already impossible. Otherwise \(m_{k-1}\ne0\). For \(k=2,3,4\) the following \(3\times3\) minors are nonzero, with columns indexed \(0,1,2\) and row index \(i\) giving entries \(m_{i+j}\):
| \(k\) | Rows | Determinant |
|---:|---|---|
| 2 | \(0,1,2\) | \(-m_1^3\ell^3\) |
| 3 | \(0,1,2\) | \(-m_2^3\) |
| 4 | \(1,2,3\) | \(-m_3^3\) |

Therefore only \(d=-1\) and \(d=-5\) remain.

For \(d=-1\), equation (18) gives \(m_j=m_0(j+1)\ell^j\). In the variable \(X\), the functional on degree at most six is consequently
\(\Gamma_5(g)=\Gamma_5(1)g(0)-m_0g'(\ell)\).
Let \(\widehat H_5(X)\) be the monic nodal polynomial in \(X\), with \(\ell\) a simple root. The polynomial \(X\widehat H_5(X)\) vanishes at the five nodes. Its evaluation by this displayed formula, however, is
\[
 -m_0\ell\,\widehat H_5'(\ell)\ne0.
\]
This excludes the confluent rank-two exception using the actual distinct clocks.

For \(d=-5\), the zeros \(m_0,\ldots,m_3\) yield
\(\Gamma_5(T^j)=M_0\) for \(0\le j\le4\), where \(M_0\ne0\) by interpolation at the five nodes. Equation (11) on \(f=T-1\) has zero right side. As \(J(T-1)=-(T-1)^2/2\), it follows that \(\Gamma_6((T-1)^2)=0\). Put \(N_j=\Gamma_6(T^j)\). By (10), \(N_{j+1}=M_0+rN_j\) for \(0\le j\le4\). The zero second moment is thus
\[
 0=N_2-2N_1+N_0=(r-1)\{M_0+(r-1)N_0\}.
\]
Since \(r\ne1\), this gives \(N_0=M_0/(1-r)\ne0\), and the recurrence gives \(N_j=N_0\) for \(0\le j\le5\). Hence \(\Gamma_6(J_5)=N_0 J_5(1)\ne0\), contradicting (12).

All cases are excluded. The argument in fact uses only characteristic-zero field algebra and formal integration of polynomials.

## The span condition is literal and achievable

For the previous exact distinct-old-clock five-contact prefix in the sibling dossier, there are four exceptional coordinates, namely the two nonorigin old rows, rough row and helper. The formal space in (5) has dimension \(6+4+3=13\). Applying both recursions to the first four designated donor rows gives ranks \(6,9,13\) through tree sizes \(4,5,6\), respectively, in both real embeddings of the rough-clock quadratic. The replay checks these ranks using the actual old and rough/helper deviations and actual cofactor polynomial coefficients, not substitutes for their values. Thus the fixed prefix obstruction is a special case of the theorem. A search that continues with different clocks or taps must earn an actual rank drop of at least one in (5), or leave the stated consecutive two-pole trace architecture.

## Replay

The small determinant and exceptional minors in the proof are independently symbolic identities. The replay also checks the actual rank certificate from the pinned prior dossier. Run with Python 3 and SymPy:
~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
python3 -B replay.py | cmp - replay.expected.txt
~~~
An optional first argument to the replay specifies the path to the prior dossier when it is not in the default sibling location. No Lean formalization is asserted.
