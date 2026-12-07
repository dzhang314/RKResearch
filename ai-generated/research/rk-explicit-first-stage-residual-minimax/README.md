# Exact first-stage residuals: explicit-first implicit RK and Lobatto IIIA

Status: independently audited all-order written supplement to `rk-implicit-stage-residual-minimax`. The stage residual is the value residual of (1) there. The first stage in this supplement is evaluated exactly at the initial state, so its residual is zero. This is a statement about the influence of the *implicit stage solves*, not all finite-precision errors in an explicit-first implementation.

## 1. Eliminate the exact first stage before defining the residual map

Consider any explicit-first RK matrix with an invertible implicit block:
\[
 A=\begin{pmatrix}0&0\\ a&\overline A\end{pmatrix},
 \qquad b^\top=(b_1,\overline b^\top),\qquad
        \overline\ell^\top\coloneqq\overline b^\top\overline A^{-1}.
 \tag{1}
\]
The first stage is \(Y_1=y\) and its slope \(f_1=f(t,y)\) is known exactly. Write \(r\) for the residual on the remaining stage values \(\widehat Y_I\). Multiplying those stage equations by \(\overline\ell^\top\) gives
\[
 \begin{split}
 y_b&=y+h b_1 f_1+h\overline b^\top\widehat f_I,\\
 y_{\overline\ell}&=(1-\overline\ell^\top\mathbf1)y
      +\overline\ell^\top\widehat Y_I
      +h(b_1-\overline\ell^\top a)f_1,\\
 y_{\overline\ell}-y_b&=\overline\ell^\top r .
 \end{split}\tag{2}
\]
In particular, for stiff accuracy the reconstruction is again simply the last stage. No invertibility of the full matrix A is needed. The exact identity also holds for nonlinear f.

For the scalar linear test the implicit-stage residual maps are exactly
\[
 \overline Q(z)\coloneqq z\overline b^\top(I-z\overline A)^{-1},
 \qquad
 \overline P(z)\coloneqq\overline\ell^\top(I-z\overline A)^{-1}
                                   =\overline Q(z)+\overline\ell^\top .
 \tag{3}
\]
Consequently the negative-real minimax theorem of the preceding packet applies directly: if the implicit weights are positive and their diagonal matrix \(\overline B\) satisfies \(\overline B\overline A+\overline A^\top\overline B\succeq0\), the unique optimal constant correction is \(\overline\mu=\overline\ell/2\), with radius \(\|\overline\ell^\top\|_{\overline B^{-1}}/2\). The possibly signed explicit weight \(b_1\) is not part of this residual norm.

The output reconstruction row reflects the exact first-stage slope, which also changes its connection to the scalar stability function. Put
\[
 \theta\coloneqq b_1-\overline\ell^\top a,\qquad
 \zeta\coloneqq1-\overline\ell^\top\mathbf1 .
 \tag{4}
\]
Using the scalar stage equations and \(T=(I-z\overline A)^{-1}\) gives
\[
 R(z)=z\theta+\zeta+\overline\ell^\top T\mathbf1+
                              z\overline\ell^\top T a .
\tag{5}
\]
Thus boundedness of R as \(z\to-\infty\) already forces \(\theta=0\), and then \(R_\infty=\zeta-\overline\ell^\top\overline A^{-1}a\). In general this is **not** \(\zeta\). Stiff accuracy implies \(\theta=\zeta=0\) whether or not the method has bounded stability.

## 2. Sharp paid-tree Gram bound with the initial quadrature mass removed

Assume ordinary order at least p, positive implicit weights, and \(\theta=0\) (e.g. bounded negative-real stability or stiff accuracy). Put
\[
 q\coloneqq\lfloor(p-1)/2\rfloor,\qquad N\coloneqq q+1 .
\]
For \(0\le j\le q\), let \(e_j\) be the implicit block of \(j!A^j\mathbf1\). For j≥1 the full stage vector is zero in its explicit first entry. The same paid rooted-sum pairings as in the preceding theorem give
\[
   e_i^\top\overline B e_j=\frac1{i+j+1}-b_1\,\delta_{i,0}\delta_{j,0}.
\tag{6}
\]
Moreover \(\overline\ell^\top e_0=1-\zeta\) and \(\overline\ell^\top e_j=1\) for j≥1. For j=1 use \(\overline\ell^\top(\overline A\mathbf1+a)=\overline b^\top\mathbf1+b_1=1\); for j≥2 use the corresponding paid chain and its zero first entry.

The Gram (6) is the polynomial form
\[
 \langle P,Q\rangle_{\rm act}
   \coloneqq \int_0^1 P(t)Q(t)\,dt-b_1P(0)Q(0)
 \quad(\deg P,\deg Q\le q).
\tag{7}
\]
It is positive semidefinite, since it is realized by positive implicit weights, and the reconstruction functional on it is \(P\mapsto P(1)-\zeta P(0)\). Write \(k_0\) for the degree-q Legendre endpoint kernel at zero:
\[
 k_0(t)=\sum_{j=0}^q(2j+1)(-1)^jL_j(t).
\]
Here \(L_j\) denotes the shifted Legendre polynomial, normalized by \(L_j(1)=1\). In the ordinary integral inner product, \(k_0\) represents evaluation at zero. It satisfies \(k_0(0)=N^2,\ k_0(1)=(-1)^qN,\ \|k_0\|^2=N^2\). The subspace of polynomials vanishing at zero and the line spanned by \(k_0\) remain orthogonal for (7); on the first subspace the integral inner product is unchanged, and on the line the squared norm becomes \(N^2(1-b_1N^2)\). Thus necessarily
\[
                         b_1\le\frac1{N^2}.
 \tag{8}
\]
This does not require \(b_1\ge0\).

On the subspace vanishing at zero, the squared norm of evaluation at one is \(N^2-1\): it is the full endpoint norm squared \(N^2\), minus the projection onto \(k_0\), whose squared contribution is \(k_0(1)^2/\|k_0\|^2=1\). On the line, the reconstruction value is \(N((-1)^q-N\zeta)\). Orthogonal addition now gives
\[
 \boxed{\quad
 \|\overline\ell^\top\|_{\overline B^{-1}}^2
       \ge N^2-1+
          \frac{((-1)^q-N\zeta)^2}{1-b_1N^2}
       \quad\text{if } b_1<1/N^2 .
 }\tag{9}
\]
If equality holds in (8), the line maps to the zero implicit-stage vector and its reconstruction value must vanish: \(\zeta=(-1)^q/N\). In that exceptional case the lower bound is \(N^2-1\). In the strict case (7) is positive definite and e_0,...,e_q are independent, so (9) is equality when the number of implicit stages is N. This proof uses only ordinary order conditions and elementary positive Gram geometry, not stage order.

For stiff accuracy \(\zeta=0\), so the exceptional case is impossible and (8) is strict. As the reconstruction is the final implicit stage, its norm squared is \(1/b_s\). We have the joint endpoint-weight restriction
\[
 \frac1{b_s}\ge N^2-1+\frac1{1-b_1N^2},
                  \qquad s\ge N+1 .
 \tag{10}
\]
In particular, with positive implicit weights the ordinary order of a stiffly accurate explicit-first method is at most \(2s-2\). The stage bound here is obtained from the paid Gram, not from a general assumption of collocation.

### 2.1 The next even-order Gram entry

There is a directly analogous refinement at even ordinary order \(p=2q+2=2N\). Assume the strict Gram case \(b_1<1/N^2\), put \(D=1-b_1N^2\) and \(C_N=\binom{2N}{N}\), and consider the relative principal residual of the root with two N-vertex chains:
\[
 r_*\coloneqq(2N+1)(N!)^2 b^\top(A^N\mathbf1)^{\odot2}-1 .
 \tag{10a}
\]
The implicit part of \(N! A^N\mathbf1\) has all its pairings against \(e_0,\ldots,e_q\) paid, while its squared norm is \((1+r_*)/(2N+1)\). The monic polynomial of degree N orthogonal to the smaller degrees for the modified product (7) is
\[
 m(t)=\frac{L_N(t)}{C_N}
      +\frac{b_1(-1)^N}{C_ND}k_0(t).
\]
Indeed the first term pairs in (7) with P as \(-b_1(-1)^N P(0)/C_N\), and \(\langle k_0,P\rangle_{\rm act}=D P(0)\). Map this residual polynomial to the extra chain stage vector by the same monomial rule. Its image w is orthogonal to the earlier span, and
\[
 \begin{split}
 \|\mathbf w\|_{\overline B}^2
    &= \frac{C_N^{-2}+r_*}{2N+1}-\frac{b_1 C_N^{-2}}{D},\\
 \overline\ell^\top\mathbf w
    &= \frac{1-b_1N(N+1)-(-1)^N\zeta}{C_ND}.
 \end{split}\tag{10b}
\]
The first identity is the modified integral norm of m plus the unpaid squared-norm defect; the second is its evaluation at one minus \(\zeta\) times its evaluation at zero.

Nonnegativity of the first quantity gives the necessary principal-defect constraint
\[
 \boxed{\quad C_N^2 r_* \ge \frac{(2N+1)b_1}{D}-1 .\quad}
 \tag{10c}
\]
In particular an exact extra tree \(r_*=0\) forces \(b_1\le1/(N+1)^2\), even though not all order-\((2N+1)\) conditions were paid. If the reconstruction value in (10b) is nonzero, the norm of w is strictly positive, and the lower bound (9) gains the additional positive term
\[
  \frac{(2N+1)[1-b_1N(N+1)-(-1)^N\zeta]^2}
       {D^2\,[1+C_N^2r_*-(2N+1)b_1/D]} .
 \tag{10d}
\]
This is ordinary orthogonal projection of the same functional onto one extra direction. If that value is zero, (9) remains valid, including when w vanishes.

For the Lobatto example below, equation (10c) is itself sharp: the active dimension is N, so w=0, \(b_1=1/[N(N+1)]\), and \(r_*=(N+1)/(N C_N^2)\). Thus the endpoint-weight sharpness and nonzero extra-tree defect are compatible consequences of the same paid Gram.


## 3. Lobatto IIIA attains the endpoint bound

For completeness, the following all-order collocation example supplies sharpness of (10) and will also demonstrate that the accretivity assumption in Section 1 is sufficient but not necessary.

Let \(n=s-1\ge1\). Use the distinct nodes in \([0,1]\) of
\[
 \pi(t)\coloneqq t(t-1)L_n'(t),
\tag{11}
\]
including both endpoints. Shifted Legendre orthogonality and the simple roots of \(L_n\) give the \(n-1\) interior derivative roots. For their Lagrange polynomials \(\lambda_i\), take
\[
 a_{ij}=\int_0^{c_i}\lambda_j(t)\,dt,\qquad
 b_j=\int_0^1\lambda_j(t)\,dt .
\]
This is the Lobatto IIIA tableau. Write \(\mathcal Q\) for its quadrature functional, and \(\mathcal A\) for the operation of integrating a polynomial and interpolating its values at the Lobatto nodes. Thus \(\mathcal A\) on degree at most n polynomials represents the full matrix A.

The quadrature is exact through degree \(2n-1\). Indeed a polynomial division by \(\pi\) reduces the integral error to \(\int\pi u\) with \(\deg u\le n-2\); integration by parts reduces this to the integral of \(L_n\) times a polynomial of degree at most n−1, which is zero. The first endpoint's Lagrange polynomial is
\[
 \lambda_0(t)=\frac{(1-t)L_n'(t)}{L_n'(0)} .
\]
As \(L_n'(0)=(-1)^{n+1} n(n+1)\) and \(\int L_n=0\), integration by parts gives \(b_1=1/[n(n+1)]\). Reflection gives the same \(b_s\). Each interior weight is positive by applying the quadrature to \(t(1-t)[L_n'(t)/(t-c_i)]^2\), a polynomial of degree \(2n-2\) positive only at that interior node among the nodes. Thus all weights are positive.

The standard collocation order can also be obtained directly from these facts. Integration gives the simplifying stage identities \(A c^{\odot(k-1)}=c^{\odot k}/k\) for \(k\le n+1\), while quadrature and integrating by parts give
\[
     b^\top C^{k-1}A=b^\top(I-C^k)/k,\qquad k\le n-1
\tag{12}
\]
(where \(C=\operatorname{diag}(c)\)). In (12) the polynomial degrees in both scalar quadratures are at most \(2n-1\): integrate \(t^{k-1}\int_0^t \lambda_j\), interchange integrations, then integrate \(\lambda_j(t)(1-t^k)/k\). For a tree of size at most \(2n\), if all root children have size at most \(n+1\), the stage identities immediately give its monomial weight and exact output. Otherwise there is a unique larger child v and light siblings of total size d, with d+1≤n−1. Equation (12) expresses its elementary weight as the difference between the elementary weight of v and that of v with \(d+1\) additional root leaves, multiplied by \(1/(d+1)\) and the reciprocal tree factorials of the light siblings. The latter tree has the original size but a strictly smaller largest root child; v has smaller size. Induction on size and then largest root child therefore gives the exact tree factorial target (the factorial of v with \(d+1\) root leaves is the original size times \(v! /|v|\)). So ordinary order is at least \(2n\). It is exactly \(2n\), because \(t(1-t)L_n'(t)^2\) has degree \(2n\), zero quadrature and strictly positive integral, whereas all smaller moments were exact. The next bush condition fails.

The implicit block is invertible: a slope polynomial \(g\) of degree at most n vanishing at0 has integrated polynomial \(G\) with \(G(0)=G'(0)=0\). If its active stage integrations vanish, G is a scalar multiple of \(\pi\), but \(\pi'(0)\ne0\), so it is zero. The tableau is stiffly accurate and explicit-first. Here \(q=n-1,N=n\), and there are exactly N implicit stages. Inequality (10) is equality:
\[
      \|\overline\ell^\top\|_{\overline B^{-1}}^2
               =1/b_s=n(n+1)=N^2-1+\frac1{1-b_1N^2}.
\tag{13}
\]

## 4. An all-order minimax theorem even without matrix accretivity

**Theorem.** For every Lobatto IIIA tableau with the initial stage evaluated exactly, the unique negative-real constant minimax stage-residual correction is the midpoint, with radius \(\sqrt{n(n+1)}/2\). For n≥3 its active block fails the accretivity assumption of the previous general theorem. The bound therefore requires a row-specific argument, not a full matrix contraction.

We prove the needed bound on the endpoint output row itself.

### Exact polynomial endpoint resolvent

For x>0 consider the full stage resolvent \(I+x A\). A residual polynomial \(r(t)\) of degree at most n gives a solution polynomial \(F'(t)\) where
\[
 F'(t)+x F(t)=r(t)+k\pi(t),\qquad F(0)=0 .
\tag{14}
\]
The finite inverse of differentiation plus x on polynomials is
\(P\mapsto \sum_{j\ge0}(-1)^j P^{(j)}/x^{j+1}\), terminating at the degree of P. Equation (14) determines k uniquely because the value of this inverse applied to \(\pi\) at zero is nonzero. To see this explicitly, use
\[
 A^{(m)}_j\coloneqq\frac{(m+j)!}{j!(m-j)!},\quad
 D_m(x)\coloneqq\sum_{j=0}^{m}A^{(m)}_j x^{m-j}.
\tag{15}
\]
The shifted Legendre endpoint derivatives are \(L_m^{(j)}(1)=A^{(m)}_j\), \(L_m^{(j)}(0)=(-1)^{m+j} A^{(m)}_j\), by Rodrigues' formula. Also \(\pi'=n(n+1)L_n\) by the Legendre differential identity. Thus evaluation at zero of the finite inverse on \(\pi\) is
\((-1)^{n-1}n(n+1) D_n(x)/x^{n+2}\), nonzero by positivity of D_n. This proves the existence and uniqueness of the full stage solution at every x>0, with the correct first value \(F'(0)=r(0)\). In particular the active resolvent has no negative-axis poles.

Let \(\Lambda_x(r)\coloneqq F'(1)\) be the full endpoint functional. Using (14) at one and the finite inverse at zero and one gives, for \(0\le m\le n\),
\[
 \Lambda_x(L_m)=1-\frac{(-1)^m}{x^m}
     \left[D_m(-x)-\frac{D_n(-x)D_m(x)}{D_n(x)}\right].
\tag{16}
\]
These denominators are real polynomials and no limit assumption has been used. In particular
\[
 \Lambda_x(1)=D_n(-x)/D_n(x),\qquad \Lambda_x(L_n)=1.
\]
The factorial coefficients in (15) give directly
\(D_m=(4m-2)D_{m-1}+x^2D_{m-2}\) for m≥2, with \(D_0=1,D_1=x+2\). Alternating the two arguments in this recurrence proves
\[
 D_n(x)D_{n-1}(-x)-D_n(-x)D_{n-1}(x)
                  =2(-1)^{n-1}x^{2n-1}.
\]
Consequently (16) gives \(\Lambda_x(L_{n-1})=1-2x^n/D_n(x)\).

We next remove the first-stage endpoint response. Integrate \(\lambda_0\) by parts. The integral of \(L_n\) from zero to any collocation node is zero by (11) and \(\pi'=n(n+1)L_n\), and the Legendre derivative relation gives
\((1-t)L_n=(L_n-L_{n-1})/2\) at those nodes. Hence in the node algebra
\[
 \mathcal A\lambda_0=
    \frac{(L_n-L_{n-1})/2-(-1)^n}{(-1)^{n+1}n(n+1)} .
\]
Since \(\Lambda_x((I+x\mathcal A)\lambda_0)=\lambda_0(1)=0\), the coefficient \(p_0=\Lambda_x(\lambda_0)\) satisfies
\[
 (-1)^n p_0=\frac{x}{n(n+1)}
                   \frac{x^n-(-1)^nD_n(-x)}{D_n(x)} .
\tag{17}
\]

### Accretivity on the particular endpoint adjoint

Write \(P_x=\overline\ell^\top(I+x\overline A)^{-1}\). In the positive active-weight norm this row has a Riesz representer, interpolated by the unique polynomial g of degree at most n vanishing at zero. Thus \(P_x(r)=\mathcal Q(gr)\) on the polynomials r vanishing at zero. For every j define \(u_j=\mathcal Q(g L_j)\). Because \(g(0)=0\), this is also \(P_x(L_j-(-1)^j\lambda_0)\), or
\[
                       u_j=\Lambda_x(L_j)-(-1)^j p_0 .
\]
Put \(A_j=A^{(n)}_j\) and \(A_{n+1}=0\). Combining (16),(17) yields the especially simple pair
\[
 \begin{split}
 u_n&=\frac{\sum_{j=1}^n (A_j+(-1)^{j+1}A_{j+1}/A_1)x^{n-j}}
                                     {D_n(x)},\\
 u_{n-1}&=\frac{\sum_{j=1}^n (A_j-(-1)^{j+1}A_{j+1}/A_1)x^{n-j}}
                                     {D_n(x)}.
 \end{split}\tag{18}
\]
Indeed their sum is \(2(1-x^n/D_n(x))\), and expanding (17) gives the first numerator. All numerator coefficients are strictly positive: for j≥1,
\(A_{j+1}/A_j=(n-j)(n+j+1)/(j+1)<n(n+1)=A_1\). Equation (18) also extends continuously to x=0.

The distinct shifted Legendre polynomials are orthogonal under \(\mathcal Q\), since the product of distinct degrees≤n has degree≤2n−1. Their squared norms are positive. Thus (18) says the two highest Legendre coefficients of g have the same positive sign. In the centered variable \(t-1/2\), write the two highest ordinary coefficients as a,b (of degrees n,n−1). They too have \(ab\ge0\), since \(L_n\) has centered parity n and positive leading coefficient. Let \(G(t)=\int_0^t g\). The quadrature is symmetric, exact through degree \(2n-1\), and has strictly positive error \(E=\mathcal Q((t-1/2)^{2n})-\int_0^1(t-1/2)^{2n}dt\); the last sign follows from the degree-\(2n\) test polynomial in Section 3, whose leading coefficient is negative. The centered odd moment of degree \(2n+1\) has zero error. The leading centered coefficients of \(gG\) at degrees \(2n+1,2n\) are \(a^2/(n+1),\,ab(1/n+1/(n+1))\). Hence exactly
\[
 \mathcal Q(g\,\mathcal A g)
 = \tfrac12 G(1)^2+
                    E\,ab(1/n+1/(n+1))\ge0 .
\tag{19}
\]
This inequality is only asserted here for the specific endpoint representer g.

The defining adjoint equation \(P_x((I+x\mathcal A)g)=g(1)\) may be used because both g and its integrated node interpolant vanish at zero. By (19) it gives
\[
 \|P_x\|_{\overline B^{-1}}^2=\mathcal Q(g^2)
 \le g(1)=\langle P_x,\overline\ell^\top\rangle_{\overline B^{-1}} .
\]
Expanding a square proves \(\|P_x-\overline\ell^\top/2\|^2\le
\|\overline\ell^\top\|^2/4\) for every x≥0. The lower bound and uniqueness follow from the two endpoint limits of the active residual maps as in the general theorem. Using (13) gives the claimed radius.

To see why the full matrix accretivity test is insufficient for this example, take n≥3 and choose a polynomial g with highest two Legendre coefficients of opposite signs, its degree-zero Legendre coefficient zero, and adjust its degree-one Legendre coefficient so that \(g(0)=0\). Then \(G(1)=0\) and \(ab<0\) in the centered variables. The same exact calculation (19), now without its final sign, gives \(\mathcal Q(g\mathcal A g)<0\). Thus \(\overline B\overline A+\overline A^\top\overline B\) is not positive semidefinite for any n≥3. Yet the endpoint-specific midpoint minimax remains exactly true.

The entire argument concerns the negative real axis and a fixed active-stage value residual norm with the first stage taken as exact. It gives no worst-case bound on the arithmetic of that first-stage slope, on a complex nonnormal generator, or on the nonlinear solver's iteration count. The all-order scalar proof is a useful counterexample to treating full stage-system accretivity as a necessary condition for the output-residual minimax property.

## 5. Exact replay

Run `python -B verify.py` with SymPy 1.14 or compatible. The script uses polynomial coefficient bases modulo the Lobatto node polynomial; no individual algebraic roots or decimal approximations are used. It checks the removed-mass Gram inverse and the extra even-order projection for q=0 through 12, all Lobatto sizes n=1 through 12, 247 independently enumerated paid ordinary trees for n=1 through 4, 638 exact adjoint pairings, ten explicit negative-accretivity witnesses, and the full polynomial endpoint resolvent identities. It additionally confirms the squared-radius gap has nonnegative polynomial coefficients in all twelve finite sizes. The all-order arguments are the written proofs above. An independent proof reader checked Sections 1–4, including the even-order refinement and the row-specific minimax proof; all passed. This is exact arithmetic replay, not a native Lean proof.
