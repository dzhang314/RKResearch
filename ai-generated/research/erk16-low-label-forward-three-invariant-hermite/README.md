# Five chronological heads exclude a fully invariant grade-three pure space

**Theorem.** In the original real strictly explicit 25-stage order-sixteen chart with \(f_8=9\), zero first reverse seed and \(\dim L_6=7\), suppose there are at most three numerical quadratic-seed labels and the invariant part of \(L_4\) has rank three. Let \(V\) be the maximal clock-invariant part of \(F_5\). Then
\[
                              F_3=V,\qquad \dim V=2
\tag{1}
\]
is impossible. In particular, in the three-label chart with \(\mathbf b\odot\mathbf q=0\) and seven or eight nonorigin silent stages, the physical support of \(\mathbf q\) cannot occupy two numerical clocks. If there are exactly seven nonorigin silent stages, \(\mathbf q\) is supported on a single original stage. The last two conclusions use the [small-defect census](../erk16-low-seed-silent-axis-saturation/README.md) and the [grade-three-head exclusion](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md).

## 1. Five genuine head reads before the first nonzero clean read

Put \(\mathbf c=A\mathbf1\). The [true two-clock-advance argument](../erk16-low-seed-silent-axis-saturation/README.md#1-two-actual-one-rank-chains-and-the-weighted-trace) gives, on original coordinates,
\[
 F_m=V+\mathbf w\,\mathbb R[X]_{\le m-3}(\mathbf c)
                       \quad(4\le m\le7).
\tag{2}
\]
At \(m=4\) the upper inclusion follows by comparing one further clock mark in \(F_5\). The lower equality follows because the actual paid outgoing gain from the invariant \(F_3=V\) gives \(f_4\ge4\), while (2) has dimension four. The class of \(\mathbf w\) modulo \(V\) has at least seven nonzero distinct clock components, by the original rank-nine marked space. The same weighted calculation puts all of \(\mathbf b\odot F_5\) in the invariant reverse space \(U\) of dimension three.

For any \(\mathbf v\in V\), the powers \(\mathbf v^{\odot2}\in F_6\) and products \(\mathbf v\odot\mathbf w\in F_7\) are supported only on the at-most-two clocks of \(V\). Their polynomial classes in (2) have degrees at most four and vanish on at least five quotient clock components, so these products are in \(V\). Thus \(V\) is again a pair of clock-homogeneous indicator blocks, exactly as in the [grade-three-head quotient](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#1-the-actual-invariant-part-is-a-pair-of-clock-homogeneous-blocks). The generator \(\mathbf w\) is constant on each block; subtract the block values so it is zero there.

Use the same causal read map and section as in that proof, with \(\boldsymbol\lambda\) the reduced constant, \(\mathbf x\) the reduced clocks and \(\mathbf g\) the reduced generator. Also at every numerical clock with a nonzero head entry \(g_i\), keep the earliest such head read and subtract a multiple of it from each later nonzero read with that same clock to make the later entries zero. This causal row change commutes with clock marking and does not change the kernel. The section is adjusted by its causal inverse, so \(T\) is still strictly lower triangular. Call a read a head if \(g_i\ne0\), otherwise clean. The retained heads now have distinct numerical clocks and still have \(\lambda_i=1\): they were unchanged individual reads outside the blocks.

The original primitive and advance identities in this exact quotient are
\[
\begin{aligned}
 T(\boldsymbol\lambda\odot \mathbf x^{\odot m})
   &=\frac{\boldsymbol\lambda\odot\mathbf x^{\odot(m+1)}}{m+1}
                +\mathbf g\odot\pi_m(\mathbf x),
                         &&1\le m\le6,\quad\deg\pi_m\le\max(1,m-2),\\
 T(\mathbf g\odot\mathbf x^{\odot\ell})
   &\in\mathbf g\,\mathbb R[X]_{\le \ell+1}(\mathbf x),
                         &&1\le\ell\le3,\\
 T\mathbf g&\in\mathbf g\,\mathbb R[X]_{\le2}(\mathbf x).
\end{aligned}
\tag{3}
\]
Indeed \(AV\subseteq F_4\) puts all section corrections in \(\mathbf g\mathbb R[X]_{\le1}(\mathbf x)\). Both \(\mathbf w\) and \(C\mathbf w\) belong to \(F_4\), \(C^2\mathbf w\) belongs to \(F_5\), and \(C^3\mathbf w\) belongs to \(F_6\); their genuine unary advances give the last two lines. The degree-\(m\) scalar primitive discrepancy is in \(F_{m+1}\), giving the first line by (1)–(2). The exceptional constant input in the last line really is allowed degree two.

There is a clean read with \(\lambda_i x_i\ne0\). In fact original real scalar quadrature forces at least eight numerical clocks with an individually live site, and at most three of these clocks support \(U\). Outside the latter clocks an original live site is outside the two blocks and has \(g_i=0,\lambda_i=1\), both unchanged by the repeated-head elimination. Pick the first clean read with \(\lambda_i x_i\ne0\). Its predecessors that are clean have all scalar inputs \(\lambda_j x_j^m=0\) for \(m\ge1\). By (3), this first nonzero clean row annihilates four marked head columns \(\mathbf g\odot\mathbf x^\ell\) for \(0\le\ell\le3\). If it had only four or fewer preceding distinct heads their local coefficients would all vanish by Vandermonde. This would give zero in its first scalar primitive instead of the nonzero output \(\lambda_i x_i^2/2\). There are therefore at least five preceding distinct heads.

## 2. What two consecutive Hermite tests force

Use the first \(n\) of those heads, for \(n=4,5\) and also \(6\) if a sixth head precedes the selected clean read. Write \(x_1,\ldots,x_n\) for their distinct clocks. Earlier clean scalar and head inputs vanish, so scale the restricted head block by dividing its output rows by \(g_i\) and multiplying input columns by \(g_i\). The top Newton coefficient on an output sampled at the first \(n\) heads is \(t_n\) times the top Newton coefficient on the first \(n-1\) input heads, for some scalar \(t_n\). Indeed strictness means the last input can be ignored, and by (3) the functional vanishes on input polynomials of degree at most \(n-3\). This includes the exceptional constant advance: its degree two is still strictly below \(n-1\) for \(n\ge4\).

Put \(\Lambda_n(X)=\prod_{i=1}^n(X-x_i)\) and \(k_i=x_i^2/g_i\). For \(1\le m\le n\) the correction \(\pi_m\) has degree below \(n-1\). Taking top Newton coefficients in (3) and writing \(H(X)=X^{m-1}\) gives
\[
 \sum_{i=1}^n \frac{x_i^2 H(x_i)-t_n(x_i-x_n)(X^2H)'(x_i)}
                         {g_i\Lambda_n'(x_i)}=0
                       \qquad(\deg H\le n-1).
\tag{4}
\]
Here \(t_n\ne0\), since otherwise interpolation on the \(n\) distinct nodes would force all \(k_i=0\), and only one clock can be zero.

There is a unique numerator \(B_n\) of degree at most \(n-2\) representing the functional (4) by the sum of simple-pole coefficients of
\(H B_n/[\Lambda_{n-1}^2(X-x_n)]\).
Such rational functions are \(O(X^{-2})\) at infinity, so all these functionals annihilate the indicated test space. There are \(2n-1\) value and derivative coordinates (double sites at \(x_i\) for \(i<n\), a simple site at \(x_n\)) and \(n\) independent tests, while the \(n-1\) polynomial coefficients of \(B_n\) give linearly independent functionals by their values on the sites. This proves the claimed representation. Comparing coefficients gives
\[
\begin{aligned}
 B_n(x_i)&=-t_n k_i\Lambda_n'(x_i)&& (i<n),\\
 B_n(x_n)&=k_n\Lambda_n'(x_n),\\
 \frac{B_n'(x_i)}{B_n(x_i)}
   &=\frac{\Lambda_n''(x_i)}{\Lambda_n'(x_i)}
            +\frac2{x_i}-\frac{1+1/t_n}{x_i-x_n}
                                &&(i<n,\ k_i\ne0).
\end{aligned}
\tag{5}
\]
At a double site with \(k_i=0\) both \(B_n,B_n'\) vanish. In the ratio formula the denominator for that site's principal part contributes
\(\Lambda_n''/\Lambda_n'-1/(x_i-x_n)\), while the actual ratio of the value coefficient to the derivative coefficient in (4) is \(2/x_i-1/[t_n(x_i-x_n)]\).

For consecutive \(n,n+1\), the first value equations in (5) give
\[
  B_{n+1}=\frac{t_{n+1}}{t_n}(X-x_{n+1})B_n
                                      +\alpha_n\Lambda_{n-1}.
\tag{6}
\]
Indeed the difference vanishes at the first \(n-1\) distinct sites and has degree at most \(n-1\). Take the logarithmic derivative at each of those sites with \(k_i\ne0\), using (5). After multiplication by \(t_{n+1}(x_i-x_n)(x_i-x_{n+1})\) this gives
\[
 -\frac{\alpha_n}{k_i}
       =-(x_i-x_n)+t_{n+1}(1+1/t_n)(x_i-x_{n+1}).
\tag{7}
\]
There are at least two such sites because \(n\ge4\) and at most one \(k_i\) is zero. If \(\alpha_n=0\), the right side would be an identically zero affine polynomial, which would force \(x_n=x_{n+1}\). Thus \(\alpha_n\ne0\). A double site with \(k_i=0\) among the first \(n-1\) would make both terms involving \(B_n,B_{n+1}\) vanish to order two in (6) but \(\alpha_n\Lambda_{n-1}\) to order one, impossible. Finally evaluation of (6) at \(x_n\) gives
\(\alpha_n=-t_{n+1}(1+1/t_n)(x_n-x_{n+1})k_n\).
In particular \(k_n\ne0\), and this equality is precisely (7) at \(i=n\). Therefore \(g_i/x_i^2=1/k_i\) is a single affine function of \(x_i\) on the first \(n\) heads, all of whose clocks are nonzero.

## 3. A sixth head contradicts the fifth; five contradict the first clean stop

Use \(n=4\) in the comparison. Write the resulting affine function as \(D(X)=A_0+B_0X\), so
\[
                              g_i=x_i^2 D(x_i)\qquad(1\le i\le4).
\tag{8}
\]
The function \(D\) is nonzero at each of those sites. The first four values of \(B_5\) in (5) show that \(D B_5+t_5\Lambda_5'\) vanishes there, and its degree is at most four; hence it equals \(c\Lambda_4\) for some scalar \(c\). Differentiate at those same sites and use the ratios in (5). The result is
\[
               \frac2{x_i}+\frac{B_0}{D(x_i)}
                        =\frac{1+(1-c)/t_5}{x_i-x_5},
                                      \qquad 1\le i\le4 .
\tag{9}
\]
Clearing denominators gives a polynomial of degree at most two, vanishing at four distinct points. Thus (9) is a rational identity. Its left side has a pole at zero, whether \(D(0)\ne0\) (residue \(2\)) or \(D(0)=0\) (residue \(3\)). Its right side can have a pole there only if \(x_5=0\). But if a sixth head precedes the first clean nonzero read, apply the consecutive comparison at \(n=5\), which requires \(k_5\ne0\), contrary to \(x_5=0\). Hence there are exactly five heads before that clean read.

Let \(a\ne0\) be the clean clock. On all physically earlier reduced coordinates, the two inputs \(\mathbf g\odot\mathbf x^s\) and \(\boldsymbol\lambda\odot\mathbf x^{s+2}D(\mathbf x)\) agree for \(s=1,2\). They agree at the first four heads by (8), at the fifth by its zero clock, and at clean predecessors by the choice of the first clean nonzero read. Strictness and (3) therefore give
\[
                         I_{0,a}(X^3D)=I_{0,a}(X^4D)=0.
\]
After \(X=aZ\), positivity of the weight-\(Z^3\) Gram matrix on affine polynomials forces \(D(aZ)=0\). This contradicts (8), since the first four heads have \(g_i\ne0\). It proves the exclusion.

## 4. Apply this to the small physical quadratic defect

In the three-label case with \(\mathbf b\odot\mathbf q=0\) and seven or eight nonorigin silent stages, the [saturation proof](../erk16-low-seed-silent-axis-saturation/README.md#3-the-genuinely-silent-quadratic-defect-at-seven-and-eight-zeros) puts \(\mathbf q\) in \(V\). If its support uses two numerical clocks, \(\mathbf q,C\mathbf q\) are independent and both in \(F_3\cap V\). Since \(\dim V\le2\), either \(f_3=3\) and the [grade-three-head theorem](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md) applies, or \(F_3=V\) and the present theorem applies. Thus only one numerical quadratic-defect clock remains in these two silent censuses.

At exactly seven zeros the same saturation proof gives at most two physical quadratic-defect sites, whose literal axes belong to \(V\). If there are two, \(V\) is exactly the span of those two individual axes and is an indicator block algebra even if they share a numerical clock. The case \(F_3=V\) is excluded above. Otherwise the clock trace of \(F_3\) modulo \(V\) lies in the constant-generator line by two true marks into \(F_5\); thus an actual member of \(F_3\) can be chosen as the generator. The [grade-three-head proof](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#2-an-exact-scalar-identity-on-the-clean-rows) now applies directly: the needed indicator-block description and block constancy are automatic for individual axes, the generator is in \(F_3\), and \(AV\subseteq F_6\subseteq F_7\) is enough to make every section correction vanish on the clean rows. Its two clean scalar stops again contradict the first two distinct nonzero clean clocks. This leaves exactly one physical quadratic-defect site when there are seven zeros.

This is a written obstruction and an original physical support restriction. It is not a new unconditional stage floor.
