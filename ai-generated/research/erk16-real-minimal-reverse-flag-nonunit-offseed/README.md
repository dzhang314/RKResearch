# A minimal real reverse flag requires a living nonunit offseed stage

The following elementary reverse-order obstruction applies to the original tableau, not to any replacement obtained by merging stages. At the real width-26 grade-eight rank-ten midpoint, it rules out the entire high-label, sixteen-seed, offseed-midpoint branch with zero actual \(F_5\) seed trace. It does not require either ninth-rank value, the forward Lobatto leakage, or any assumption about the ordinary fit \(P_0\).

## 1. The general signed reverse obstruction

Let \(N=A^{\mathsf T}\) for a real strictly lower triangular \(A\). Put
\[
 \mathbf y=\mathbf1-A\mathbf1,\quad Y=\operatorname{diag}(\mathbf y),
 \quad \mathbf d=2N(Y\mathbf b)-Y^2\mathbf b,\quad
 D_j=\{\mathbf d\odot Q(\mathbf y):\deg Q\le j-1\}.
\]
The **seed sites** are the physical indices \(i\) with \(d_i\ne0\). Assume the ordinary reflected moments through degree seven, \(\mathbf d^{\mathsf T}\mathbf y=0\), and the actual inclusions
\[
 ND_j\subseteq D_{j+1}\quad(1\le j\le3),\qquad
 N(Y^{m+1}\mathbf b)-\frac{Y^{m+2}\mathbf b}{m+2}\in D_{m+1}
               \quad(0\le m\le5).
\tag{1}
\]
Then \(Y\mathbf b\) is **not** supported on the seed sites. Thus at least one actual \(d_i=0\) has \(b_i\ne0\) and \(c_i\ne1\). The ordinary moments mean \(\sum_i b_i y_i^k=1/(k+1)\) for \(0\le k\le7\); neither the individual weights nor the numerical clocks are prescribed or assumed positive.

Suppose \(Y\mathbf b\) were supported on the seed sites. There are at least four distinct reflected seed clocks: if the distinct-clock hull \(H\) had degree at most three, the supported sum \(\sum_i y_i b_i H(y_i)^2=0\) would equal the strictly positive integral \(\int_0^1 XH(X)^2\,dX\). By the first ordinary moment there is a latest original physical stage \(r\) with \(y_r b_r\ne0\). Strictness gives \(d_i=0\) for every \(i>r\) and \(d_r=-y_r^2b_r\ne0\). Thus the first seed in reverse physical order has reflected clock \(a=y_r\ne0\).

On the physical seed coordinates put
\[
 w_i=\frac{y_i b_i}{d_i},\qquad
 (Tf)_i=\frac{(N(\mathbf d\odot\mathbf f))_i}{d_i},
\tag{2}
\]
where a seed vector is extended by zero offseed and a polynomial input denotes its actual clock values. The first seed has \(w_r=-1/a\). Both \(T\) and (1) use the original physical rows: a read at a seed can only use seed coordinates preceding it in reverse physical order. Write \(R_m\) for an actual normalized polynomial partner,
\[
 (T(X^m w))_i-\frac{y_i^{m+1}w_i}{m+2}=R_m(y_i),
                    \qquad \deg R_m\le m .
\tag{3}
\]

### Repeated early clocks do not alter the Newton coefficients

Use the first four **distinct** reflected seed clocks in reverse physical order. Two copies of the same clock \(x\) strictly before the first occurrence of the fourth distinct clock have the same \(w\)-value. If \(x=0\) this is immediate. Otherwise let \(\Sigma\) contain the distinct seed clocks in the possible predecessor lists of those two copies, including \(x\), so \(|\Sigma|\le3\). On subtracting (3) at the equal-clock copies and using any polynomial \(Q\) of degree at most five, one obtains
\[
 (T(Qw))_i-(T(Qw))_j
          =(w_i-w_j)\,x^{-1}\int_0^x XQ(X)\,dX.
\tag{4}
\]
Choose \(Q=(X-x)\prod_{\xi\in\Sigma\setminus\{x\}}(X-\xi)^2\). The actual left side is zero: every possible strictly preceding seed input is a root, whether or not a tap is nonzero. After scaling \(X=xt\), the coefficient of \(w_i-w_j\) is
\[
 -x^2\int_0^1 t(1-t)\prod_{\xi\in\Sigma\setminus\{x\}}(xt-\xi)^2\,dt\ne0.
\]
This covers signed clocks, arbitrary physical multiplicities, and all interspersed offseed stages. It does not identify the actual physical rows or require their individual taps to match.

### The first four distinct reads give only two modes

Write these clocks as \(x_1=a,x_2,x_3,x_4\). During the Newton calculation rescale \(w\) and \(R_m\) by \(-a\), so the first value becomes one. Put \(\psi_j=\prod_{\ell=1}^j(X-x_\ell)\) and let \(L_j(m)\) be Newton coefficient \(j\) of the values of \(X^m w\) at the four first-occurrence coordinates in this rescaling. Thus \(\alpha_j=L_j(0)\), and \(\alpha_0=1\).

By (1), \(T\psi_j\) is represented by a polynomial of degree at most \(j+1\) for \(0\le j\le2\). It vanishes at the first \(j+1\) distinct reads: every physical predecessor at any of those first occurrences has a clock among the first \(j\) nodes. Hence \(T\psi_j=\tau_j\psi_{j+1}\). At the first \(j+2\) distinct reads, the actual predecessor inputs \(X^m w\) can be replaced by their degree-at-most-\(j\) Newton interpolant on \(x_1,\ldots,x_{j+1}\). For duplicates, this uses (4), not any presumed collapse of stages. The coefficient at degree \(j+1\) in (3), using \(X\psi_j=\psi_{j+1}+x_{j+1}\psi_j\), gives
\[
 \bigl((m+2)\tau_j-1\bigr)L_j(m)=x_{j+2}L_{j+1}(m)
                              \qquad(0\le m\le j\le2).
\tag{5}
\]

Suppose first \(u=x_3\ne0\) and \(v=x_4\ne0\). Let \(h=\alpha_1\). If \(h=0\), the \(m=0\) relations give \(\alpha_2=\alpha_3=0\), and \(j=m=1\) gives \(\tau_1=1/3\). Thus the four sampled values are constant; \(x_2=0\) would already contradict \(w=0\) there.

If \(h\ne0\), set \(\ell=1+x_2h\) and \(D=3\ell-2uh\). The \(j=1\) relations give
\[
 \tau_1D=\ell,\quad \alpha_2=\frac{h(2uh-\ell)}{uD},
 \quad B\coloneqq L_2(1)=\frac{2h\ell}{D},\quad
 M\coloneqq L_2(2)=\ell+uB=\frac{3\ell^2}{D}.
\]
Here \(D\ne0\): \(D=0\) would give \(\ell=0\), then \(uh=0\).
At \(j=2\) one has \(L_3(1)=2\tau_2\alpha_2\),
\(L_3(2)=B+vL_3(1)\) and \(\tau_2(3B-2v\alpha_2)=B\). The latter coefficient \(3B-2v\alpha_2\) cannot vanish, since that would give \(B=\alpha_2=0\) and \(h=B-u\alpha_2=0\). Thus the \(m=2\) relation at \(j=2\), after multiplication by that coefficient, reads
\[
 (B+2v\alpha_2)M-3vB^2
                 =\frac{6h\ell^3(u-v)}{uD^2}=0.
\tag{6}
\]
Since \(h,u,D\ne0\) and \(u\ne v\), equation (6) forces \(\ell=0\); in particular, \(x_2\ne0\) and \(h=-1/x_2\). Back in (5), \(\tau_1=\tau_2=0\) and \(L_1(1)=L_2(1)=L_3(1)=0\). The four sampled values now satisfy \(Xw=a\) in the rescaling, i.e. the reciprocal mode.

For the possible zero clocks, no division by that clock is needed.
* If \(x_3=0\), the first two clocks are nonzero. The \(j=1\) equations say \((2\tau_1-1)h=0\) and \((3\tau_1-1)(1+x_2h)=0\). If \(h=0\), one obtains constant values at the first two and \(\tau_1=1/3\). Otherwise \(h=-1/x_2\), giving reciprocal values there. In either case the third read is exactly the known reflected-zero read.
* If \(x_4=0\), the first three clocks are nonzero. The three \(j=2\) equations imply exactly one of \(\alpha_2,L_2(1),L_2(2)\) is nonzero: at most one can select its coefficient \((m+2)\tau_2-1=0\), and if all three vanished then \(\alpha_1=0\) and \(L_2(2)=1\). If only \(\alpha_2\ne0\), both \(Xw\) and \(X^2w\) are affine on the three proper nodes; since the latter is \(X\) times the former there, \(Xw\) is constant, giving the reciprocal mode. If only \(L_2(2)\ne0\), then \(\alpha_2=\alpha_1=0\), giving the constant mode and \(\tau_1=1/3\) by (5). The middle option would require \(1+(x_2+x_3)h=0\), \(\tau_1=1/2\) and \(1=(2x_3-x_2)h\) from (5), contradicting \(3x_3h\ne0\).

### An actual ordinary moment rules out either mode

Return to the normalization in (2). In the constant mode we claim the polynomial identity \(R_1=-TX/a+X^2/(3a)\): the right side is affine since \(\tau_1=1/3\), and (3) identifies its values at the first two distinct proper seeds, where preceding physical seed inputs already satisfy \(Xw=-X/a\). Any repeated predecessors satisfy that equality by (4). In the reciprocal mode \(R_2+TX=X^2/4\) analogously holds at the first three distinct proper seeds, or the first two and the distinct reflected-zero seed if \(x_3=0\). Each equality uses (3) and \(X^2w=-X\) on that row's predecessors; both sides have degree at most two. Therefore this is again an identity of polynomials. These arguments do not deduce that individual taps between equal-clock sites vanish.

Start with those known initial physical seeds, including any reflected-zero seed already reached. In the constant mode, if \(Xw=-X/a\) on all processed seeds, the next seed's actual degree-one read and the identity for \(R_1\) give \(y_i^2(w_i+1/a)=0\). In the reciprocal mode the degree-two read and the identity for \(R_2\) give \(y_i^2(y_iw_i+1)=0\). In both cases this extends the input identity, including automatically at \(y_i=0\); strictness allows induction through the entire reverse physical seed order.

Since \(Y\mathbf b\) is supported on seed by assumption, the resulting identities extend to all physical sites. The constant mode gives \(\sum_i b_i y_i^2=-\mathbf d^{\mathsf T}\mathbf y/a=0\); the reciprocal mode gives \(\sum_i b_i y_i^3=-\mathbf d^{\mathsf T}\mathbf y=0\). But the actual ordinary values are \(1/3\) and \(1/4\), respectively. This proves the obstruction.

## 2. Application to the original width-26 zero fifth trace

Use the [actual minimal reverse flag](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md#1-exact-minimal-reverse-flags-and-the-original-terminal) and the [paid real order conditions](../erk16-paid-physical-weak-ingress/README.md#1-what-transfers-without-a-numerical-exceptional-prime). In the original real width-26, order-16, \(f_8=10\), zero-first-reverse-seed, \(\dim L_6=6\) chart, \(D_j=L_j\) through six: the numerical marks have rank \(j\) (there are at least eight labels), are in the actual flag, and \(\dim L_j=j\). The literal unary recursion pays \(ND_j\subset D_{j+1}\), and the actual reflected monomial residual with input \(Y^{m+1}\mathbf b\) is in \(L_{m+1}=D_{m+1}\). These are exactly (1). The signed first moment also follows directly from ordinary order four:
\[
 \mathbf d^{\mathsf T}\mathbf y
 =2\mathbf b^{\mathsf T}(I-C)A(\mathbf1-\mathbf c)-\mathbf b^{\mathsf T}\mathbf y^{\odot3}
 =2(1/2-1/3-1/6+1/8)-1/4=0 .
\]

Now assume at least fifteen numerical quadratic seed labels on sixteen physical seed sites, an offseed component of \(P=E_8^\perp\), and zero actual \(F_5\) seed trace. The [original zero-fifth carrier proof](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-sixteen-zero-fifth-flag/README.md) already shows that **each individually live offseed site** is at \(c=1\): its rank-nine equality allows either the sole live terminal or two living sites on the same unit clock. Thus \(Y\mathbf b\) is supported on seed. This contradicts Section 1 and closes the entire stated zero-fifth trace case, including both types of offseed terminal structure.

No conclusion here assumes a zero signed aggregate, Lobatto weights, a physical duplicate policy, or the ninth-rank scalar separation. Nonzero fifth seed trace, other reverse-rank and first-seed cases, and the unrestricted stage-count interval remain outside this result.
