# Sharp first relative coefficient sensitivity at every order

**Theorem.** For every fixed integer \(p\ge6\), a real ordinary \(p\)-stage ERK tableau satisfies
\[
                      \boxed{H_1\delta_{\rm sp}^{p-5}\ge K_p>0,}
 \tag{1}
\]
where \(H_1\) is the first relative coefficient sensitivity of the scalar stability polynomial, and \(\delta_{\rm sp}\) is the maximum factorial-relative residual of the two spine families \(A^r C^j A^k\mathbf1,\ C^r A^k C^j\mathbf1\) through order \(p\), with \(C=\operatorname{diag}(A\mathbf1)\). These definitions are unchanged from the [relative-derivative-conditioning theorem](../erk-near-order-relative-derivative-conditioning). The bound also holds over every ordered field with a positive rational constant by real-closed-field transfer. Its analogous fifth-order result has exponent one.

The matching uniform-split two-singleton construction, already proved for all \(p\ge6\), gives the sharp real full- and spine-residual envelopes
\(\Theta_p(B^{-1/(p-5)})\) under \(H_1\le B\).
Combined with the [joint cap theorem](../erk-near-order-joint-coefficient-first-sensitivity), this makes its exact simultaneous coefficient/sensitivity envelopes valid at **all** orders, not just through twenty. Odd orders \(p\ge7\) have exactly its two minimal exponent pairs \(((p-4)/2,p-4),((p-3)/2,p-5)\); even orders and five attain both individual optima simultaneously. No leading constants or ordinary stage-minimum changes are asserted.

The only missing ingredient in the earlier [orders 8–20 proof](../erk-near-order-first-derivative-sharp-orders8-20) was a parameter-uniform algebraic exclusion for three bivariate ideal moments. We give it here by a finite *degree-certified* polynomial positivity argument, not by testing a large but finite order range. We also replace the old finite Bézout-based local regularization with two explicit nondegenerate Jacobians. All support, normalization, and final swapped-endpoint integral proofs are reused unchanged.

## 1. The generic finite-clock lemma

For positive integers \(h,N\ge2\), put \(p=h+N+2\), \(\lambda=(h+1)/p\), and let \(E_{h,N}\) be the normalized integral on \(0\le Y\le X\le1\) with density \(Y^{h-1}(1-X)^{N-1}\). Its monomial moments are
\[
 E_{h,N}[X^iY^j]=\frac h{h+j}\frac{(h+1)_{i+j}}{(h+N+1)_{i+j}}.
 \tag{2}
\]
Here the rising factorial is \((q)_k=q(q+1)\cdots(q+k-1)\). The prior bivariate support argument gave the limiting polynomials
\[
\begin{aligned}
 L_2&=ad(X-a)(X-d)-d(1-a)Y(X-d)+(1-a)(1-d)Y(Y-a),\\
 L_3&=a^2d^2X(X-a)(X-d)-d^2(1-a)Y^2(X-d)
              +(1-a)(1-d)(a+d)Y^2(Y-a),\\
 K_0&=E_{h,N}L_2,\qquad K_1=E_{h-1,N}L_3,\qquad
 K_2=(E_{N-1,h}L_3)|_{a\mapsto1-d,\ d\mapsto1-a}.
\end{aligned}
 \tag{3}
\]
The reflection exchanges \(h,N\) and takes \((a,d)\mapsto(1-d,1-a)\); it preserves \(K_0\) and exchanges \(K_1,K_2\).

**Lemma.** The only real common roots of \(K_0,K_1,K_2\) are
\[
                 (a,d)=(\lambda,0),\quad(1,0),\quad(1,\lambda)
 \tag{4}
\]
for every integer \(h,N\ge2\).

First, \(p(p-1)K_0(0,d)=h[pd^2-(2h+3)d+h+1]\); the discriminant of the bracket is \(1-4N(h+1)<0\), so this case, and its reflected case \(d=1\), are impossible. At \(a=1\), equation \(K_0=0\) reduces to \(d\,N(d-\lambda)/(p-1)=0\), and at \(d=0\) to \((1-a)h(\lambda-a)/(p-1)=0\), giving (4). The three pairs indeed satisfy (3) by substitution. It remains to exclude \(a,d\notin\{0,1\}\).

### 1.1. Reduce the three moments to simpler polynomials

Introduce the following scaled moments solely for this computation:
\[
\begin{aligned}
 f&=(h+1)((h+2)/p-a-d)+(p-1)ad,\\
 T&=h(\lambda-a-d)+(p-1)ad,\\
 G&=h((h+2)/p-d),\quad J=h(\lambda-a),\quad V=N(\lambda-d).
\end{aligned}
\]
These are respectively \((p-1)E_{h,N}\) applied to
\((X-a)(X-d),(Y-a)(Y-d),Y(X-d),Y(Y-a),(1-X)(X-d)\). Direct integration via (2) gives
\[
\begin{aligned}
 E_0&=ad f-d(1-a)G+(1-a)(1-d)J=(p-1)K_0,\\
 E_1&=d^2(ha-h+1)f+(h-1)(1-a)(1-d)J,\\
 E_2&=(1-a)^2(1-Nd)T-(N-1)ad V,
\end{aligned}
\]
with identities
\[
\begin{aligned}
 aE_1&=(p-1)[(p-2)K_1-(h-1)dK_0],\\
 (1-d)E_2&=(p-1)[(p-2)K_2-(N-1)(1-a)K_0].
\end{aligned}
 \tag{5}
\]
Thus a nonendpoint common root has \(E_0=E_1=E_2=0\). One way to obtain the first reduction is to subtract \(dY L_2\) from \(L_3\), which leaves exactly
\[
a\big[d^2(X-a)(X-d)(aX-Y)+(1-a)(1-d)Y^2(Y-a)\big].
\] Conditioning on \(X\) under \(E_{h-1,N}\) gives (5). The second reduction is its reflection.

Now set \(s=(1-a)/a,\ t=d/(1-d)\), so that \(a=1/(1+s),d=t/(1+t)\). Both \(s,t\) are nonzero, neither equals \(-1\), and all substitutions are guarded. Clearing denominators gives
\[
\begin{aligned}
 p(1+s)^2(1+t)^2 E_0&=A(s,t),\\
 p(1+s)^2(1+t)^3 E_1&=sD(s,t)+tA(s,t),\\
 p(1+s)^3(1+t)^2 E_2&=tF(s,t)+sA(s,t),
\end{aligned}
 \tag{6}
\]
where
\[
\begin{aligned}
 A(s,t)={}&Nh s^2t^2-hs^2t+h(h+1)s^2-Nst^2+(2-Nh)st\\
           &-h(N+1)s+N(N+1)t^2-N(h+1)t,\\
 D(s,t)={}&s\big[N(h^2-h-1)t^3+(-2h^2+h+2)t^2\\
           &\qquad+h(2h^2-h-3)t+h(h^2-1)\big]\\
           &+(-N^2h+N^2-2Nh+N)t^3+(2Nh-N+4h)t^2\\
           &+(-2Nh^2+3Nh-2h^2+3h)t-Nh^2+Nh-h^2+h,\\
 F(s,t)={}&D(t,s)|_{h\leftrightarrow N}.
\end{aligned}
 \tag{7}
\]
The polynomial \(A\) is unchanged by simultaneous exchange \(h\leftrightarrow N,\ s\leftrightarrow t\). Because \(s,t\ne0\), the putative common root has \(A=D=F=0\).

### 1.2. Exact resultant certificate for every integer \(h,N\ge2\)

Define integer polynomials in the parameters and \(t\) by
\[
 P(t)=\frac{\operatorname{Res}_s(D,A)}{t h (h+N+2)},\qquad
 Q(t)=-\frac{\operatorname{Res}_s(D,F)}{h+N+2}.
 \tag{8}
\]
The exact divisions and bidegree bounds below are checked in the replay by constructing these polynomials over \(\mathbb Z[t,h,N]\). Their degree triples in \((t,h,N)\) are respectively \((7,5,4)\) and \((10,9,7)\). The resultant here is just the determinant of the Sylvester matrix, so equality \(A=D=F=0\) implies \(P(t)=Q(t)=0\); the denominators in (8) are nonzero at the putative root. Define
\[
                           R(h,N)=\operatorname{Res}_t(P,Q)
 \tag{9}
\]
as a determinant polynomial in \(h,N\), with the displayed \(t\)-degrees. It has degree at most \(10\cdot5+7\cdot9=113\) in \(h\), by homogeneity of the Sylvester determinant in each argument's coefficients. A common root forces \(R(h,N)=0\), even at specializations where a polynomial degree drops.

The replay certifies \(R(h,N)\ne0\) at **every** integer \(h,N\ge2\), as follows. For \(h=4,5,\ldots,117\) it constructs the 114 exact univariate integer polynomials \(-R(h,N+4)\). Specialization is performed before the \(t\)-resultant, with degrees 7 and 10 verified at each \(h\), so this is exactly (9)'s specialization. Their finite forward differences
\[
                   C_j(N)=-\Delta_h^j R(4,N+4),\quad 0\le j\le113
\]
have entirely nonnegative integer coefficients, and \(C_0(0)>0\). The replay checks every coefficient explicitly; 77 of these difference polynomials are nonzero. For an arbitrary nonnegative integer \(H\), the exact Newton finite-difference expansion (valid because degree in \(h\) is at most 113) gives
\[
             -R(4+H,4+N)=\sum_{j=0}^{113}\binom Hj C_j(N)>0
                        \qquad(N\ge0).
 \tag{10}
\]
Indeed all binomial weights are nonnegative, including zero when \(j>H\); the first term is strictly positive. This proves nonvanishing for all integers \(h,N\ge4\), without an upper size limit.

For \(h=2\), the polynomial \(-R(2,N+6)\) has nonnegative coefficients and positive constant. For \(h=3\) the same is true of \(-R(3,N+4)\). The five remaining pairs \((2,2),(2,3),(2,4),(2,5),(3,3)\) have \(R>0\) by direct exact evaluation. Reflection of (7) covers every pair with the roles of \(h,N\) exchanged. This proves that \(A,D,F\) cannot have the putative common root, hence proves the lemma. The positivity certificate is a finite algebraic computation with a proven degree bound, not a numerical root test or an unproved extension of a finite order sweep.

## 2. Local regularization without a parameter-dependent Bézout certificate

For completeness replace the quantitative regularization step of the orders 8–20 proof by elementary local Jacobians. Assume \(H_1\delta^{p-5}\to0\) for a real sequence, where \(\delta=\delta_{\rm sp}\to0\). The previous clock-geometry reduction and support masks apply at every order; in the only remaining two-special geometry \(0^h a d1^N\), the outer endpoint clocks have deviations \(O(\delta)\), all pairs' weighted magnitudes \(|b_i a_{ij}|\) are bounded by \(H_1\), and the normalized \(K_0,K_1,K_2\) tend to zero. The infinity-case exclusion in that proof already applied to all \(h,N\): the coefficient of either squared special variable in \(p(p-1)K_0\) is the positive quadratic \(p[(p-1)t^2-(2h+1)t+h]\), with discriminant \(p^2(1-4hN)<0\). Thus both special limits are finite, and the lemma leaves (4).

At \((a,d)=(\lambda,0)\) the exact surviving factors of the old quadratic and cubic masks give
\[
 K_0=O(\delta),\qquad K_1=O(\delta)+o((|d|+\delta)^2).
\]
These are the same estimates as Section 3 of the earlier proof, since its regular outer masks are unchanged. Direct differentiation of (3), or of (5), yields at this point
\[
 \frac{\partial K_1}{\partial d}=0,\quad
 \frac{\partial K_1}{\partial a}
   =-\frac{\lambda(h-1)(1-\lambda)h}{(p-2)(p-1)}\ne0,\quad
 \frac{\partial K_0}{\partial d}
   =\frac{1-Nh(h+2)}{p^2(p-1)}\ne0.
 \tag{11}
\]
Consequently the Jacobian of \((K_1,K_0)\) has rank two. Write \(x=|a-\lambda|+|d|\to0\). Taylor expansion with bounded second derivatives gives \(x\le C(|K_1|+|K_0|+O(x^2))\). The surviving-factor estimates give \(x=O(\delta)+o(x)\); absorb the last term to conclude \(a=\lambda+O(\delta),d=O(\delta)\). Reflection covers the third pair in (4).

At \((1,0)\) the old cubic surviving factors give, with \(U=|a-1|+\delta,D_0=|d|+\delta\),
\[
 K_1=O(\delta)+o(UD_0^2),\qquad K_2=O(\delta)+o(D_0U^2).
\]
The Jacobian of \((K_1,K_2)\) is diagonal there, with entries
\((h-1)h(1-\lambda)/[(p-2)(p-1)]\) and
\(-(N-1)N\lambda/[(p-2)(p-1)]\), both nonzero. The same Taylor/inverse-matrix estimate makes both swapped endpoints regular.

The two swapped-endpoint integral contradictions in Sections 4–5 of the orders 8–20 proof apply verbatim to these regular clocks at arbitrary \(h,N\). Their positive numerator \(Nh(h+2)-1\) and signed beta integral never vanish for \(h,N\ge2\). Together with the boundary and single-middle arguments of the earlier first-derivative proofs, this excludes every clock string, proving (1). The case \(p=6\) already followed from the squared-sensitivity theorem but is also covered by the two-special analysis when its bulk chart occurs.

All quantities in (1) are semialgebraically definable finite maxima of polynomial absolute values, with integer exponents. A positive rational constant below the real infimum transfers to real closed fields and their ordered subfields. The real asymptotic cap-envelope interpretation uses the rational-parameter constructions and is not asserted as a fractional-power convention over all ordered fields.

## Exact replay and scope

The standalone SymPy replay proves the moment reductions, fractional transforms, reflection, exact divisions and resultant degree bounds, all 114 forward-difference polynomial sign certificates, small-head cases, endpoint discriminants, and local Jacobians. The earlier support and side-integral replays are reused without duplicating them. This replaces the earlier finite-order Gröbner/Bézout exclusions with a parameter-uniform proof over integer block sizes. No Lean kernel result is claimed.
