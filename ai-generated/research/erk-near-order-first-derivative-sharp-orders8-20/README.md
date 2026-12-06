# Sharp first-order sensitivity for orders 8 through 20

This extends the order-seven first-derivative proof, using the same support masks and new endpoint arguments.

**Theorem.** Let \(8\le p\le20\). There is a constant \(K_p>0\) such that every real \(p\)-stage explicit RK tableau satisfies
\[
                            H_1\delta_{\rm sp}^{p-5}\ge K_p.\tag{1}
\]
Here \(H_1\) is the maximum with one of the maximum coefficient absolute values of the first relative coefficient-perturbation derivatives of the stability polynomial, as in the first-derivative packet. The spine residual \(\delta_{\rm sp}\) is the maximum factorial relative residual in the two spine families \(A^rC^j A^k\mathbf1, C^r A^k C^j\mathbf1\) of orders at most \(p\). In particular \(|b_i|,|b_ia_{ij}|\le H_1\). The matching upper family from the previous first-derivative theorem gives \(\delta_{\rm full}=\Theta(\varepsilon)\), \(H_1=O(\varepsilon^{-(p-5)})\), so the best residual under \(H_1\le B\) has sharp rate \(\Theta_p(B^{-1/(p-5)})\), for either full or spine residual, over the reals. Together with the prior packets this yields the sharp first-order exponent 1 for p=5, and p-5 for every p=6,...,20.

The real lower bound transfers to every ordered field with a positive rational smaller constant, by the real-closed-field transfer theorem, since all relevant residuals and derivative coefficients are polynomials in finitely many entries. The present finite range is due only to the exact polynomial-combination replay in Section 2, not either of the new endpoint arguments. No native Lean verification or universal beyond-order-20 claim.

## 1. Reduce to two-special clocks

Assume a real sequence with \(H_1\delta^{p-5}\to0\), where \(\delta=\delta_{\rm sp}\), so \(\delta\to0\). The absolute-output-path proof gives the same extended-real subsequential clock strings used in the order-seven first-derivative proof. All-zero, monotone endpoints, and one/two-middle boundary cases are excluded by its same argument: the length-one short path or consecutive path touching the first or last physical stage has weighted magnitude \(O(H_1)\) and must have magnitude \(\Omega(\delta^{-(p-4)})\). One-middle bulk strings \(0^h a1^N\) are excluded by the same positive quadratic in Section 2 of the order-seven proof (valid for all \(p=h+N+1\)). It remains exactly
\[
                           0^h\,a\,d\,1^N,\qquad h,N\ge2,\quad h+N=p-2,\tag{2}
\]
where both outer endpoint blocks are regular (each clock differs from its endpoint by \(O(\delta)\)); the two special actual clocks \(a,d\) may converge to endpoints, finite nonendpoints, or infinity.

For polynomials of total degree at most p-2, write
\[
 \mathcal M(Q)\coloneqq\sum_{i>j}b_i a_{ij}Q(c_i,c_j),\qquad
 \mathcal I(Q)\coloneqq\int_0^1\int_0^X Q(X,Y)\,dY\,dX .
\tag{3}
\]
The spine residuals give \(|\mathcal M(Q)-\mathcal I(Q)|\le\delta\|Q\|_1\), with coefficient L1 norm. This follows monomial by monomial from the second spine family. Thus bounded coefficient mass implies convergence to the ideal integral even for moving masks.

## 2. Three bivariate masked moments restrict the special clocks

The exact quadratic and cubic support masks of the order-seven proof apply unchanged to all h,N≥2. For convenience denote the last head and first tail clocks by \(u=c_h,x=c_{h+3}\). For L2 use outer mask \(U(X)V(Y)\), where U is the product of (X-c_k) for k>h+3, V the product of (Y-c_k) for k<h. The remaining quadratic is
\[
 L_2=(a-u)(d-u)(X-a)(X-d)-(Y-u)(d-u)(x-a)(X-d)+(Y-u)(Y-a)(x-a)(x-d).
\]
It kills all five side pairs, leaving only (x,u), whose outer mask is \(O(\delta^{p-4})\).

For L3 use \(u=c_{h-1},v=c_h,x=c_{h+3}\), same U and V over k<h-1. Write
\[
\begin{aligned}
 k_0&=(a-u)(a-v)(d-u)(d-v),\\
 m_0&=-(d-u)(d-v)(x-v)(x-a),\\
 d_0&=(x-v)(x-a)(x-d)(a+d-u-v),\\
 L_3&=k_0(X-v)(X-a)(X-d)+(Y-u)(Y-v)m_0(X-d)+(Y-u)(Y-v)(Y-a)d_0 .
\end{aligned}
\]
It kills all eight side pairs, leaving only (x,u),(x,v), whose outer masks are \(O(\delta^{p-5})\). The third mask is the reflected cubic under \((X,Y)\mapsto(1-Y,1-X)\), reversed stage indices and (a,d) replaced by (1-d,1-a), swapping h,N. This reflection applies to moment functionals and not to the tableau.

All full masks have degree p-2. Normalize L2 by \((1+|a|)^2(1+|d|)^2\), L3 by the corresponding cubes, including reflected parameters. These normalizations give bounded mass even for divergent special clocks. All three actual moments tend to zero since \(H_1\delta^{p-5}\to0\).

Their normalized limiting polynomials are those in the order-seven proof. With outer clocks replaced by endpoints write
\[
\begin{aligned}
 L_2^0&=ad(X-a)(X-d)-d(1-a)Y(X-d)+(1-a)(1-d)Y(Y-a),\\
 L_3^0&=a^2d^2X(X-a)(X-d)-d^2(1-a)Y^2(X-d)+(1-a)(1-d)(a+d)Y^2(Y-a).
\end{aligned}
\tag{4}
\]
For positive integers r,s let \(E_{r,s}\) be the integral on the positive triangle weighted by \(Y^{r-1}(1-X)^{s-1}\) and normalized to unit mass. Its monomials have
\[
 E_{r,s}[X^iY^j]=\frac r{r+j}\frac{(r+1)_{i+j}}{(r+s+1)_{i+j}},
\]
where \((q)_k=q(q+1)\cdots(q+k-1)\). Define
\[
 K_0=E_{h,N}L_2^0,\quad K_1=E_{h-1,N}L_3^0,\quad
 K_2=(E_{N-1,h}L_3^0)|_{a\mapsto1-d,d\mapsto1-a}.\tag{5}
\]
The normalized values tend to zero. The previous exact replay constructs finite polynomial-combination identities and infinity Bézout identities; extending its loop over all 117 pairs h,N≥2 with p=8,...,20 verifies for each pair that the ideal generated by K0,K1,K2 contains
\[
                  (a-1)(pa-h-1),\qquad (a-1)d,\qquad d(pd-h-1).\tag{6}
\]
All coefficients are rational, combinations of degree at most ten. The infinity cases actually have a direct argument for every size pair. The leading coefficient in either variable of the scaled quadratic moment \(p(p-1)K_0\) is
\[
                 p[(p-1)t^2-(2h+1)t+h],
\]
where \(t\) is the other variable. Its discriminant is \(p^2(1-4hN)<0\) and its leading coefficient is positive. Thus if exactly one special parameter is unbounded the normalized leading coefficient is strictly positive at the finite limit of the other. If both are unbounded, K0 has leading \(a^2d^2\) coefficient one, so normalized value tends to one. Both contradict necessary vanishing. (The replay also retains the independent infinity Bézout identities.) Thus both finite. Equation (6) leaves precisely three limits
\[
           (a,d)=((h+1)/p,0),\quad(1,0),\quad(1,(h+1)/p).\tag{7}
\]
Here and below a or d in a limit expression denotes the limit where explicitly stated; actual clocks remain sequence-dependent.

## 3. The misplaced endpoints are regular

In the first limit of (7), set \(D=|d|+\delta\) and note a stays bounded away from 0,1. The L2 surviving value at (x,u) has the exact factor (d-u), so its moment has magnitude \(O(H_1\delta^{p-4}D)\). The L3 surviving values at (x,u),(x,v) have exact factors (d-u)(d-v), since both terms containing (Y-u)(Y-v) vanish; hence moment \(O(H_1\delta^{p-5}D^2)\). In the reflected cubic, a'=1-d tends to 1 and the output factor (x'-a') is O(D); moment \(O(H_1\delta^{p-5}D)\).

Replacing regular endpoints by their limits changes bounded-coefficient masks by \(O(\delta)\) in coefficient mass. Normalizing constants here are bounded above and below. Thus
\[
 (K_0,K_1,K_2)=(O(\delta),O(\delta)+o(D^2),O(\delta)+o(D)).
\]
A fixed polynomial-combination certificate (6) has bounded multipliers at these finite parameters, so (a-1)d=O(δ)+o(|d|). Since a-1 is bounded away from zero, \(d=O(\delta)\); inserting this back also gives \(a-(h+1)/p=O(\delta)\). The symmetric case follows by the same reflection.

For the limit (a,d)=(1,0), put \(A_0=|a-1|+\delta\), \(D=|d|+\delta\). L2 now gains A0 D, L3 gains A0 D², reflected L3 gains D A0² by their surviving factors. Consequently each K is O(δ)+o(|a-1|+|d|). The first and third polynomial-combination identities in (6) imply a-1 and d individually are O(δ)+o(|a-1|+|d|); the factors (pa-h-1) and (pd-h-1) stay bounded away from zero. Summing and absorbing the little-o term proves both misplaced endpoints are O(δ). No same-cluster differences were divided by. The quoted exact polynomial certificates are used here for quantitative regularity, not just their common-root conclusions.

## 4. Exclude the one-swapped-interior limits

It now suffices by reflection to treat actual clocks ordered
\[
              0^h\,a\,d\,1^N,\quad a\to a_*=(h+1)/p,\quad d=O(\delta).
\]
All outer endpoints regular. Let z be the last head clock c_h and w the first tail clock c_{h+3}. Define
\[
 F(Y)=\prod_{i<h}(Y-c_i),\qquad U(X)=\prod_{i>h+3}(X-c_i).
\]
Consider the degree-p-2 polynomials
\[
 Q=UF(X-a)(Y-a),\quad S=(X-w)UF(X-a),\quad R=(X-w)UF(Y-z).\tag{8}
\]
Strict temporal pair support gives:
- Q has only the pair z→d and the pairs z→w,d→w;
- S has only z→d and a→d;
- R has only a→d.

The two Q terms ending at w vanish: their outer factors F,U are respectively O(δ^{h-1}), O(δ^{N-1}), and their edge weights are bounded by H1. Hence their product is O(H1 δ^{p-4})→0. The other factor values stay bounded. Write \(T_Q,T_S\) for the terms from z→d in Q,S; \(B_S, B_R\) the terms from a→d in S,R. Exactly,
\[
 T_Q=\frac{z-a}{d-w}T_S,\qquad B_S=\frac{d-a}{a-z}B_R.\tag{9}
\]
Only separated clock differences are divided by; the two ratios tend to a_* and −1. Since M(R)=B_R is bounded, M(S)=T_S+B_S bounded, both T_S,B_S bounded even with coincident zero nodes. Taking limits gives
\[
 \mathcal I(Q_*)=a_*\big(\mathcal I(S_*)+\mathcal I(R_*)\big),\tag{10}
\]
where star replaces actual clocks by their limits.

Divide the difference in (10) by the nonzero integral of \((X-1)^{N-1}Y^{h-1}\). The normalized difference is
\[
 E_{h,N}[(X-a_*)(Y-a_*)-a_*(X-1)(X-a_*+Y)]
 =\frac{Nh(h+2)-1}{(h+N+1)p^2}>0.\tag{11}
\]
For a direct check, the bracket simplifies to \((1-a_*)XY-a_*X^2+a_*^2 X\), and use the explicit means in Section 2. This contradicts (10). The reflected limit (1,(h+1)/p) has middle limit (N+1)/p and is excluded identically.

## 5. Exclude the remaining two-swapped-endpoints limit

The clock order is now \(0^h\,a\,d\,1^N\), with a=1+O(δ), d=O(δ). Let z,w,F,U be as above, and put \(V(Y)=F(Y)(Y-d)\). Consider three degree-p-2 polynomials
\[
 Q=UV(X-d),\quad S=UV(Y-z),\quad R=(X-w)U F(Y)(Y-z).\tag{12}
\]
Their possible support is:
- Q: z→a, z→w, a→w;
- S: a→d, a→w;
- R: a→d.

At the two Q pairs starting at z, V=O(δ^h), U=O(δ^{N-1}), remaining factor bounded. Thus they are O(H1 δ^{p-3})→0. The a→w term of Q equals the a→w term of S multiplied by \((w-d)/(a-z)\to1\). The a→d term of S equals M(R) multiplied by \((a-d)/(d-w)\to-1\). Again denominators cross separated endpoints, all relevant terms bounded by the same argument as in Section 4. Therefore
\[
                   \mathcal I(Q_*-S_*-R_*)=0 .
\]
But the limit polynomial is \((X-1)^{N-1}Y^h(1-Y)\), which has constant nonzero sign on the interior of the triangle. Its integral cannot vanish.

All possible clock strings have been excluded, proving (1).

Verification: exact replay of 117 size pairs, all 351 finite polynomial combinations and 234 univariate infinity Bézout combinations passed using the order-seven exact functions. The symbolic side-support, quantitative surviving-factor and ideal integral checks also passed. The new infinity discriminant formula is a direct algebraic check. The real proof and transfer are separate from replay.

Independent review: the benchmark research lane audited all five sections, including quantitative surviving factors, reflection, normalization for unbounded clocks, exact side supports and cross-endpoint ratios, regularization absorption, and the signed integral comparisons. The finite polynomial-combination replay passed as stated. No gap identified.
