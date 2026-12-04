# Nine signed outputs cannot complete the distinct eight-row inlet

Keep the eight-row scaled Cash–Karp inlet, with arbitrary suffix taps \(B\), now with two zero-output helpers followed by nine live outputs. Assume the fourteen nonrough clocks are all distinct. This is an exact exclusion of the distinct-clock nine-output cell. It is not an exclusion of repeated clocks or of other 19-stage tableaux.

If every size-five branch is exact on the outputs, the separate distinct-clock packet already excludes the family. Otherwise the exact old profile quotient shows that all size-five branch discrepancies on the suffix are scalar multiples of the normalized size-five chain discrepancy. Let \(\mathbf E\) be that actual normalized size-six difference (chain minus bush), including its old values. In particular \(E(0)=E(s)=0\), where \(s\) is the old endpoint, and \(\mathbf E\) is nonzero on the outputs. The first equality uses the origin stage, and the second uses the order-five Cash–Karp endpoint.

## Two square conditions fix the rational output shape

Let \(N_9\) be the monic polynomial of the nine active clocks. Seven marked extensions give \(\sum_i b_i c_i^j E_i=0\), \(j=0,\ldots,6\). The distinct-node Vandermonde nullspace gives a nonzero polynomial \(u\) of degree at most one with
\[
 b_i E_i=\frac{u(c_i)}{N_9'(c_i)}
\tag{1}
\]
at the active clocks. The true squared-tree conditions \(\sum b_i E_i^2=\sum b_i c_i E_i^2=0\) are available at orders eleven and twelve: they are the rooted sum of two size-six profiles and its one-leaf mark. By (1) these force the interpolation \(W\) of the product \(uE\) on the nine active nodes to have degree at most six. For every \(j\le5\), the degree of \(uX^j\) is at most six, and the degree of \(WX^j\) is at most eleven. Hence the marked conditions and exact quadrature imply
\[
 \int_0^1 W(X)X^j\,dX
 =\sum_i b_i E_i u(c_i)c_i^j=0.
\]
Therefore \(uE=\kappa P_6\) on the active clocks, with \(P_6\) the monic shifted Legendre polynomial. The scalar \(\kappa\) is nonzero: if the product vanishes then \(E_i=0\) at clocks where \(u\ne0\), and (1) also gives \(E_i=0\) at any active zero of \(u\).

## The first adjoint difference would force two distinct Gauss roots

Suppose \(\boldsymbol\ell^\top=\mathbf b^\top\!A-\mathbf b^\top(I-C)\ne0\). It annihilates every profile through size eleven. The low marked chains kill its five old rough coordinates even without active size-five honesty, since the suffix decoder itself already reproduces those low chain values. On the fourteen distinct remaining clocks with monic clock polynomial \(N_{14}\), eleven scalar moments give
\[
 \ell_i=\frac{p(c_i)}{N_{14}'(c_i)},\qquad
     0\ne p,\quad \deg p\le2.
\tag{2}
\]
The six marked equations against \(\boldsymbol\ell^\top\) for \(\mathbf E\) give an interpolant \(V\) of the product \(pE\) of degree at most seven. At the nine active clocks \(uV-\kappa pP_6=0\). Its degree is at most eight, so this is a polynomial identity. In particular \(p(0)=0\) because \(V(0)=0\) and \(P_6(0)\ne0\).

If \(u\) is constant, the degree bound on \(V\) gives \(p(X)=\nu X\) with \(\nu\ne0\). On each of the thirteen retained nonorigin clocks \(E\) is a fixed nonzero multiple of \(P_6\), and (2) is a nonzero multiple of the barycentric row on those thirteen clocks. That row cannot annihilate \(E^2\): its augmented polynomial has degree twelve and nonzero leading term. Yet \(\boldsymbol\ell^\top\mathbf E^{\odot2}=0\) by the rooted-sum profile of size eleven. Thus \(u\) must have degree one.

Let \(z\) be the zero of \(u\). If \(P_6(z)\ne0\), the polynomial identity \(uV=\kappa pP_6\) gives \(p(z)=0\). If \(z=0\), vanishing of \(V(0)\) forces a double zero of \(p\) there. If \(P_6(z)=0\), put \(T=P_6/(X-z)\), a degree-five polynomial. At every active clock except \(z\), \(E\) is a fixed nonzero multiple of \(T\). If \(z\) were not active, the actual square condition and exact quadrature would give \(\int T^2=0\), which is impossible. At the active zero \(z\) one has \(E(z)=0\) by (1), whereas \(T(z)\ne0\), since the Gauss roots are simple. The identity for \(V\), after dividing by \(X-z\), then gives \(p(z)=0\) in this case too. Thus in every case
\[
 p(X)=\nu X(X-z),\qquad V(X)=\kappa' X P_6(X),
      \qquad \nu\kappa'\ne0.
\tag{3}
\]
In particular \(P_6(s)=0\) because \(V(s)=0\) and \(s\ne0\).

To check that \(z\) really is a Gauss root, let \(R=N_{14}/X\). If \(z\) is one of its thirteen clocks, (3) and \(V(z)=p(z)E(z)=0\) immediately give \(P_6(z)=0\). Otherwise the actual square condition for \(\boldsymbol\ell^\top\) reads, up to a nonzero constant,
\[
 0=\sum_{R(x)=0}\frac{P_6(x)^2}{(x-z)R'(x)}
   =-\frac{P_6(z)^2}{R(z)}.
\]
The last equality is the partial fraction formula for \(P_6^2/R\), since the numerator has degree twelve. This includes the case \(z=0\), which is impossible because \(P_6(0)\ne0\). Thus \(z\) is a Gauss root, is active as above, and is distinct from the other Gauss root \(s\), which is not active. In fact the exact mass at \(z\) is the Gaussian mass: the unmarked square condition is \(\int T^2-b_zT(z)^2=0\), and Gaussian quadrature gives \(\int T^2=w_zT(z)^2\).

## A size-six branch rules out the proposed adjoint

Cancel the two clock factors \(X,X-z\) in (2) and (3). The row is a nonzero barycentric row on the remaining twelve clocks, including \(s\) and all active clocks except \(z\). For any size-six child \(t\), its normalized extension difference \(\Delta=\mathbf F_{[t]}-\mathbf c^{\odot6}\) has five marked equations against this row, so its interpolation on that support is a polynomial \(Y\) of degree at most six. The six ordinary marked output equations and exact quadrature give
\[
 \int_0^1 Y(X)X^j\,dX=b_z[Y(z)-\Delta(z)] z^j,\qquad j=0,\ldots,5.
\]
The polynomial \(T=P_6/(X-z)\) represents the right-hand evaluation functional on these degrees up to a nonzero scalar, by the exact six-node Gaussian rule. Hence \(Y\) is in \(\operatorname{span}\{T,P_6\}\). Both polynomials vanish at the distinct Gauss root \(s\). Therefore the size-six bush branch is exact at the old endpoint, contradicting its residual \(-s^6/160\).

This proves \(\boldsymbol\ell^\top=0\) in any surviving distinct signed nine-output tableau. Its coefficient at the strictly terminal stage is \(-b_{\rm last}(1-c_{\rm last})\), so \(c_{\rm last}=1\).

## The mixed rooted tree rules out the terminal-unit cell

For any size-six child, again denote its normalized size-seven difference by \(\Delta\). The six linear output equations give
\[
 b_i\Delta_i=\frac{v(c_i)}{N_9'(c_i)},\qquad \deg v\le2.
\]
The size-twelve tree having both the chosen size-five chain and this size-six tree as root children gives
\[
 \sum_i b_i E_i\Delta_i=0.
\tag{4}
\]
Indeed its two branch factors are \(c_i^5+E_i\) and \(c_i^6+\Delta_i\). In their product, the scalar part has the exact bush moment, and the two singly corrected terms vanish by the linear marks of degrees six and five respectively.

Equation (4) has a particularly sharp consequence: \(\Delta=(a+bX)E\) on the active nodes, allowing \(a,b\) to depend on the size-six child. If \(u\) is constant, the interpolation of \(\Delta=(v/u)E\) is a polynomial of degree at most eight since \(E\) is a multiple of \(P_6\). Equation (4) makes its highest coefficient zero, from \(\sum_i u\Delta_i/N_9'(c_i)=0\), so \(\deg v\le1\). If \(u\) has root \(z\) off the active grid, then \(P_6(z)\ne0\): otherwise \(E\) would be a polynomial of degree five on the active nodes, contrary to its squared condition. In that case the same sum in (4) is, up to a nonzero factor,
\[
 \sum_i\frac{v(c_i)P_6(c_i)}{(c_i-z)N_9'(c_i)}
   =-\frac{v(z)P_6(z)}{N_9(z)}
\]
by partial fractions. Thus \(v(z)=0\), and \(v/u\) is affine. Finally, if \(z\) is an active clock, \(uE=\kappa P_6\) makes it a Gauss root. Set \(T=P_6/(X-z)\) as before. Equation (4) is proportional to the sum of \(vT/N_9'\) over the other eight active clocks. The full nine-clock sum is zero because \(\deg(vT)\le7\). Thus \(v(z)T(z)=0\), so \(v(z)=0\) and \(\Delta(z)=0\). The affine-multiple relation holds at every active node in this case too.

Now use the second adjoint difference \(\boldsymbol\ell_1^\top=\mathbf b^\top\!CA-\tfrac12\mathbf b^\top(I-C^2)\), which annihilates every profile through size ten. It is zero on the five old rough coordinates by the low marked chains and at the terminal coordinate since its clock is one. At the penultimate clock \(a\ne1\), \(\boldsymbol\ell^\top=0\) implies \((\mathbf b^\top A)_a=b_a(1-a)\). The only later row has clock one, so \(\ell_{1,a}=b_a(1-a)^2/2\ne0\). On the thirteen remaining distinct clocks its ten scalar moments give a barycentric numerator \(p_1\) of degree at most two, nonzero.

Let \(V_E,V_\Delta\) be the interpolants of \(p_1 E,p_1\Delta\) on those thirteen clocks. The marked conditions give \(\deg V_E\le7\), \(\deg V_\Delta\le8\), since the profiles have sizes six and seven. The polynomial \(V_\Delta-(a+bX)V_E\) vanishes at the eight active nonterminal clocks and at the origin, and has degree at most eight. It is zero. In particular \(V_\Delta(s)=0\) because \(V_E(s)=0\).

It remains to show \(p_1(s)\ne0\). Suppose instead \(p_1(s)=0\). The polynomial \(uV_E-\kappa p_1P_6\) has degree at most eight and vanishes at the eight nonterminal active nodes. It also vanishes at \(s\), which is not any of these nodes. Thus it is identically zero. At the origin this implies \(p_1(0)=0\), so \(p_1\) is a nonzero multiple of \(X(X-s)\). If \(u\) is constant, this violates \(\deg V_E\le7\). If \(u\) is linear, its root \(z\) is a root of \(X(X-s)P_6\). At \(z=0\), dividing by \(u\) makes \(V_E(0)\) a nonzero multiple of \(-sP_6(0)\), a contradiction. At \(z=s\), division gives a nonzero \(V_E(s)\) unless \(P_6(s)=0\); in the latter case \(s\) would have to be active by the square argument above, also impossible. Any remaining \(z\) must be an active Gauss root. Since \(p_1(z)\ne0\), division makes \(V_E(z)\) a nonzero multiple of \(p_1(z)T(z)\), contrary to the actual value \(p_1(z)E(z)=0\). Thus \(p_1(s)\ne0\).

Consequently \(\Delta(s)=0\) for every size-six child. The actual size-six bush child gives \(-s^6/160\) there, the final contradiction. The order-twelve requirements used are original linear, squared, and mixed rooted-tree equations; no polynomial-model approximation or sign assumption on the nine output weights is used.
