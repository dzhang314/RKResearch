# The middle fixed donor cannot have a four-node rule with two fixed recipients

**Theorem.** Under the [real nineteen-stage maximal-spread one-adjoint hypotheses](../erk12-late-surplus-one-adjoint-fifteen-clock-exact-prefix/README.md) with fifteen original abscissae, the donor at physical stage twelve is the middle of the five interior compensated donors. If it has exactly four abscissae of nonzero pooled transfer, exactly **one** of them is fixed. This excludes every two-fixed case, without selecting numerical values for the dirty clocks or their stage entries. The possibility with just one fixed recipient is not excluded by this packet.

Write $A,B,T$ for the **first three forward interior abscissae in stage order**, with $T$ at stage twelve (the symbol $A$ in the formulas below is an abscissa, not the tableau matrix). A four-node rule uses five dirty abscissae and three exterior clean ones; all its own recipients are clean. If two distinct recipients $f,g$ are fixed they must come from $0,A,B$. Its other two nodes $a,b$ are the distinct nonfixed roots of the unique monic quadratic $Q$ satisfying $\int_0^T x^j(x-f)(x-g)Q(x)\,dx=0$ for $j=0,1$, by the [quartet theorem](../erk12-late-surplus-one-adjoint-fifteen-clock-four-pool-uniqueness/README.md). The third exterior clean label $z$ is still unknown.

## The known pair determines the affine factor, then chronology determines a quadratic for the last clean label

Write $F(x)=xD(x)$ for the fixed marker polynomial (the actual pure subtracts the terminal coordinate). On the three exterior clean labels the [genuine grade-five complement](../erk12-late-surplus-one-adjoint-fifteen-clock-two-clean-prefix/README.md) satisfies $F(y)=L(y)h_y$ for a nonzero affine-or-constant $L$. Let $m_a,m_b$ be the nonzero cardinal integral weights at $a,b$ of the four-node rule. The donor annihilates $h$, which vanishes on fixed recipients. Thus $m_aF(a)L(b)+m_bF(b)L(a)=0$. One explicit scale is
$$
 L(x)=(m_aF(a)+m_bF(b))x-(m_aF(a)b+m_bF(b)a).
$$
It is nonzero at $a,b$ since the nodes and weights are distinct and nonzero where required (no assumption that the two weights differ). Also $L(z)\ne0$ since $F(z)\ne0$. We have not discarded the constant case.

Let the linear polynomial $U(x)$ interpolate $D(a)/L(a),D(b)/L(b)$ at $a,b$; put $H_0(x)=xU(x)$ and $K(x)=[D(x)-L(x)U(x)]/Q(x)$, an exact cubic polynomial. For an indeterminate $Z$ put $V=xQ(x)$ and define the following three test polynomials in $x$:
$$
 f_1=(x-Z)V,\qquad f_2=x(x-Z)V,\qquad f_3=L(Z)H_0(x)+K(Z)V .
$$
They vanish at the origin. When $Z=z$, the first two vanish on all clean exterior labels; at $a,b,z$ the last equals $L(z)h_y$, by the interpolation and the definition of $K$. For donor integration, subtract $L(z)h$ from the third actual input: this does not change its integral or its fixed evaluations, since this is a true killed grade-five defect. All three resulting inputs then have zero clean and origin contributions.

On the five dirty clocks the six donor transfer columns are all proportional to a common six-vector by the [exact exterior theorem](../erk12-late-surplus-one-adjoint-fifteen-clock-exact-exterior/README.md#what-the-dirty-columns-look-like-without-solving-for-their-clocks). Thus the three dirty contributions for each donor are a scalar multiple of one common three-vector. For the first donor no fixed recipient apart from the origin is available; for the second only the origin and $A$ are available. Writing $J\mathbf f(Y)=\int_0^Y(f_1,f_2,f_3)$ gives the necessary condition
$$
   R(Z)=\det[J\mathbf f(A),\mathbf f(A),J\mathbf f(B)]=0\qquad (Z=z).
$$
It holds also when a donor does not use any dirty transfer. For the degree bound, for a polynomial $v$ denote by $[v]$ its three evaluations/integrals in the indicated order. The determinant rows are $[xV]-Z[V]$, $[x^2V]-Z[xV]$, $L(Z)[H_0]+K(Z)[V]$. The minor multiplying $K(Z)$ **does not depend on $Z$**, by alternating multilinearity. Hence $\deg R\le3$, not five. In characteristic zero $R(A)=0$ identically: the two first polynomials vanish at $x=Z=A$ and $f_3(A)=A D(A)=0$. The actual $z$ is not this fixed abscissa. Divide out $Z-A$ in characteristic zero; the candidate equation is of degree at most two.

## Rule out both conjugates by the original clean-stage equations

For all $5\cdot4\cdot3\cdot3=180$ ordered choices of $T,A,B$ and a fixed pair in $\{0,A,B\}$, reduce at the common split place over $10{,}000{,}019$. The prescribed $Q$ has unit solving determinant and simple roots avoiding all fixed abscissae. The integral weights and both denominators in the interpolation of $U$ are units. The coefficients of $L,U,K,R$ are invariant under $a\leftrightarrow b$. The cubic attains degree three in every case, so the leading coefficient of the deflated quadratic is a unit. Every actual candidate $z$ is therefore integral at the place; both residue roots are distinct, avoid all fixed nodes and $a,b$, and have $L(z)\ne0$. In particular there is no omitted vertical or collision branch.

Use the actual three-clean chronological equations from the [first-two quartet exclusion](../erk12-late-surplus-one-adjoint-fifteen-clock-first-two-quartets-excluded/README.md#use-the-actual-stage-equations-at-their-first-physical-occurrences), now at the three candidate labels $a,b,z$ with the **known** defect values $h_y=F(y)/L(y)$. At least two of these labels occur before the first positive fixed stage $A$. If precisely two occur, their order and the fixed receiver $A$ give the three-by-three matrix on the coefficients of the nonzero amplitude polynomial $P$. If all three occur before $A$, their order gives the six-by-six matrix on $(P_0,P_1,P_2,\lambda,\mu,\nu)$. For each candidate and every order the matrix is nonsingular: 2,160 and 2,160 exact checks respectively. Each inverse is checked by matrix multiplication and all field nonzero tests use explicit equality, as in the [strict-replay audit](../erk12-late-surplus-one-adjoint-fifteen-clock-strict-extension-field-replay/README.md). The probe field contains both quadratic conjugates, so an actual characteristic-zero solution cannot escape by choosing the other embedding. Both cases would force $P=0$ contrary to the original stage-two defect.

This is a restricted written exclusion, not a change to the unrestricted real ERK12 interval 19–20 or a native Lean certificate.
