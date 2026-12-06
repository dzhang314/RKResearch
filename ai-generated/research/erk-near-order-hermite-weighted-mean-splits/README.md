# Weighted-mean Hermite splits and factorization of the signed local error

The earlier confluent Hermite limits were chosen in part to give optimal approximation rates by ordinary explicit tableaux with large coefficients. A lifted derivative integrator need not retain those block sizes. Choosing the split directly for its derivative-algebra evaluation gives a simpler family and a particularly informative leading-error formula.

**Main result.** Let \(q\ge s\ge0\), \(q\ge1\), and \(p=q+s+1\). There is a rational lifted order-\(p\) method using \(q\) origin jet coordinates, one interior ordinary sample, and \(s\) final jet coordinates. A natural interior clock annihilates one entire terminal class of principal order conditions. Every principal factorial-relative residual has absolute value at most one, and the conventional \(L^1\) norm of these coefficients is smaller than Taylor's by exactly the factor \(1/\binom p{s+1}\).

More importantly, for an analytic ODE its **signed** principal error is

\[
 \boxed{\mathbf Z_{p+1}=
 \frac{(-1)^s}{(p+1)!}\,
 \Psi^{(s+1)}(0)\,\mathbf y^{(q+1)}(0),}
 \tag{1}
\]

where \(\mathbf y(h)\) is the exact trajectory and \(\Psi(h)\) the inverse variational matrix of the exact flow. Thus leading error factors into derivatives of the exact trajectory and its inverse variational flow. Adjacent choices of the integer split differ in the principal *global* error only by a boundary term, and can be related by a near-identity processor.

These statements concern derivative-access methods on commutative stage algebras. They are not new ordinary explicit-stage minima or a practical solver recommendation.

## 1. Rational construction and its natural interior clock

Use the algebra

\[
 \mathcal E\coloneqq
 \mathbb Q[X]/(X^q)\ \times\ \mathbb Q\
 \times\ \mathbb Q[Y]/(Y^s),
 \tag{2}
\]

omitting the last factor if \(s=0\). The coordinate order is the origin monomials \(1,X,\ldots,X^{q-1}\), the interior sample at \(a\), then the final monomials \(1,Y,\ldots,Y^{s-1}\). The clock is \(\mathbf c=(X,a,1+Y)\), with the omitted-factor convention. Choose

\[
                       a\coloneqq\frac{q+1}{p+1}. \tag{3}
\]

The quadrature row \(\mathbf b^T\) integrates the unique polynomial of degree less than \(p\) with the specified local Taylor and sample coordinates. Hence \(B(p)\) holds. The full clock annihilator is

\[
                      P(t)\coloneqq t^q(t-a)(t-1)^s .
\]

The choice (3) is the mean of the beta density proportional to \(t^q(1-t)^s\). It makes \(\int_0^1P(t)\,dt=0\). Since this polynomial is monic of degree \(p\), the quadrature also integrates degree \(p\) exactly: **\(B(p+1)\) holds**.

Construct a strictly lower triangular \(A\) with \(C(q)\) and \(D(s)\), as in the [base Hermite construction](../erk-near-order-balanced-hermite-confluent). If \(s>0\), its highest final weight is proportional to

\[
       \int_0^1 t^q(t-a)(1-t)^{s-1}\,dt
       =\frac{q!(s-1)!}{(q+s)!}\left(\frac{q+1}{p}-a\right).
\]

This is nonzero for (3). The final-column and singleton linear solves therefore exist. The origin columns follow by \(C(q)\) and the last simplifying relations by compatibility with \(B(p)\). If \(s=0\), only the origin-column equations \(C(q)\) are needed; their strictly lower solution is direct.

For completeness, these conditions give order \(p\): a rooted tree whose children have orders at most \(q\) has normalized stage weight \(\mathbf c^{|t|-1}\). At order at most \(p=q+s+1\), at most one child can exceed \(q\). For such a child of order \(m\), the other children have total order at most \(s-1\), so the appropriate \(D\) identity transfers its elementary weight to two simpler trees. Induction on order and largest root-child order proves the order condition, as in the base proof. The tall-tree condition at order \(p+1\) fails because \(A^p=0\). Thus the order is exactly \(p\).

### A direct formula, without linear-system inversion

The above construction can be evaluated by finite polynomial arithmetic. For a block of multiplicity \(m\) at clock \(d\), let \(P_d(t)\) be the product of all the other block factors. Write

\[
 \alpha(Y)\coloneqq P_d(d+Y)^{-1}\pmod{Y^m}.
\]

The cardinal polynomial for local monomial coordinate \(j\) is
\(P_d(t)\sum_{k=j}^{m-1}\alpha_{k-j}(t-d)^k\). It has all the prescribed interpolation zeros, and its Taylor series at \(d\) agrees with \((t-d)^j\) through degree \(m-1\). Its integral is precisely the quadrature weight of that coordinate. This computes \(\mathbf b\) without a Vandermonde inverse.

For \(s>0\), let \(\beta_j\) be the final-block quadrature weights, and put

\[
 B(Y)\coloneqq\sum_{j=0}^{s-1}\beta_{s-1-j}Y^j .
\]

Its constant coefficient is nonzero. The final-block pairing with a monomial \(Y^j\) is coefficient extraction from \(B(Y)\) times the tested local element. Testing \(D(s)\) against \((t-1)^m\), \(0\le m<s\), determines each column simply by multiplication with \(B(Y)^{-1}\).

For the final column of local degree \(k\) the numerator at degree \(j\) is
\(-\beta_{k+s-j}/(s-j)\), interpreted as zero when the weight index is at least \(s\). This is because the ideal backward integral of \((t-1)^m\) is \(-(t-1)^{m+1}/(m+1)\), and \(m=s-1-j\). The resulting column is strictly below the diagonal: the numerator vanishes through degree \(k\).

For the interior column its final-block numerator at degree \(j\) is
\(-b_a(a-1)^{s-j}/(s-j)\), from the integral of \((t-1)^m\) from \(a\) to one. For each origin coordinate \(j<q\) set

\[
 A\mathbf e_j=\frac{\mathbf c^{j+1}}{j+1}-A(\mathbf c^j-\mathbf e_j).
\]

The last term uses only known non-origin columns, so strict lower triangularity follows. The compatibility argument for the omitted \(D\) relations is unchanged. These formulas also apply when the final block is absent, skipping its terms.

A supplementary formula in the replay handles the earlier two-interior, equal endpoint block construction. With origin/final multiplicities \(r,r\), clocks \(a,d\), and \(\beta_{r-1}\ne0,b_d\ne0\), the coefficient from \(a\) to \(d\) is

\[
 a_{d,a}=
 \frac{-b_d(d-1)^{r+1}(d/a)^r-b_a(a-1)^{r+1}}
      {(r+1)b_d(d-1)^r}.
 \tag{4}
\]

Indeed the \(D(r+1)\) defect tested on column \(d\) is \(b_d(d-1)^{r+1}/(r+1)\), by subtracting the lower-degree test for \(t^r-(t-1)^r\). On column \(a\) it is \(b_d(d-1)^r a_{d,a}+b_a(a-1)^{r+1}/(r+1)\). The extra scalar \(D(r+1)\) pairing on \(\mathbf c^r\) makes the two defects weighted by \(a^r,d^r\) sum to zero, giving (4). The final part of the \(a\) column is obtained by the same reciprocal formula, with the known contribution \(b_d a_{d,a}(d-1)^m\) subtracted from its backward integral. This works even at \(b_a=0\), without dividing by that weight. It is an implementation of the [previously verified split construction](../erk-near-order-balanced-hermite-confluent/extensions), not a new bound.

## 2. The principal profile consists of two terminal values

Set \(n=p+1=q+s+2\) and

\[
 R_t\coloneqq t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1.
\]

At grade \(n\), at most one root child can have order greater than \(q\), because \(2(q+1)>n-1\). If all children have orders at most \(q\), the relative residual is \(E_0=n\mathbf b^T\mathbf c^p-1=0\).

For a unique large child \(u\) of order \(m\ge q+2\), the other children have total order \(n-m-1\le s-1\), so \(D(n-m)\) applies. The calculation in the [principal-profile theorem](../erk-near-order-hermite-principal-profile) gives

\[
                   R_t=-\frac{m}{n-m}R_{t'}, \tag{5}
\]

where \(t'\) is \(u\) with \(n-m\) new leaves at its root. This retains grade \(n\) and decreases the largest root-child order. The only other terminal case is a large child of size \(q+1\), whose normalized stage weight is exact by \(C(q)\). Its residual is one universal scalar
\(E_c=n(q+1)\mathbf b^T\mathbf c^s A\mathbf c^q-1\), independent of the shape of that child.

For the grade-\(n\) chain all \(s\) possible factors in (5) occur. Their product is \((-1)^s\binom p s\). Its residual is \(-1\), so

\[
                E_0=0,\qquad E_c=\frac{(-1)^{s+1}}{\binom p s}. \tag{6}
\]

Every tree either reduces to zero, or to \(E_c\) multiplied by a subproduct of these factors. Their absolute values exceed one. Consequently \(|R_t|\le1\) on every principal tree. The nonzero class consists exactly of trees whose descending large-child path reaches order \(q+1\). This unified two-terminal statement covers both odd and even orders, unlike the five-terminal profile of the raw-cap-optimal even construction.

### The conventional absolute coefficient sum has a closed form

For a tree set \(w_t=1/(t!\sigma(t))\). The sum of \(w_t\) at order \(k\) is \(1/k\): these are the exact Taylor coefficients of the scalar equation \(y'=e^y,\ y(0)=0\), in which all initial elementary differentials equal one and \(y(h)=-\log(1-h)\). Thus the forest weight sum at total order \(d\) is one (the root factor is \(d+1\)).

Fix the target grade \(n\) and let \(H_k\) be the sum of absolute residuals times \(w_t\) over order-\(k\) trees, using each tree's residual after padding with \(n-k\) root leaves. A nonzero terminal child of order \(q+1\) has total weight \(1/(q+1)\). Its siblings, or those of any larger child, have total order at most \(s\), so no cutoff on these small forests is active. Equation (5) gives, with \(U_k\coloneqq kH_k\),

\[
 U_{q+2}=\frac{|E_c|}{q+1},\qquad
 U_{k+1}=U_k\left(1+\frac1{n-k}\right).
\]

The second relation follows by adding the one newly available large-child size in the forest sum. Therefore \(U_n=|E_c|(s+1)/(q+1)\). The Taylor residual has magnitude one at every tree, so its conventional coefficient sum is \(1/n\). We obtain

\[
 \boxed{\frac{\sum_{|t|=p+1}|R_t|/(t!\sigma(t))}
                   {\sum_{|t|=p+1}1/(t!\sigma(t))}
                  =\binom p{s+1}^{-1}.} \tag{7}
\]

Among this family of integer splits the balanced choice \(q=\lfloor p/2\rfloor\) minimizes (7), with a tie to the next split when \(p\) is odd. This is an all-order statement about one simple absolute norm, not a signed-error ranking theorem.

The replay also computes exact conventional \(L^2\), factorial-relative \(L^1,L^2\), and zero counts without enumerating the high-order tree grade. For integer \(l\ge0\) let \(W(k,l)=\sum_{|t|=k}w_t^l\). The forest weight generating function with child sizes at most \(q\) is

\[
 \exp\left(
   \sum_{k\le q}\sum_{j\ge1}
       [x^j]\log\left(\sum_{m\ge0}\frac{x^m}{(m!)^l}\right)
       W(k,lj)z^{kj}
      \right).
\]

Taking coefficient \(z^{k-1}\) with child cutoff \(k-1\) and dividing by \(k^l\) gives \(W(k,l)\), a finite recursion on grade. The nonzero residual-weight sum then uses the terminal \(E_c\) and equation (5) in the same unique-heavy-child recurrence. This avoids listing even the large *small-tree* inventory when \(q\) is close to \(p-1\). All calculations are exact rational except for displayed square roots.

For \(2\le p\le20\), the exact comparison of every permitted integer split also finds the balanced split minimizes the conventional \(L^2\) ratio. We do not claim an all-order proof for that norm. At order 20 the balanced ratio is about \(6.73\cdot10^{-6}\), compared with \(7.45\cdot10^{-2}\) for the no-final-block split. Other derivative profiles can have even smaller conventional norms; this comparison is within the weighted-mean one-singleton family only.

## 3. The signed error is a product of exact-flow derivatives

Let \(\varphi_h\) denote the exact flow from the fixed initial time and state. Put

\[
 J(h)\coloneqq D_{\mathbf y}\mathbf f(t_0+h,\mathbf y(h)),\qquad
 F(h)\coloneqq D_{\mathbf y}\varphi_h,\qquad
 \Psi(h)\coloneqq F(h)^{-1}.
\]

Then \(F'=JF\) and \(\Psi'=-\Psi J\). These identities also hold for nonautonomous systems when the initial time is held fixed. Write \(\mathbf y_j\) for the ordinary Taylor coefficient, so \(\mathbf y^{(j)}(0)=j!\mathbf y_j\), and similarly for \(\Psi_j\).

We prove (1) using the signed large-child recurrence. Since \(E_0=0\), all-small forests make no contribution. The terminal large-child sum is \(\mathbf S_0=E_c\mathbf y_{q+1}\). Subsequent transfers give a sequence \(\mathbf S_l\), \(1\le l\le s\), with

\[
 \begin{aligned}
 (s+1-l)\mathbf S_l
   &=-[h^{l-1}]J(h)Q(h),\\
 Q(h)&\coloneqq\sum_{l=0}^s h^l\mathbf S_l,\\
 n\mathbf Z_n&=[h^s]J(h)Q(h).
 \end{aligned} \tag{8}
\]

This is the [signed contraction recurrence](../erk-near-order-hermite-principal-contraction) in the special case of the zero all-small terminal and the unique large-child threshold \(q+1\). The Jacobian is evaluated along the solution jet through degree \(q\); only its coefficients through \(s\) are needed, and \(q\ge s\), so these equal the true \(J(h)\) coefficients. For time-dependent problems, all large-child directions have zero time coordinate after augmentation, which gives the same state Jacobian.

The first \(s+1\) coefficients of

\[
          hQ'(h)-(s+1)(Q(h)-\mathbf S_0)-hJ(h)Q(h)
\]

vanish; its coefficient of \(h^{s+1}\) is \(-n\mathbf Z_n\). Multiply by \(\Psi(h)\), using \(\Psi'=-\Psi J\). The expression becomes

\[
 h(\Psi Q)'-(s+1)\Psi Q+(s+1)\Psi\mathbf S_0.
\]

The coefficient of \(h^{s+1}\) in the first two terms is identically zero. Since \(\Psi(0)=I\), comparison gives

\[
 \mathbf Z_n=-\frac{s+1}{n}E_c\,\Psi_{s+1}\mathbf y_{q+1}.
\]

Substituting (6) and converting Taylor coefficients to ordinary derivatives proves (1). No tree enumeration or fitted numerical weighting is involved. For example on an autonomous linear system \(\Psi^{(s+1)}=(-A_{\rm lin})^{s+1}\), and (1) gives the same leading error as Taylor's, as required by the common stability polynomial.

## 4. Global leading errors and processing

Assume the analytic flow and method are defined in a neighborhood of the exact trajectory on a finite time interval \([0,T]\). Work in exact arithmetic with fixed steps \(h=T/N\). Write \(F(t)\) for the derivative of the exact flow from the original initial state and \(\Psi(t)=F(t)^{-1}\).

The standard leading local-to-global error expansion gives
\(\mathbf y_{\rm num}(T)-\mathbf y(T)=h^p\mathbf E_{q,s}(T)+O(h^{p+1})\).
Indeed the local error \(h^{p+1}\mathbf Z_{p+1}(t)+O(h^{p+2})\) is transported to time \(T\) by \(F(T)\Psi(t)\), and the resulting sum divided by \(h^p\) converges to its Riemann integral with error \(O(h)\). The smooth derivative of the method agrees with the exact linearized flow to the needed order, while the nonlinear error terms are higher order. The local inverse variational matrix for a step started at time \(t\) is \(F(t)\Psi(t+h)\). Its derivatives in (1) therefore cancel the \(F(t)^{-1}\) in the transport. We obtain

\[
 \boxed{
 \mathbf E_{q,s}(T)=
 \frac{(-1)^s}{(p+1)!}F(T)
      \int_0^T \Psi^{(s+1)}(t)\mathbf y^{(q+1)}(t)\,dt.}
 \tag{9}
\]

The Taylor integrator can be represented in this formula by the formal additional split \((q,s)=(p,-1)\), i.e. sign minus and the zeroth derivative of \(\Psi\).

Compare adjacent allowed splits, keeping \(p\) fixed. By the product rule,

\[
 \boxed{\mathbf E_{q,s}(T)-\mathbf E_{q+1,s-1}(T)
  =\frac{(-1)^s}{(p+1)!}F(T)
        [\Psi^{(s)}(t)\mathbf y^{(q+1)}(t)]_{0}^{T}.} \tag{10}
\]

This is also valid for \(s=0\) with the formal Taylor comparator. Repeated integration by parts gives the difference from Taylor as the boundary sum with \(0\le j\le s\), terms
\((-1)^{s+j}[\Psi^{(s-j)}\mathbf y^{(q+1+j)}]_0^T\) times \(F(T)/(p+1)!\).
In particular the method-only local coefficient-norm comparison does not predict how the leading global errors compare at different end times.

There is an equivalent local processing identity. At each initial point \((t,\mathbf y)\) of an ODE define the smooth vector field

\[
 \mathbf G(t,\mathbf y)\coloneqq
 \frac{(-1)^s}{(p+1)!}
 \Psi_{\rm loc}^{(s)}(0)\,\mathbf y_{\rm loc}^{(q+1)}(0).
\]

Here the subscript denotes the exact local flow starting at that point. Along a trajectory this equals \((-1)^s F(t)\Psi^{(s)}(t)\mathbf y^{(q+1)}(t)/(p+1)!\). Taking the derivative along the ODE and subtracting \(J(t)\mathbf G\) gives exactly the difference of the two principal local error vectors from (1). Equivalently,

\[
 \mathbf Z_{q,s}-\mathbf Z_{q+1,s-1}
   =\partial_t\mathbf G+D_{\mathbf y}\mathbf G\,\mathbf f
                                   -D_{\mathbf y}\mathbf f\,\mathbf G.
\]

Thus the near-identity state processor
\(\mathcal P_h(t,\mathbf y)=\mathbf y+h^p\mathbf G(t,\mathbf y)\)
conjugates the adjacent method through its principal order: use its inverse at the initial time and \(\mathcal P_h\) at the final time of the step. Expanding this conjugation, the \(h^p\mathbf G\) terms cancel, and the displayed derivative difference is the added coefficient of \(h^{p+1}\). This supplies a conceptual explanation of the boundary identity, including autonomous processing as a special case. It says nothing about the conditioning or cost of applying a processor.

### Independent checks of the signed and global identities

The matrix inverse-variational jet recurrence independently reproduces the signed large-child result on a rational nonautonomous two-component cubic system for **every integer split at orders 2–20**. Direct multivariate elementary-differential enumeration agrees through order 10. A separate symbolic nonautonomous scalar calculation verifies the processor identity through order 9.

For three exact-flow models (quadratic decay, exponential RHS, and a noncommuting time-dependent linear system), the code independently calculates the exact derivatives and the integrals in (9), and checks all 327 adjacent boundary identities through order 20. Both scalar cases use rational arithmetic, while the matrix case with exponentials uses MPFR640 and agrees to better than \(2^{-550}\) scaled.

On those three mathematical controls, integrate all splits and Taylor at orders 6, 8 and 12, with 8/16/32/64 equal steps and 512-bit arithmetic. For the 31 finest-grid nonzero predictions, the median relative discrepancy of the observed scaled error vector from (9) is .01449, maximum .05135. The other 17 finest-grid cases have zero leading coefficient, and all are resolved; they exhibit special superconvergence discussed below. These are exact-flow diagnostics, not an application-population ranking.

## 5. Special scalar flows can superconverge far beyond classical order

Formula (1) immediately makes the leading error vanish if the inverse variational derivative in it vanishes. Two scalar examples admit substantially more explicit error identities. These are special ODEs, not additional classical Runge–Kutta orders.

### Quadratic decay: the error is exactly a stage-defect square

Consider \(y'=-y^2\), \(y(0)=1\), in any commutative lifted stage algebra satisfying \(B(2),D(1),D(2)\). The stage vector \(\mathbf Y\) and output obey \(\mathbf Y=\mathbf1-hA\mathbf Y^2,\ y_{\rm next}=1-h\mathbf b^T\mathbf Y^2\). The two \(D\) identities give

\[
 \begin{aligned}
 \mathbf b^T\mathbf Y&=1-h\mathbf b^T(\mathbf1-\mathbf c)\mathbf Y^2,\\
 \mathbf b^T\mathbf c\mathbf Y&=\frac12-\frac h2\mathbf b^T(\mathbf1-\mathbf c^2)\mathbf Y^2 .
 \end{aligned}
\]

Expanding the square and using these equations,

\[
 \mathbf b^T[(\mathbf1+h\mathbf c)\mathbf Y-\mathbf1]^2
       =(1+h)^2\mathbf b^T\mathbf Y^2-(1+h).
\]

Hence the scalar local error has the exact formula

\[
 \boxed{\,y_{\rm next}-(1+h)^{-1}
       =-\frac{h}{(1+h)^2}
          \mathbf b^T[(\mathbf1+h\mathbf c)\mathbf Y-\mathbf1]^2.\,} \tag{11}
\]

The \(C(q)\) relation means the stage vector agrees with \((\mathbf1+h\mathbf c)^{-1}\) through degree \(q\) in \(h\). The defect in (11) is therefore \(O(h^{q+1})\), yielding local error \(O(h^{2q+3})\), global order at least \(2q+2\) on this scalar problem whenever \(s\ge2\).

The coefficient of \(h^{q+1}\) in the defect is
\((-1)^{q+1}[(q+1)A\mathbf c^q-\mathbf c^{q+1}]\), by the stage equation. Hence the leading local coefficient at degree \(2q+3\) is

\[
 -\mathbf b^T[(q+1)A\mathbf c^q-\mathbf c^{q+1}]^2 .
\]

It is an exact signed square, not an assumed positive quantity. For a different positive initial value rescale \(h\) by that value and multiply the resulting solution by it. Along a positive decay trajectory the transported leading coefficient has one fixed sign whenever this scalar is nonzero. Thus in those cases the special global order is exactly \(2q+2\).

The exact rational replay finds it nonzero for all 72 weighted-mean splits with \(s\ge2,\ 5\le p\le20\). It also verifies (11) directly at 40 nonzero rational steps in the low-order range. For example, the classical order-12 derivative method with \(q=9,s=2\) has special quadratic-decay order 20; the observed finest-grid slope is about 20.115. This is not a classical order-20 method.

### Exponential RHS: the remaining quadrature error matters

For \(y'=e^y\), set \(\lambda=h e^{y_0}\), \(\mathbf U=\mathbf Y-y_0\mathbf1\) and

\[
 \mathbf W\coloneqq(\mathbf1-\lambda\mathbf c)e^{\mathbf U}-\mathbf1.
\]

The stage equation gives \(\mathbf U=\lambda A e^{\mathbf U}\). By \(D(1)\),
\(\mathbf b^T\mathbf U=\lambda\mathbf b^T(1-\mathbf c)e^{\mathbf U}\).
Near \(\lambda=0\), all logarithms below are well-defined analytic functions of the local algebra elements. Using the commutative identity
\(\log(1+\mathbf W)=\mathbf U+\log(1-\lambda\mathbf c)\), one finds

\[
 \mathbf b^T(\mathbf W-\log(1+\mathbf W))
      =(1-\lambda)\mathbf b^T e^{\mathbf U}
                            -1-\mathbf b^T\log(1-\lambda\mathbf c).
\]

The exact flow increment is \(-\log(1-\lambda)\), and
\(\int_0^1\log(1-\lambda t)\,dt=-1-(1-\lambda)\log(1-\lambda)/\lambda\).
The local error is therefore

\[
 \begin{split}
 &y_{\rm next}-y_{\rm exact}\\
 &=\frac{\lambda}{1-\lambda}
  \left[\mathbf b^T(\mathbf W-\log(1+\mathbf W))
      +\mathbf b^T\log(1-\lambda\mathbf c)
      -\int_0^1\log(1-\lambda t)\,dt\right].
 \end{split}\tag{12}
\]

The first term in brackets is \(O(\lambda^{2q+2})\), by \(C(q)\) and the quadratic Taylor remainder of \(W-\log(1+W)\). The second, quadrature-error term is \(O(\lambda^{p+1})\), by \(B(p+1)\). Thus if \(s\ge1\) the local error is \(O(\lambda^{p+2})\). When \(q>s\), the quadrature contribution is strictly lower order than the squared defect. Its leading moment is nonzero: since the monic annihilator \(P(t)\) integrates to zero, the degree-\((p+1)\) moment discrepancy is \(-\int tP(t)\,dt\), equal to \(-(-1)^s\) times the beta normalization and positive variance. Accordingly the local coefficient of \(\lambda^{p+2}\) is

\[
  \frac{(-1)^s}{p+1}\,
       \frac{q!s!}{p!}\,
       \frac{(q+1)(s+1)}{(p+1)^2(p+2)}.
 \tag{13}
\]

It is nonzero. This yields special global order exactly \(p+1\) for positive-time solutions before their singularity when \(q>s\ge1\). For \(q=s\) the two leading contributions can interact; we make no assertion of the exact higher order beyond the proven cancellation.

At orders 6,8,12,16 the MPFR960 local error at \(h=2^{-32}\) agrees with (13) to relative discrepancy below .000305 for the balanced even split. Apparent slopes greater than \(p+1\) on coarser grids can be pre-asymptotic and are not a proof of a stronger order. For instance the order-six balanced split initially exhibits an apparent slope above ten but on finer grids returns toward seven.

## 6. Evidence and scope

The direct rational quadrature/column formulas match 71 independently solved equal-block one/two-singleton examples, 16 balanced weighted-mean examples through order 20, and all no-final-block cases from order 2 through 20. All 109 permitted integer splits at orders 2–20 meet the stated simplifying identities and exact terminal formulas; the non-enumerative coefficient sums agree with full principal tree enumeration for every split through order 11. The exact conventional \(L^1\) formula (7) is checked for every split. These computations use no floating-point nonlinear construction search.

The weighted-mean choice with even \(p=2r+2,\ q=r+1,s=r\) has only three factors, whereas the optimal raw coefficient-cap even family has four. This does not imply practical superiority: its transformed coefficients may be large, numerical cancellation depends on the evaluation basis, and it has not been shown to achieve the optimal ordinary-coefficient approximation rate for that parity. Other parameter families remain valid comparison candidates.

Run the five exact/numerical scripts using the pinned sibling packets with Python, gmpy2 and SymPy. Retain the compact aggregates and receipts; no duplicate application trajectories are needed. The algebraic derivations, asymptotic global assumptions, and special-flow scope are separate from the numerical checks. No Lean formalization is claimed here.

Independent mathematical review verified the two-terminal construction and inverse-variational factorization, including the exact signs and derivative normalization. The complete deterministic replay reproduced every one of the eight primary output files byte-for-byte.
