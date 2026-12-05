# Balanced endpoint jets give a general near-order-p construction

For a real \(p\)-stage explicit Runge–Kutta tableau, write
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
\]

**Theorem.** For every \(p\ge5\), a rational family of ordinary \(p\)-stage explicit tableaux satisfies, for rational \(\varepsilon>0\) tending to zero,
\[
           \boxed{\delta=\Theta_p(\varepsilon),\qquad
             M=\Theta_p\bigl(\varepsilon^{-\lfloor(p-2)/2\rfloor}\bigr).}
\tag{1}
\]
In particular, under a large coefficient cap \(R\), the unrestricted residual can be made
\[
                         O_p\bigl(R^{-1/\lfloor(p-2)/2\rfloor}\bigr).
\tag{2}
\]
This improves the previous general single-head exponent \(1/(p-4)\) for \(p\ge8\). The sharper special constructions at orders five, six and seven remain in force. For \(p\ge9\), the [general parity-mask upper obstruction](../erk-near-order-general-parity-mask) \(1/\lfloor(p-5)/2\rfloor\) and (2) differ by only one (odd \(p\)) or two (even \(p\)) in their reciprocal exponents. Neither bound is asserted sharp for those higher orders.

The construction is an exact limiting tableau on a product of two truncated polynomial algebras and one ordinary scalar stage. It satisfies the standard Runge–Kutta simplifying assumptions by a particularly small linear solve. Splitting the endpoint groups into distinct nearby ordinary stages produces the rational family. No numerical nonlinear search is needed.

## 1. The limiting algebra and its quadrature

More generally choose positive integers \(r,s\), with \(s\le r+1\), and let \(p=r+s+1\). Choose a rational \(a\notin\{0,1,(r+1)/p\}\) (we use \(a=1/4\) for the balanced family). Work initially in the \(p\)-dimensional commutative algebra
\[
 \mathcal E\coloneqq
 \mathbb Q[X]/(X^r)\ \times\ \mathbb Q\ \times\ \mathbb Q[Y]/(Y^s),
\]
in the ordered coordinate basis consisting of \(1,X,\ldots,X^{r-1}\) in the first factor, the middle scalar coordinate, and \(1,Y,\ldots,Y^{s-1}\) in the last factor. Each vector supported on one factor is understood to be zero in the other two.

The unit and clock in this algebra are
\[
                   \mathbf1=(1,1,1),\qquad
                   \mathbf c=(X,a,1+Y).
\]
Let \(C\) be the matrix of multiplication by \(\mathbf c\).

The map from polynomials of degree less than \(p\) to \(\mathcal E\), given by
\[
      f\longmapsto\bigl(f(X)\bmod X^r,\ f(a),                             f(1+Y)\bmod Y^s\bigr),
\]
is an isomorphism by the Chinese remainder theorem for the pairwise coprime factors \(t^r,t-a,(t-1)^s\). Define the row \(\mathbf b^T\) to integrate the unique interpolating polynomial. Then
\[
                         \mathbf b^T\mathbf c^j=\frac1{j+1}
                                   \quad(0\le j\le p-1).
\tag{3}
\]
This is the simplifying assumption \(B(p)\).

We need the coefficient of the highest coordinate in the final factor, denoted \(b_{s-1}^{\rm tail}\), to be nonzero. The polynomial
\[
                    \frac{t^r(t-a)(t-1)^{s-1}}{1-a}
\]
represents the coordinate vector \(Y^{s-1}\) in that factor with all other coordinates zero. Its integral is proportional to
\[
        \int_0^1 t^r(t-a)(1-t)^{s-1}\,dt
         =\frac{r!(s-1)!}{(r+s)!}\left(\frac{r+1}{p}-a\right),
\]
which is nonzero by the choice of \(a\). Hence \(b_{s-1}^{\rm tail}\ne0\).

## 2. Construct a strictly lower triangular integration matrix

We seek a linear operator \(A\) in the ordered algebra basis satisfying
\[
\begin{aligned}
 A\mathbf c^{j}&=\frac{\mathbf c^{j+1}}{j+1}
                             &&(0\le j\le r-1),\
 \mathbf b^T C^{k-1}A&=\frac1k\mathbf b^T(I-C^k)
                             &&(1\le k\le s).
\end{aligned}
\tag{4}
\]
These are the usual simplifying assumptions \(C(r)\) and \(D(s)\). They remain linear equations in \(A\), since the clock is already chosen and (3) determines \(\mathbf b\).

First determine the columns corresponding to the middle and final factors using the second line of (4). Temporarily use indices \(j=0,\ldots,s-1\) inside the final block. For \(k\ge1\), the coefficient of the row \(\mathbf b^T C^{k-1}\) at the final-block coordinate \(j\) is
\[
             \rho_j(k)\coloneqq
                   \sum_{i=j}^{s-1} b_i^{\rm tail}\binom{k-1}{i-j}.
\tag{5}
\]
As polynomials in \(k\), these have degrees \(s-1-j\) with nonzero leading coefficients, because \(b_{s-1}^{\rm tail}\ne0\).

For final-block column \(j\), strict lower triangularity permits only final-block rows \(i>j\). The corresponding equation is
\[
         \sum_{i>j}\rho_i(k) A_{ij}^{\rm tail}
             =-\sum_{i>j} b_i^{\rm tail}
                                   \frac{\binom{k}{i-j}}k.
\tag{6}
\]
The right-hand side is a polynomial in \(k\) of degree at most \(s-2-j\), because
\(\binom{k}{m}/k=\binom{k-1}{m-1}/m\) for \(m\ge1\). The functions \(\rho_i\) on the left form a basis of these polynomials, with degrees \(0,\ldots,s-2-j\). Therefore (6) has a unique rational solution, valid for every positive integer \(k\), not just \(k\le s\). The last column is simply zero, with both sides zero.

For the middle column, the unknown entries are exactly the \(s\) allowed final-block rows. Its equations are
\[
          \sum_{i=0}^{s-1}\rho_i(k) A_{i,\rm mid}
                  =b_{\rm mid}\frac{1-a^k}{k}\quad(1\le k\le s).
\tag{7}
\]
The rows of polynomial data (5) span degrees zero through \(s-1\); evaluating these at the distinct integers \(1,\ldots,s\) is invertible. Thus (7) has a unique rational solution. Equations (6)–(7) determine the entire non-head part while respecting explicitness.

Now impose the first line of (4). The restriction of \(\mathbf c^j\) to the head block is exactly the \(j\)-th coordinate vector for \(0\le j<r\). Consequently each remaining head column is determined uniquely by
\[
 A\mathbf e_j
         =\frac{\mathbf c^{j+1}}{j+1}
                          -A(\mathbf c^j-\mathbf e_j).
\tag{8}
\]
Here \(\mathbf e_j\) denotes the head coordinate of degree \(j\), so the second term uses only the already determined columns. This assignment preserves strict lower triangularity: in the head rows it is just the integration shift, sending \(X^j\) to \(X^{j+1}/(j+1)\) when \(j+1<r\), and to zero otherwise. The middle and tail rows are below every head coordinate.

Finally the remaining equations \(D(s)\) on the head columns follow automatically. For fixed \(1\le k\le s\), the defect row
\[
                       \mathbf b^T C^{k-1}A
                           -\frac1k\mathbf b^T(I-C^k)
\]
vanishes on all non-head coordinates by (6)–(7). Evaluating it on \(\mathbf c^j\) for \(0\le j<r\), (8) and (3) give
\[
       \frac1{(j+1)(k+j+1)}
        -\frac1k\left(\frac1{j+1}-\frac1{k+j+1}\right)=0.
\]
The highest power of \(\mathbf c\) used is \(k+j\le r+s-1=p-2\), with moment denominator \(k+j+1\le p-1\). Since these powers restrict to the coordinate basis on the head, this proves that the defect row is zero. Thus (4) holds in full with a rational strictly lower triangular \(A\).

## 3. These simplifying conditions give exact order p in the limiting algebra

We include the elementary rooted-tree argument rather than assuming that the usual simplifying-assumption theorem applies to this algebra.

Define the weight vectors by the usual recursion, with extension applying \(A\) and the rooted sum multiplying elements of \(\mathcal E\). The assumption \(C(r)\) implies
\[
             \boldsymbol\Phi_t(A)=\frac{|t|}{t!}\mathbf c^{|t|-1}
                             \qquad(|t|\le r+1),
\tag{9}
\]
by induction over the children at the root, since each child's order is at most \(r\). Whenever all root children have order at most \(r\), the same calculation proves that the tree weight has its exact output value under (3).

For a tree of order \(n\le p=r+s+1\le2r+2\), at most one root child can have order exceeding \(r\): two such children would contain at least \(2r+2\) vertices, before counting the root. Suppose the exceptional child is \(u\) of order \(m>r\), and the other children have total order \(q=n-m-1\). Then \(q+1\le s\). The weight of the tree factors as
\[
                   K\mathbf c^q A\boldsymbol\Phi_u(A),
              \qquad K=\prod_{\text{other children }v}1/v!.
\]
Using \(D(q+1)\), its output weight is
\[
       \frac{K}{q+1}\left(\mathbf b^T\boldsymbol\Phi_u(A)
                        -\mathbf b^T\mathbf c^{q+1}\boldsymbol\Phi_u(A)\right).
\tag{10}
\]
The first term is a tree of smaller order \(m<n\). The second is the tree obtained by adding \(q+1\) single leaves to the root of \(u\); it has order \(n\), but every root child has order strictly less than \(m\). Use induction first on order and then on the largest root-child order within a fixed order, starting with the trees covered by (9). This proves both terms of (10) exact. Their targets are \(1/u!\) and \(m/(nu!)\), because the root factor grows from \(m\) to \(n\). Substituting into (10) gives
\[
        \frac{K}{q+1}\left(\frac1{u!}-\frac{m}{nu!}\right)
                        =\frac{K}{nu!}=\frac1{t!}.
\]
Thus every order condition through \(p\) holds in \(\mathcal E\). This is the standard simplifying-assumption argument and uses only associative commutative multiplication, the unit, and the two identities (4).

## 4. Convert the two endpoint groups into ordinary explicit stages

Choose physical clocks
\[
 (0,\varepsilon,\ldots,(r-1)\varepsilon,\ a,                  1,1+\varepsilon,\ldots,1+(s-1)\varepsilon).
\]
In the first and last factors use the respective local coordinates \(X=t\) and \(Y=t-1\). Let \(T(\varepsilon)\) map the coefficients in the ordered Newton basis
\[
       N_j(X)=\prod_{i=0}^{j-1}(X-i\varepsilon)
\]
(and the analogous basis in \(Y\)) to the values at these physical nodes; on the middle scalar coordinate take the identity. Each block of \(T\) is lower triangular, with diagonal entries \(j!\varepsilon^j\), hence invertible for \(\varepsilon\ne0\). For sufficiently small positive \(\varepsilon\), all nodes of the three groups are distinct.

Define the ordinary tableau
\[
             A(\varepsilon)=T(\varepsilon) A T(\varepsilon)^{-1},
       \qquad\mathbf b(\varepsilon)^T=\mathbf b^T T(\varepsilon)^{-1}.
\tag{11}
\]
Both \(T,T^{-1}\) are lower triangular, so \(A(\varepsilon)\) is strictly lower triangular. Its row sums are the prescribed physical clocks since \(A\mathbf1=\mathbf c\), and the Newton basis gives \(T\mathbf1\) equal to the all-ones ordinary vector and \(T\mathbf c\) equal to the physical clock vector. Every entry is rational for rational \(\varepsilon\).

Transporting entrywise multiplication through \(T\) gives the algebra
\[
 \mathbb Q[X]/\prod_{i=0}^{r-1}(X-i\varepsilon)
     \ \times\ \mathbb Q\ \times\
 \mathbb Q[Y]/\prod_{i=0}^{s-1}(Y-i\varepsilon),
\]
in its Newton basis. Its multiplication structure constants are polynomials in \(\varepsilon\): the defining polynomials and Newton basis are monic, and polynomial reduction and the change between monomial and Newton basis use monic elimination, with no divisions by \(\varepsilon\). At zero, the algebra and basis reduce precisely to those of \(\mathcal E\). Keeping the transformed \(A,\mathbf b\) constant, every rooted-tree output is consequently polynomial in \(\varepsilon\) and tends to the exact limiting value established in Section 3. There are finitely many trees at fixed order, so \(\delta=O_p(\varepsilon)\).

Moreover each Newton column of degree \(j\) is \(\varepsilon^j\) times a fixed integer vector. Thus \(T\) stays bounded and \(T^{-1}=O_p(\varepsilon^{-\max(r-1,s-1)})\) entrywise. Equation (11) bounds every physical tableau coefficient accordingly.

For the stated balanced choice \(r=\lfloor(p-1)/2\rfloor\), \(s=\lceil(p-1)/2\rceil\), \(a=1/4\), we have \(s-1=\lfloor(p-2)/2\rfloor\). The final physical output weight equals exactly \(b_{s-1}^{\rm tail}/[(s-1)!\varepsilon^{s-1}]\), since the last Newton basis column has only that final evaluation nonzero. Its numerator is nonzero by Section 1. Hence \(M=\Theta_p(\varepsilon^{-(s-1)})\).

Finally the [previously proved tall-clock identity](../erk-near-order-general-linear)
\[
       |c_i(c_{i+2}-1)|\le C_p\delta(1+|c_i|)(1+|c_{i+2}|)
\]
shows \(\delta=\Omega_p(\varepsilon)\) on this particular family. For \(s\ge3\), take \(i\) to be the first tail stage with clock one, whose second successor has clock \(1+2\varepsilon\). For the sole balanced case \(s=2\) (\(p=5\)), take the middle clock \(a\), whose second successor has clock \(1+\varepsilon\). This proves both sharp scales within the stated family, completing (1). Choosing rational \(\varepsilon\) of order \(R^{-1/(s-1)}\) with a sufficiently large proportionality constant gives (2).

## Verification and scope

The companion exact replay implements (3), (6)–(8), constructs the rational simplifying solutions for every \(5\le p\le20\), independently checks \(B(p),C(r),D(s)\), verifies all tree weights in the limiting algebra for a finite low-order range, and checks ordinary rational expansions at sample nonzero parameters. An independent reviewer checked the top-tail quadrature coefficient, the polynomial basis for the tail and middle columns, the head compatibility argument, the induction on tree order and maximum root-child order, and the finite Newton transfer and both scale bounds. No gap was found. The general proof is independent of enumeration at high orders. This is a mathematical construction with exact algebraic replay, not a Lean-native certificate, a practical solver recommendation, or a change to ordinary exact-order stage minima.
