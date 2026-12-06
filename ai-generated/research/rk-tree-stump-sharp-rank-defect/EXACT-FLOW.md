# Exact-flow stump reduction and canonical shape defects

This is a companion lemma to the canonical tree/stump realization and sharp rank-defect theorem. It gives a direct factorial proof and an equivalent polynomial-model proof, plus the canonical chain/shape-defect decomposition. It is not a new stage-count bound. General written proofs and exact finite replay, not Lean-native verification.

Let \(R\) be a nonzero commutative unital ring, and assume an RK tableau satisfies the factorial-normalized rooted-tree equations \(t!\,\mathbf b^T\boldsymbol\Phi_t(A)=1\) for all orders \(|t|\le p\). The chain condition of order \(p\) makes \(p!\) a unit; hence every integer from 1 through \(p\) and every tree factorial of size at most \(p\) is a unit. We write the exact scalar elementary weights as \(1/t!\).

A stump is a one-slot expression built using extension and rooted sum with fixed rooted trees. Its cost is the number of vertices added. Rooted sum with a tree of order \(k\) costs \(k-1\), and extension costs 1. The associated row functional is \(\mathbf b^T\) precomposed by the corresponding \(A\) and coordinatewise-multiplication operators.

## 1. Universal stump reduction

**Proposition.** Fix \(R_0\ge0\) and a stump \(C\) of cost at most \(R_0\le p-1\). There are universal coefficients \(\lambda_{C,i}\in\mathbb Z[1/p!]\), \(0\le i\le R_0\), depending only on the stump, such that on the span of all Butcher weight vectors of **order at most \(p-R_0\)**,
\[
\ell_C=\sum_{i=0}^{R_0}\lambda_{C,i}\,\mathbf b^T A^i .
\tag{1}
\]
(The corresponding grade bound is \(p-R_0-1\), since grade means order minus one.)

### Direct factorial proof

For \(m=|t|\) put \(w_C(m)=t!/(C[t])!\). This depends only on \(m\) and the stump: extend a current tree of size \(m+j\) to multiply the ratio by \(1/(m+j+1)\); take its rooted sum with \(u\) of size \(k\) to multiply by
\[
\frac{k}{u!}\,\frac{m+j}{m+j+k-1}.
\tag{2}
\]
Indeed the two original root factors \(m+j,k\) are replaced by their merged root factor \(m+j+k-1\), with all other subtree factors unchanged. Ignore rooted sums with the one-vertex tree (identity). At every remaining operation the denominator offset strictly increases, and is at most the total cost \(R_0\). Hence
\[
w_C(m)=\frac{P_C(m)}{\prod_{j=1}^{R_0}(m+j)},\qquad \deg P_C\le R_0.
\tag{3}
\]
The degree bound follows because there is at most one numerator factor for each denominator factor introduced. All scalar factors \(k/u!\) belong to \(\mathbb Z[1/p!]\), since \(k\le R_0+1\le p\).

For the pure chain stumps of \(i=0,\ldots,R_0\) extensions, the normalized functions are \(w_i(m)=1/\prod_{j=1}^{i}(m+j)\). Multiplying by the common denominator in (3) gives the monic basis \(\prod_{j=i+1}^{R_0}(m+j)\), one polynomial in each degree \(0,\ldots,R_0\). Descending-degree elimination expands \(P_C\) in this basis using no coefficient division. The resulting universal coefficients give \(w_C=\sum_i\lambda_{C,i}w_i\). For trees of order \(m\le p-R_0\), every denominator is a unit and every completed tree has order at most \(p\); multiply by \(1/t!\) and use the order conditions. This gives (1) on each input tree and then on their span. In particular the cost-one rooted sum with the two-vertex chain gives \(\mathbf b^T C_{\rm diag}=\mathbf b^T(I-A)\) on orders at most \(p-1\), where \(C_{\rm diag}=\operatorname{diag}(A\mathbf1)\). No positivity or field structure is used.

### Equivalent polynomial-model proof and explicit coefficients

This second proof clarifies the role of the polynomial model. Use algebraic integration, not analytic integration over the coefficient ring:
\[
Jx^n=\frac{x^{n+1}}{n+1},\qquad Bx^n=\frac1{n+1}.
\tag{4}
\]
Only degrees within the order budget are used, so all denominators are units. The exact-flow weight polynomial is
\[
\varphi_t(x)=\frac{|t|}{t!}\,x^{|t|-1}.
\tag{5}
\]
This follows by tree recursion: the leaf gives 1, extension is \(J\), rooted sum is multiplication, by the same root-factor formula (2). The scalar \(B\varphi_t=1/t!\), exactly the desired elementary weight.

A stump of cost \(d\) acts in this model by a polynomial kernel \(k_C(x)\) of degree at most \(d\):
\[
\ell_C^{\rm flow}(f)=B(k_C f).
\tag{6}
\]
To compute it start at kernel 1 and precompose the stump's operations from the outermost to the innermost. Extension sends the current kernel \(k(x)\) to the polynomial \(\int_x^1 k(y)\,dy\); rooted sum with \(u\) multiplies it by \(\varphi_u(x)\). Here \(\int\) denotes the algebraic monomial antiderivative in (4). The extension identity
\[
B(k\,Jf)=B\!\left(f(x)\int_x^1 k(y)\,dy\right)
\]
is checked on monomials (over \(\mathbb Z[1/p!]\), then by extension of scalars to the ring). Each operation increases degree by at most its cost. The \(i\)-extension chain stump has kernel \((1-x)^i/i!\), a basis for polynomials of degree at most \(R_0\). Thus the coefficients in (1) have the simple explicit expression
\[
\lambda_{C,i}=(-1)^i k_C^{(i)}(1).
\tag{7}
\]
Equality of the exact-flow model tests on a tree of order at most \(p-R_0\) transfers to any actual order-\(p\) tableau by its order conditions. This gives the same identity (1). It is not an assertion that an arbitrary tableau's actual stage algebra is a polynomial algebra.

## 2. Exact rank of a complete known rectangle

Take columns indexed by all rooted trees of orders \(1,\ldots,D\) and rows by all stumps of cost at most \(R_0\), with \(D+R_0\le p\), \(D\ge1\). Their entries are the exact known completed-tree elementary weights. Scaling each column by its tree factorial (a unit) makes all columns of the same order identical, by (2)–(3). And every row lies in the span of the \(R_0+1\) chain-stump rows by (1). Thus all minors larger than \(k=\min(D,R_0+1)\) vanish.

A \(k\times k\) unit minor is supplied by one tree of each order \(m=1,\ldots,k\) and the chain stumps \(i=0,\ldots,k-1\). After the column factorial scalings, multiply column \(m\) further by \(\prod_{j=1}^{k-1}(m+j)\). The resulting entries are evaluations \(\prod_{j=i+1}^{k-1}(m+j)\) of the monic degree-graded polynomials. Its determinant is the Vandermonde determinant up to sign,
\[
\pm\prod_{1\le a<b\le k}(b-a).
\tag{8}
\]
Every difference and every column multiplier is a unit: each integer involved is at most \(D+R_0\le p\). Hence the original minor is a unit. This proves the exact rectangular rank *over fields* and the stronger statement of vanishing larger minors and a unit \(k\)-minor over the given ring.

The largest such \(k\) under the order budget is \(\lfloor(p+1)/2\rfloor=\lceil p/2\rceil\). Thus no fully known rectangular pairing of actual tree and stump labels can alone yield a stage floor larger than that value. This does not restrict structured completion of unknown entries, support filtrations, compatibility across spaces, or linear combinations whose higher-order terms cancel by other identities. Stronger ERK/DIRK/SDIRK stage bounds necessarily use information of those sorts or other structural restrictions. This does not contradict the much stronger rank results obtained with structure in the project.

## 3. Canonical shape defects and the chain complement

There is a useful further consequence for an actual order-\(p\) tableau, independent of explicitness. For each tree \(t\) of order \(m\le p\), define its shape defect
\[
\mathbf q_t\coloneqq\boldsymbol\Phi_t(A)-\frac{m!}{t!}A^{m-1}\mathbf1 .
\tag{9}
\]
Every stump of cost at most \(p-m\) annihilates \(\mathbf q_t\): its completed exact weight on \(t\) is \(m!/t!\) times its completed exact weight on the order-\(m\) chain, by the shape independence in (3). This is unconditional for all RK tableaux satisfying those order conditions. The order-five proof's vector \(2A\mathbf c-\mathbf c^{\odot2}\) is the negative of (9) for the three-vertex bush, whose factorial is 3 and whose chain factorial is 6.

Fix \(D\ge1\) with \(2D-1\le p\), and put
\[
V_D=\operatorname{span}_R\{\boldsymbol\Phi_t:|t|\le D\},\quad
K_D=\operatorname{span}_R\{A^j\mathbf1:0\le j<D\},\quad
Q_D=\operatorname{span}_R\{\mathbf q_t:|t|\le D\}.
\tag{10}
\]
By the defining subtraction \(V_D=K_D+Q_D\). The \(D\times D\) pairing of the chain vectors with the first \(D\) chain-stump rows is exactly
\[
H_{ij}=\mathbf b^TA^{i+j}\mathbf1=\frac1{(i+j+1)!},\qquad 0\le i,j<D.
\tag{11}
\]
Its determinant is a unit by §2. Thus the chain vectors freely span \(K_D\), and since the chain rows kill every \(q_t\), the intersection \(K_D\cap Q_D=0\). In fact
\[
\boxed{V_D=K_D\oplus Q_D,\qquad
 Q_D=\{v\in V_D:\ell_C(v)=0\ \text{for all stumps of cost}\le p-D\}.}
\tag{12}
\]
The reverse inclusion follows because the chain rows \(i<D\) are among the permitted stumps and are nondegenerate on \(K_D\). The projection \(V_D\to K_D\) is explicitly obtained by applying these chain rows and multiplying their values by \(H^{-1}\); no choices of additional tests are needed. Over fields, \(\dim V_D=D+\dim Q_D\le s\), so forcing independent invisible shape defects can strengthen the generic rectangular rank bound. Over rings retain the direct-sum and unit-minor statements, without assuming the defect module free.

This gives a precise algebraic explanation of the recurring proof strategy: exact-flow tests identify the chain component of each low-order weight vector, but leave its shape defects invisible on the known rectangle. Explicit or diagonal constraints can force those defect vectors to be nonzero or independent, and further relations involving other grades or support are then essential.

## 4. The full exact-flow algebra

Over a ring in which every positive integer is a unit (in particular any characteristic-zero field), let the free rooted-tree module carry rooted-sum multiplication and the linear extension operator. Its map \(t\mapsto\varphi_t(x)\) from (5) onto \(R[x]\) is surjective because order-\(j+1\) chains give \(x^j/j!\). The kernel equals the common radical of all exact-flow stump pairings: one inclusion follows from the polynomial model; conversely, if a finite polynomial of degree at most \(D-1\) is annihilated by every stump, use the first \(D\) chain kernels, whose pairing with the chain polynomials has unit determinant by §2. The polynomial must vanish. Therefore the canonical exact-flow tree/stump quotient is the polynomial algebra \(R[x]\) with algebraic integration \(J\) as extension and \(B\) as output. It has infinite rank. This is the exact infinite-stage analogue of the finite minimal realization \(K^n\), not a finite RK tableau.
