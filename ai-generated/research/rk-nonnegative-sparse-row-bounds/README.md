# Row sparsity with nonnegative output weights: general upper and constructive lower bounds

Status: general mathematical proof with independent audit §§1–7 and both exact standalone replays passed. No Lean compilation. This supplements the sharp unrestricted-sign [row-sparsity ceilings](../erk-sparse-row-sharp-all-orders). The general positivity bounds are not asserted sharp; the all-nonnegative one-strict-predecessor case is settled sharply in §§6–7. These do not replace stronger special-order or additional-clock restrictions already known. Nonnegative Butcher coefficients are not an assertion of SSP.

Fix a tableau over an ordered field, with \(b_i\ge0\) for all physical output weights. Let \(k\) be its maximum number of strict predecessor nonzeros in each row.

**Upper bounds.** For \(k\ge1\), an ERK has ordinary order \(p\le4k\). For a lower triangular tableau (DIRK, including strict SDIRK), \(p\le4k+2\), including \(k=0\). Intersect these with their respective unrestricted-sign row ceilings. They require nonnegative \(\mathbf b\), but impose no sign conditions on \(A\) or \(\mathbf c\). In particular orders above these bounds necessarily use a negative output weight.

**Constructive lower bounds.** Over the reals, and over every real closed field, there are tableaux with all \(a_{ij}\ge0,\ b_i\ge0\), and the same row-support bound, of every exact order in the following ranges (for \(k\ge1\)):
\[
 \begin{array}{c|c}
 \text{class}&\text{guaranteed exact orders}\\\hline
 \mathrm{ERK}&1,\ldots,2k+1\\
 \mathrm{DIRK}&1,\ldots,2k+2\\
 \text{strict }\mathrm{SDIRK}&1,\ldots,2k+1.
 \end{array}
\tag{1}
\]
The coefficients can all be real algebraic numbers. The constructions have nonnegative clocks and can use a strictly positive common diagonal in the last case. For \(k=0\) the respective sharp ceilings are one, two, two and the positive elementary methods suffice. No optimal stage count or general positivity ceiling is claimed. With one strict predecessor and all coefficients nonnegative, the sharper exact ceiling is four in all three classes, by §§6–7.

## 1. Nonnegative output weights force local exact quadrature

Put \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), and for \(d\ge1\) define the primitive defect
\[
                 \mathbf q_d\coloneqq dA\mathbf c^{\odot(d-1)}
                                           -\mathbf c^{\odot d}.
\tag{2}
\]
It is a homogeneous tree-shape defect of grade \(d\); \(\mathbf q_1=0\). If the tableau has order \(p\), then any product of two such defects through grade \(p-1\) has zero output. In particular
\[
                  \mathbf b^T(\mathbf q_d\odot\mathbf q_d)=0
                         \qquad(2d+1\le p).
\tag{3}
\]
Indeed the two terms of (2) are equal on the exact polynomial model, and the rooted products in its square have grade \(2d\), so every elementary weight in the square is paid and their reference readout is zero. This is also the earlier graded defect-transport identity.

Since every \(b_i\ge0\), (3) gives
\[
        (\mathbf q_d)_i=0
        \quad\text{for } b_i>0,\quad
                   1\le d\le\left\lfloor\frac{p-1}{2}\right\rfloor .
\tag{4}
\]
This is a statement about the actual physical output-supported rows, not about averaged clock classes.

At any such row with \(c_i\ne0\), normalize each nonzero row entry by putting \(x_j=c_j/c_i\), \(w_j=a_{ij}/c_i\), and group repeated normalized clocks. Equation (4) says its local quadrature
\[
                      Q_i(f)\coloneqq\sum_j w_j f(x_j)
\tag{5}
\]
equals the scalar moment functional \(I(X^r)=1/(r+1)\) through degree \(\lfloor(p-1)/2\rfloor-1\). This scaling is valid even for negative \(c_i\), and does not assume the row weights \(w_j\) are nonnegative.

Two positivity facts hold over every ordered field: for a nonzero polynomial \(P\), \(I(P^2)>0\) and \(I((1-X)P^2)>0\). Indeed the corresponding finite rational Gram matrices are positive definite over \(\mathbb R\) by the positive integrals on \((0,1)\); their leading principal determinants are thus positive rational numbers. Completing squares, or Sylvester's criterion algebraically, gives the same positivity over any ordered field. This use of the scalar moment functional requires no topological completeness of the coefficient field.

## 2. A squared polynomial mask excludes higher order

### 2.1. Explicit rows

Suppose \(p\ge4k+1\) with \(k\ge1\). Then every output-supported row with \(c_i\ne0\) has the normalized quadrature (5) exact through degree \(2k-1\), and uses at most \(k\) distinct nodes.

There must be exactly \(k\) distinct nodes: otherwise a monic polynomial \(P_i\) vanishing on all of them has degree at most \(k-1\), and exact quadrature of \(P_i^2\) would give \(0=I(P_i^2)>0\). Let now \(P_i\) be the actual degree-\(k\) monic polynomial vanishing on all its nodes. The polynomial \(P_i^2\) is monic degree \(2k\), and all its lower-degree terms are integrated exactly. Thus its zero quadrature value gives the first omitted moment discrepancy
\[
                    Q_i(X^{2k})-\frac1{2k+1}
                                   =-I(P_i^2)<0.
\tag{6}
\]
Returning to the actual stage clock,
\[
              c_i(\mathbf q_{2k+1})_i
                   =-(2k+1)c_i^{\,2k+2} I(P_i^2)<0
                      \qquad(b_i>0,\ c_i\ne0).
\tag{7}
\]
For \(c_i=0\) the product on the left is simply zero, regardless of its local next moment. Multiplication by \(C\) makes the clock exponent even, so this sign does not require \(c_i\ge0\).

But \(\mathbf b^TC\mathbf q_{2k+1}=0\) by the paid shape-defect budget \(2k+2\le p-1\) (valid for \(k\ge1\)). Every term is nonpositive by (7), and at least one is strictly negative: \(b^T c=1/2\) ensures some \(b_i>0,c_i\ne0\). This is impossible. Therefore \(p\le4k\).

### 2.2. Lower triangular rows including the diagonal

Suppose \(p\ge4k+3\). The local quadrature of every output-supported nonzero-clock row is exact through degree \(2k\), with at most \(k+1\) distinct nodes. A square mask shows there must be exactly \(k+1\): if there were at most \(k\), its node polynomial's square would be within the exact degree and contradict positivity.

In a lower triangular row with at most \(k\) strict predecessors, this forces the nonzero diagonal itself to contribute a distinct node, namely \(x=1\). Write the monic degree-\(k\) polynomial on the other \(k\) distinct nodes as \(R_i\). The monic polynomial \((X-1)R_i(X)^2\) of degree \(2k+1\) vanishes on every node. Since its lower-degree part is integrated exactly,
\[
                Q_i(X^{2k+1})-\frac1{2k+2}
                          = I((1-X)R_i^2)>0 .
\tag{8}
\]
The sign of the original defect is now positive without an extra clock multiplication:
\[
       (\mathbf q_{2k+2})_i
             =(2k+2)c_i^{\,2k+2} I((1-X)R_i^2)>0
                           \qquad(b_i>0,\ c_i\ne0).
\tag{9}
\]

For an output-supported zero-clock row, (4) says the actual row moments \(\sum_j a_{ij}c_j^r\) vanish for \(0\le r\le2k\). There are at most \(k+1\) distinct clocks carrying nonzero contributions. Group the coefficients by clock; the first that many zero moments give an invertible Vandermonde system, so every grouped row coefficient is zero. Hence all its row moments vanish, including \(r=2k+1\), and \((\mathbf q_{2k+2})_i=0\) there. This handles also \(k=0\) (a zero diagonal row).

The paid condition \(\mathbf b^T\mathbf q_{2k+2}=0\) now contradicts (9) and \(b^Tc=1/2\), since a positive term must occur and the others are nonnegative. Thus \(p\le4k+2\). No common-diagonal assumption was needed.

## 3. Positive quadratures for the constructive side

We use a few standard finite polynomial moment constructions, all of which can be obtained over the field of real algebraic numbers.

For any \(m\ge1\), the monic degree-\(m\) polynomial orthogonal to all lower degrees under \(I\) has rational coefficients and distinct roots in \((0,1)\): existence by the positive moment Gram matrix, and the usual sign-changing-root argument for a positive integral. Lagrange weights give a quadrature exact through degree \(2m-1\), by polynomial division and orthogonality. Each weight is positive, since it equals \(I(\ell_i^2)>0\) (degree \(2m-2\) is exact). This is the Gaussian rule. The first omitted moment at degree \(2m\) is nonzero by the monic squared-node-polynomial identity (6).

Similarly, using the monic degree-\(k\) polynomial orthogonal under the weight \(1-X\), together with node \(1\), gives a right-endpoint Radau rule with \(k+1\) nodes and exact degree \(2k\). Its \(k\) other nodes are distinct in \((0,1)\); all weights are positive by exact integration of Lagrange squares. This follows either by reflection of the left Radau construction in the clock-saturation proof or by the same polynomial division directly.

For **every** positive integer \(p\), we can choose an output quadrature with strictly interior, positive nodes and positive weights, exact through degree \(p-1\) but not \(p\). If \(p=2m\), use the \(m\)-node Gaussian rule. If \(p=2m-1\), choose a small nonzero rational \(\alpha\) and use the roots of
\[
                        G_m+\alpha G_{m-1},
\tag{10}
\]
where \(G_j\) are the monic uniform-weight orthogonal polynomials. At \(\alpha=0\) the roots are simple and interior and the Lagrange quadrature weights positive. These properties persist for sufficiently small \(|\alpha|\) (simple root isolation and continuity of the Vandermonde formulas). The polynomial (10) remains orthogonal to degrees at most \(m-2\), so its quadrature is exact through degree \(2m-2\). The next degree is not exact: the monic polynomial \(X^{m-1}(G_m+\alpha G_{m-1})\) vanishes at all nodes but has integral \(\alpha I(G_{m-1}^2)\ne0\). Its lower terms are paid. At \(m=1\) the same argument yields one interior node not equal to \(1/2\). Thus exactness at the desired output order and failure at the next bush can be forced without introducing negative output weights or a zero output clock.

All these quadrature coefficients are real algebraic: the moment linear systems are rational, the nodes solve rational polynomials, and the Lagrange weights are rational functions of those nodes.

## 4. Exact local stage profiles with nonnegative coefficients

For a prescribed positive target clock \(x\) and a grade budget \(g\), we construct a finite stage whose Butcher weights through that grade equal the exact polynomial profile
\(\phi_t(x)=x^{|t|-1}/F_t\). Each recursive stage gets its own copy of predecessor blocks, so there is no sharing/chronology conflict. This is a finite algebraic construction, not an ODE iteration convergence argument.

### 4.1. Explicit

Let \(g\le2k\). At positive budget choose the same \(k\)-node Gaussian rule, with nodes \(\xi_j\in(0,1)\) and positive weights \(w_j\). For the row at target clock \(x\), use coefficients \(xw_j\) on \(k\) predecessor stages constructed at target clocks \(x\xi_j\) with budget \(g-1\). At budget zero use a single origin stage; only its leaf weight is needed.

The row sum is \(x\). For any child tree \(u\) of a tree through grade \(g\), the predecessor profiles are exact for its grade \(|u|-1\le g-1\). Its extension factor is therefore
\[
             \sum_j xw_j\phi_u(x\xi_j)
               =\frac{x^{|u|}}{F_u}\sum_j w_j\xi_j^{|u|-1}
               =\frac{x^{|u|}}{u!}.
\tag{11}
\]
The last equality uses the local rule's degree \(2k-1\). Multiplying over the root children gives precisely the prescribed profile, inductively. Every actual row is nonnegative and has at most \(k\) strict predecessors.

### 4.2. Variable diagonal

Let \(g\le2k+1\). Use the right Radau rule with its \(k\) interior nodes and endpoint \(1\). Give the target row the nonnegative diagonal \(xw_*\) at the endpoint, and coefficients \(xw_j\) on the \(k\) predecessor copies with clocks \(x\xi_j\) and budget \(g-1\). At budget zero any nonnegative one-stage diagonal is enough.

Induct also on the actual tree grade within this stage: the self contribution to the extension of a child \(u\) uses \(xw_* \phi_u(x)\), already established because the child is smaller; the strict contributions are as in (11). Their combined factor is \(x^{|u|}/u!\) by the local degree \(2k\) quadrature, now including the endpoint. Thus the prescribed profile is attained. Every row has \(k\) strict predecessors or fewer, and all coefficients are nonnegative; diagonals may vary with the target clocks.

### 4.3. Common strictly positive diagonal

Let \(g\le2k\), and suppose we want a finite list of positive output target clocks. We show there is one sufficiently small positive diagonal \(\gamma\) which works throughout all their recursive predecessor blocks.

Define the perturbed moment functional
\[
                    I_\lambda(f)\coloneqq I(f)-\lambda f(1).
\tag{12}
\]
At \(\lambda=0\), its \(k\)-node Gaussian construction has simple interior roots, positive weights and invertible Gram system. For all \(0\le\lambda\le\lambda_0\), with \(\lambda_0>0\) sufficiently small, the monic polynomial determined by the degree-\((k-1)\) orthogonality system for \(I_\lambda\) retains \(k\) distinct interior roots, uniformly bounded below by some \(a>0\); its Lagrange weights \(w_j(\lambda)\) remain positive. Indeed the system and weights vary continuously (rationally in the moments and then continuously in the ordered simple roots), and these are strict properties at zero. Polynomial division gives quadrature exactness for \(I_\lambda\) through degree \(2k-1\). Therefore
\[
                     \lambda f(1)+\sum_j w_j(\lambda)
                               f(\xi_j(\lambda))=I(f)
                           \quad(\deg f\le2k-1).
\tag{13}
\]
The functional \(I_\lambda\) need not be a positive measure on every function; the finite moment rule and positive weights here follow from the small perturbation, exactly as stated.

Let \(x_{\min}\) be the smallest prescribed positive output clock, and choose one positive rational \(\gamma\) with
\[
                      \gamma\le \lambda_0 x_{\min} a^g .
\tag{14}
\]
Every recursive child clock is \(x\xi_j\) with \(\xi_j\ge a\), and depth is at most \(g\). Thus at every positive-budget node, \(\lambda=\gamma/x\) lies in \((0,\lambda_0]\), so (13) is available. Give that row the common diagonal \(\gamma=x\lambda\), and its \(k\) strict predecessor coefficients \(xw_j(\lambda)\) on recursively constructed stages of clocks \(x\xi_j(\lambda)\), at budget one less. At budget zero use a one-stage tableau with diagonal exactly \(\gamma\), which has leaf weight one as required.

The row sum at every positive-budget node is \(x\) by (13) for the constant. As in the variable-diagonal construction, induct on the smaller child tree within the stage for its self contribution. Equation (13) gives the extension factor \(x^{|u|}/u!\) for every child within this budget. Hence the prescribed reference profile is exact through grade \(g\). All rows have the same nonzero positive diagonal \(\gamma\), at most \(k\) strictly earlier nonzeros, and nonnegative coefficients.

Use rational \(\gamma\) as chosen and real algebraic output target clocks. At each finite recursive node \(\lambda\) is algebraic, the moment linear system has algebraic entries, the simple roots and Lagrange weights are algebraic, and child clocks are products of algebraic numbers. Thus the entire tableau uses real algebraic coefficients. The positive real construction therefore transfers to any real closed field, since these finitely many algebraic identities and inequalities are preserved.

## 5. Assemble exact ordinary orders

Choose the positive output quadrature of §3 with exact degree \(p-1\) but not \(p\) and interior nodes. For each of its clocks \(x_i\), construct a final stage with exact reference profile through grade \(g=p-1\) by §4. In the common-diagonal case choose \(\gamma\) once for the full list of roots as in (14). Take disjoint blocks and place the positive quadrature weights on their designated root stages, all other output weights zero.

For every tree of order at most \(p\), its elementary weight is the output quadrature of \(\phi_t(x)=x^{|t|-1}/F_t\), hence \(1/t!\). For the order-\((p+1)\) bush, its actual weight vector is always the corresponding power of the actual clocks, independent of any unconstructed higher-grade profile. At \(p\ge2\) the designated root clocks are their prescribed quadrature nodes, so its output residual is nonzero by the quadrature choice. For \(p=1\), use a one-stage explicit origin (ERK) or choose a single positive diagonal different from \(1/2\) for the implicit cases; these give exact first order directly. Thus every claimed order is exact.

The grade budgets supported by §4 are \(g\le2k,2k+1,2k\), respectively, giving (1). A crude stage bound is the number of output nodes times the size of a complete \(k\)-ary dependency tree of depth \(p-1\). No efficient stage count is claimed. The output weights are nonnegative but many are zero, while all physical row coefficients and clocks are also nonnegative. These constructions need not be SSP or have desirable absolute stability regions.


## 6. A stronger common-diagonal restriction with all coefficients nonnegative, and the sharp one-predecessor case

Now impose also \(a_{ij}\ge0\) on a strict SDIRK with common diagonal \(\gamma>0\). Every clock is at least \(\gamma\), whether its output weight vanishes or not. If \(p\ge5\), (4) gives \((A\mathbf c)_i=c_i^2/2\) at every output-supported row. Nonnegativity and the common diagonal give
\[
 (A\mathbf c)_i
  =\gamma c_i+\sum_{j<i}a_{ij}c_j
  \ \ge\ \gamma c_i+\gamma(c_i-\gamma)
  =2\gamma c_i-\gamma^2 .
\]
Consequently \((c_i/\gamma)^2-4(c_i/\gamma)+2\ge0\) there. Since \(c_i/\gamma\ge1\), it must be greater than three: on the interval \([1,3]\) this quadratic equals \((c_i/\gamma-2)^2-2\le-1\).

Let \(r=\lfloor(p-2)/2\rfloor\), so the polynomial \((X-3\gamma)(1-X)^{2r}\) has paid degree \(2r+1\le p-1\). Its value is nonnegative at every output-supported clock and positive at any such clock not equal to one. There is at least one of the latter because \(b^T\mathbf1=1,\ b^T\mathbf c=1/2\). Exact quadrature therefore gives
\[
 0< I((X-3\gamma)(1-X)^{2r})
     =\frac{1}{2r+1}\left(\frac1{2r+2}-3\gamma\right).
\]
In particular
\[
                  \gamma<\frac1{3(2\lfloor(p-2)/2\rfloor+2)}
                            \qquad(p\ge5).
\tag{15}
\]
This algebraic bound works over every ordered field. By the sharp common-diagonal row theorem, at the unrestricted-sign ceiling \(p=(k+1)^2+1\) the diagonal would have to be \(1/p\), violating (15) whenever \(k\ge1\). Hence with all physical coefficients nonnegative the common-diagonal ceiling is at most \((k+1)^2\) (also intersect with §2.2). This is an additional restriction from the sign of the internal rows, not a statement about nonnegative output weights alone.

For one strict predecessor \(k=1\), this rules out fifth order, and there is an exact **fourth-order** strict SDIRK with nonnegative coefficients and lower bandwidth one. We give a rational construction, including the required positivity and moment rank.

At diagonal zero, consider a path of four explicit stages with successive strict coefficients \(z,y,x>0\) from its origin to its output root. Its eight rooted-tree weights through order four, in a suitable order, are
\[
                     1,\ x,\ x^2,\ xy,\ x^3,\ x^2y,\ xy^2,\ xyz .
\]
Let \(X,Y,Z\) be independently sampled from positive finite quadratures for the uniform moments on \([0,1]\), and substitute \(x=X,\ y=XY,\ z=XYZ\). Use the following rational quadrature nodes and weights (paired in the written order):
\[
 \begin{array}{c|c|c}
 &\text{nodes}&\text{weights}\\\hline
 X&(1/8,3/8,5/8,7/8)&(13/48,11/48,11/48,13/48)\\
 Y&(1/6,1/2,5/6)&(3/8,1/4,3/8)\\
 Z&(1/4,3/4)&(1/2,1/2).
 \end{array}
\]
They are exact through degrees three, two, and one, respectively (direct moments). The 24 disjoint paths with output weights the tensor products of these positive weights have all eight required elementary weights:
\[
                       1,\ \frac12,\ \frac13,\ \frac16,\
                          \frac14,\ \frac18,\ \frac1{12},\ \frac1{24}.
\]
For example \(E(xy^2)=E(X^3)E(Y^2)=1/12\), and \(E(xyz)=E(X^3)E(Y^2)E(Z)=1/24\). The eight profile functions in the independent grid variables are the distinct monomials
\(1,X,X^2,X^2Y,X^3,X^3Y,X^3Y^2,X^3Y^2Z\).
They are independent on the \(4\times3\times2\) grid by the tensor Vandermonde argument, since their individual degrees are at most \(3,2,1\). Thus the \(8\times24\) output profile matrix has full row rank over \(\mathbb Q\).

Add the same rational positive diagonal \(\gamma\) to all stages of all these paths, leaving their positive strict coefficients unchanged. The eight profile columns vary polynomially in \(\gamma\). Select any nonsingular eight-column minor at \(\gamma=0\); it remains nonsingular for sufficiently small \(\gamma\). Keep the other sixteen output weights fixed and solve the eight order equations for these selected output weights. The solution is continuous in \(\gamma\) near zero by the inverse matrix formula, and equals the original strictly positive tensor weights at zero. Thus the adjusted weights remain strictly positive for sufficiently small positive \(\gamma\). Choose a rational such \(\gamma\ne1/5\); the whole tableau is rational and nonnegative, with one strict predecessor only and a common positive diagonal. It has order at least four by construction, and the fifth-order diagonal condition (or (15)) excludes order five. It is exactly fourth order. The disjoint paths are consecutive, so they also have lower bandwidth one. The exact replay supplies a rational choice by solving the minor directly. This proves the sharp all-nonnegative-coefficient strict SDIRK ceiling \(4\) for one strict predecessor over every ordered field.


## 7. The one-predecessor varying-diagonal case also has sharp all-nonnegative ceiling four

The all-nonnegative-coefficient ceiling for one strict predecessor is four even if the diagonal may vary. The following sharper argument is special to one predecessor and uses only order-five equations. It also applies to the common-diagonal case, independently of (15).

Suppose \(A,\mathbf b\ge0\), the tableau is lower triangular with at most one strict predecessor per row, and it has order at least five. For every \(b_i>0\), (4) makes \(\mathbf q_2\) zero. If \(c_i=0\), all entries of that row are zero because they are nonnegative and sum to zero. Such rows contribute nothing to the following higher-weight conditions.

At a nonzero output clock \(c_i>0\), the normalized rule (5) has at most one strict predecessor and the possible own endpoint \(1\), with nonnegative weights. It must have a nonzero strict coefficient (otherwise it cannot have first normalized moment \(1/2\)). Writing \(\lambda=a_{ii}/c_i\), its strict weight is \(1-\lambda\) and predecessor clock \(\xi\ge0\) satisfies
\[
                 \lambda+(1-\lambda)\xi=\tfrac12.
\]
Hence \(0\le\lambda\le1/2\) and \(0\le\xi\le1/2\). The polynomial \(f(X)=X(X-\tfrac12)(X-1)\) is nonnegative on this rule's possible nodes, including the own endpoint, and \(I(f)=0\).

The order-five conditions give, for each monomial of degree \(j\le3\),
\[
 \sum_{i:c_i>0} b_i c_i^4 Q_i(X^j)
   =\mathbf b^T C^{3-j}A\mathbf c^{\odot j}
   =\frac1{5(j+1)}.
\tag{16}
\]
Zero-clock rows on the output support have zero row and do not affect the identity. Thus the positive aggregate of the local rules integrates \(f\) to zero. Each local rule on the nonzero output support must itself give \(Q_i(f)=0\). Its strictly positive predecessor weight implies \(\xi=0\) or \(1/2\). The first-moment equation leaves just two types:
- \(M\): \(\lambda=0,\ \xi=1/2\), the one-node midpoint rule;
- \(T\): \(\lambda=1/2,\ \xi=0\), the endpoint trapezoidal rule.

Their second normalized moments are \(1/4\) and \(1/2\). More generally the paid tests \(b^T C^{n-3}\mathbf q_3=0\) for \(n=3,4\) give
\[
 \sum_{i\in T} b_i c_i^n =\frac13\,\mathbf b^T\mathbf c^{\odot n}
                            =\frac1{3(n+1)}.
\tag{17}
\]
Indeed the normalized aggregate second moment, with weights \(b_i c_i^n\), must be \(1/3\) times the total mass, and the mixture of \(1/4,1/2\) forces the trapezoidal mass fraction \(1/3\).

For a type \(T\) row the strict predecessor has zero clock, hence zero row by \(A\ge0\). The diagonal is \(c_i/2\). Thus
\[
 (A^2\mathbf c^{\odot2})_i=c_i^4/4,\qquad
 (A^2\mathbf c)_i=c_i^3/4 .
\tag{18}
\]
The trapezoidal contribution to the fifth-order weight \(\mathbf b^T A^2\mathbf c^{\odot2}\) is already \(1/(4\cdot15)=1/60\) by (17), exactly its required order condition. All remaining terms of that weight are nonnegative since \(A,\mathbf b,\mathbf c\ge0\). Therefore each type \(M\) row on the nonzero output support has \((A^2\mathbf c^{\odot2})_i=0\). Such a row has one strict coefficient \(c_i>0\) to its predecessor \(j\), and no diagonal. It follows that \((A\mathbf c^{\odot2})_j=0\). By nonnegativity of the actual entries, every term \(a_{jl}c_l^2\) is zero, hence \(a_{jl}c_l=0\) too. Consequently \((A\mathbf c)_j=0\) and the midpoint row has \((A^2\mathbf c)_i=0\).

But now the fourth-order condition \(\mathbf b^TA^2\mathbf c=1/24\) fails: by (18), (17), and the zero contributions from the midpoint and zero-clock rows, it is exactly \(1/(4\cdot12)=1/48\). This contradiction proves no fifth-order method with the stated nonnegativity and one strict predecessor.

The fourth-order variable-diagonal construction in §4.2 with \(k=1\) is attained by the rational right Radau rule on \((1/3,1)\) and a rational positive output quadrature (the replay gives one). It uses only paths, hence lower bandwidth one. The classical explicit fourth-order method also has this support and nonnegative coefficients, and §6 supplies a rational strict common-diagonal fourth-order example. Accordingly the sharp ordinary order ceiling with **all** tableau coefficients nonnegative and at most one strict predecessor (or lower bandwidth one) is four in each of ERK, DIRK and strict SDIRK, over every ordered field. The upper argument here is not asserted when only the output weights or only the clocks are nonnegative.
