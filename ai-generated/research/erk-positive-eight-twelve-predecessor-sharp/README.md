# Three-parameter positive sparse quadratures: sharp ceilings for eight through twelve predecessors

Status: independently peer-audited mathematical proof and exact rational replay; not a Lean formalization. The eight-predecessor upper certificate and all five lower constructions were independently replayed. The nine-through-twelve upper extensions were exactly replayed by the author and independently audited for mathematical and algorithmic applicability, but their new cells were not separately rerun by the reviewer.

**Theorem.** For each \(k\in\{8,9,10,11,12\}\), an ERK tableau over an ordered field with all coefficients of \(A,\mathbf b\) nonnegative and at most \(k\) nonzero entries per row has order at most \(4k-5\). This ceiling is attained over every real closed field. The sharp real ceilings are therefore
\[
\begin{array}{c|ccccc}
 k&8&9&10&11&12\\\hline
 \text{maximum order}&27&31&35&39&43.
\end{array}
\]
The same attaining orders are feasible for varying-diagonal DIRK and strict SDIRK with at most \(k\) strict predecessors and nonnegative physical coefficients, without a matching implicit upper claim.

This extends the earlier two-parameter Jacobi mixture and local norm proofs. The new local quadratures have a free penultimate diagonal as well as the final two Jacobi parameters. The coefficient-domain distinction matters: the lower constructions here are algebraic, not generally rational.

## 1. Reduction to local quadratures of degree \(2k-4\)

As in the preceding positive sparse proof, if \(A,\mathbf b\ge0\) and the tableau has order \(p_0\), the square stage defects
\[
 \mathbf b^\top\left(A\mathbf c^j-\frac{\mathbf c^{j+1}}{j+1}\right)^{\odot2}=0
 \qquad(2j+3\le p_0)
\tag{1}
\]
force the vector inside the square to vanish on every stage with \(b_i>0\). For \(c_i>0\) there, the local positive probability quadrature
\[
 Q_i(f)\coloneqq\sum_{\ell<i}\frac{a_{i\ell}}{c_i}f(c_\ell/c_i)
\tag{2}
\]
is uniform-exact through degree \(\lfloor(p_0-1)/2\rfloor-1\). It has at most \(k\) distinct nodes, all nonnegative. At a zero-clock stage nonnegative \(A\) gives an identically zero row.

Moreover, the nonnegative weights \(p_0 b_i c_i^{p_0-1}\) sum to one and make the average of (2) exactly uniform through degree \(p_0-2\), by the order conditions
\[
 p_0\mathbf b^\top\! C^{p_0-2-j}A\mathbf c^j=\frac1{j+1}
              \qquad (0\le j\le p_0-2),\qquad C=\operatorname{diag}(\mathbf c).
\tag{3}
\]
Here \(\mathbf c=A\mathbf1\), and powers of vectors are entrywise. Suppose henceforth in the upper-bound argument that \(8\le k\le12\) and \(p_0=4k-4\). Then each nonzero local quadrature is exact through degree \(2k-4\) and the average through degree \(4k-6\).

## 2. The three free parameters and the exact norm recurrence

Use the centered variable \(Y=X-1/2\). Write \(G_j\) for the monic uniform Legendre polynomials and \(h_j\) for their squared uniform norms. The rational identities
\[
 G_{j+1}=YG_j-\beta_jG_{j-1},\qquad
 G_0=1,\quad G_1=Y,\quad
 h_0=1,\quad\beta_j=h_j/h_{j-1}=\frac{j^2}{4(4j^2-1)}
\tag{4}
\]
hold over every ordered field, with coefficientwise polynomial integration.

The following representation is valid for any positive quadrature \(Q\) supported on at most \(k\) nodes and uniform-exact through degree \(2k-4\). The first \(k-1\) functions \(G_0,\ldots,G_{k-2}\) on its support have their exact uniform inner products. Define
\[
 a\coloneqq Q(YG_{k-2}^2)/h_{k-2},\qquad
 P_{k-1}\coloneqq G_{k-1}-aG_{k-2},\qquad
 z\coloneqq Q(P_{k-1}^2)/h_{k-2}\ge0 .
\tag{5}
\]
Then \(P_{k-1}\) is \(Q\)-orthogonal to the first \(k-1\) functions: for \(G_j\) with \(j<k-2\) the exactness of degree \(2k-4\) suffices, while for \(j=k-2\) the definition of \(a\) and the recurrence (4) ensure orthogonality. If \(z>0\), these \(k\) functions form an orthogonal basis of the space of functions on the distinct-node support. Multiplication by \(Y\) is self-adjoint for the inner product \(Q(fg)\); hence
\[
 YG_{k-2}=P_{k-1}+aG_{k-2}+\beta_{k-2}G_{k-3},
 \qquad YP_{k-1}=sP_{k-1}+zG_{k-2},
 \qquad s=\frac{Q(YP_{k-1}^2)}{Q(P_{k-1}^2)} .
\tag{6}
\]
The coefficient \(z\) in the second identity follows by pairing with the first; all earlier coefficients vanish by orthogonality. If \(z=0\), then \(P_{k-1}\) vanishes on the support, and both identities hold with \(s=0\). Since the nodes in (2) are nonnegative, \(Y\ge-1/2\) on the support. The first parameter in (5) and the last parameter in (6) are weighted averages of \(Y\) with nonnegative weights. Thus the local parameters satisfy
\[
                         z\ge0,\qquad a,s\ge-1/2 .
\tag{7}
\]
No upper bound on the nodes or the parameters is required.

Use formal basis coordinates \(\mathbf e_0,\ldots,\mathbf e_{k-1}\) for the functions \(G_0,\ldots,G_{k-2},P_{k-1}\). Multiplication by \(Y\) is represented in these coordinates by
\[
 \begin{aligned}
 T\mathbf e_j&=\mathbf e_{j+1}+\beta_j\mathbf e_{j-1}
                                    &&(0\le j<k-2),\\
 T\mathbf e_{k-2}&=\mathbf e_{k-1}+a\mathbf e_{k-2}
                                      +\beta_{k-2}\mathbf e_{k-3},\\
 T\mathbf e_{k-1}&=s\mathbf e_{k-1}+z\mathbf e_{k-2}.
 \end{aligned}
\tag{8}
\]
Omit the second term when \(j=0\). The coefficients of \(G_j\) in this basis obey
\[
 \mathbf v_j\coloneqq\mathbf e_j\ (0\le j\le k-2),\qquad
 \mathbf v_{j+1}\coloneqq T\mathbf v_j-\beta_j\mathbf v_{j-1}
                     \quad(j\ge k-2).
\tag{9}
\]
This identity on the support also holds when \(z=0\), whether or not all formal basis functions are independent. Consequently the relative squared norms are rational polynomials in the three parameters:
\[
 r_j\coloneqq\frac{Q(G_j^2)}{h_j}
       =\frac{\sum_{i=0}^{k-2}h_i v_{j,i}^2
                        +z h_{k-2}v_{j,k-1}^2}{h_j}.
\tag{10}
\]

## 3. One strict polynomial inequality for all five upper bounds

For \(8\le k\le12\), the recurrence (8)–(10) gives the polynomial
\[
 D_k(z,a,s)\coloneqq r_{2k-3}
 -\frac{84r_{k-1}+35r_k+159r_{k+1}+284r_{k+2}
                  +275r_{k+3}+275r_{k+4}}{1000}
 +\frac{112}{1000}.
\tag{11}
\]
The same six rational coefficients work in all five cases. We claim that this polynomial is strictly positive on (7). The following finite rational polynomial certificates prove this, with no assumption about bounded abscissae. The respective degrees in \(z,a,s\) are \(k-1,2k-2,2k-4\). No conclusion for \(k>12\) is drawn from these finite certificates.

Partition the domain (7) into these five regions:
\[
\begin{array}{l|l|r|r}
\text{region besides }z\ge0&\text{bounded coordinates}&
      \text{final cells}&\text{maximum depth}\\\hline
a\ge1,\ s\ge0&\text{none}&1&0\\
a\ge1,\ -1/2\le s\le0&s&1&0\\
-1/2\le a\le1,\ s\ge1&a&4&3\\
z\ge2,\ -1/2\le a,s\le1&a,s&1&0\\
0\le z\le2,\ -1/2\le a,s\le1&z,a,s&\text{below}&\text{below}
\end{array}
\tag{12}
\]
The first four rows have the displayed counts for each \(k\). For the compact last region the exact counts are
\[
\begin{array}{c|r|r}
k&\text{final cells}&\text{maximum depth}\\\hline
8&4782&25\\
9&5477&28\\
10&6532&28\\
11&7281&28\\
12&7985&28
\end{array}
\tag{12a}
\]
These regions cover (7). Shift each unbounded coordinate to have lower endpoint zero. On each bounded coordinate use the tensor Bernstein basis, affinely scaled to the specified interval; on each unbounded coordinate retain the ordinary power basis. For the second region one may use \(-s\in[0,1/2]\) as the bounded coordinate. Every resulting mixed power/Bernstein basis function is nonnegative throughout its cell.

The exact algorithm for each row of (12) is the following. In a bounded coordinate of degree \(d\), after affine substitution to \([0,1]\), change power coefficients \(c_j\) to Bernstein coefficients
\[
                      B_i=\sum_{j=0}^{i}
                                  c_j\frac{\binom ij}{\binom dj}.
\tag{13}
\]
Apply this independently to every bounded coordinate. Certify a cell if all mixed-basis coefficients are nonnegative, and if all coefficients with every unbounded exponent zero are strictly positive. Otherwise bisect the cell at the midpoint of a bounded coordinate, cycling through its bounded coordinates in the order \(z,a,s\). Use the exact de Casteljau subdivision of the affected Bernstein coefficients. The companion verifier clears the initial rational denominators to one positive integer denominator. At each midpoint subdivision of degree \(d\), it takes the successive adjacent sums and rescales their levels by the appropriate powers of two to retain a common positive denominator. Therefore every sign test is an exact integer test. It verifies that all five regions terminate with the exact counts and depths in (12) and (12a), for each listed value of \(k\).

This establishes strict positivity: on a certified cell the part with all unbounded exponents zero is a Bernstein polynomial with strictly positive coefficients, and the rest is nonnegative. It proves a polynomial inequality even over a non-Archimedean ordered field, since the partition is finite and rational. The proof does not extrapolate from a grid or a floating-point estimate.

Now the uniform mixture in (3) makes the average of each \(r_j\), \(k-1\le j\le2k-3\), equal to one. Each squared polynomial has degree at most \(4k-6\). With these averages the left side of (11) has average zero, because its six subtracted coefficients sum to \(1112/1000\). Strict positivity and positive mixture weights contradict that fact. Thus order \(4k-4\) is impossible in each of the five cases.

## 4. Positive three-parameter mixtures for \(8\le k\le12\)

For the attaining orders use the symmetric uniform Jacobi matrix, fixing the leading entries through the adjacent entry \(\sqrt{\beta_{k-2}}\). All diagonals through index \(k-3\) (zero-based) are zero. Give index \(k-2\) the diagonal \(a\), append one final adjacent entry \(\sqrt z>0\), and give index \(k-1\) the diagonal \(s\). This finite matrix is irreducible tridiagonal, so its spectral quadrature at the first coordinate has distinct nodes and positive probability weights. Its moments agree with the uniform moments through degree \(2k-4\): any return path from the first coordinate using the free penultimate diagonal requires at least \(2k-3\) steps, and use of the final free edge requires at least \(2k-2\).

Define
\[
                       a_k\coloneqq\frac{2(2k-3)}{k-1}.
\tag{14}
\]
All nodes are interior to \((-1/2,1/2)\) when both
\[
       1/a_k\pm a>0,\qquad
       1/2\pm s>0,\qquad
       0<z<(1/a_k\pm a)(1/2\pm s)
\tag{15}
\]
hold, with matched choices of signs. To see this, take the Schur complements of the leading uniform \((k-2)\)-by-\((k-2)\) block in \(I/2\pm J\). The next diagonal of the Schur complement is
\[
  \frac12-\beta_{k-2}\frac{G_{k-3}(1/2)}{G_{k-2}(1/2)}
       \ \pm a=\frac{G_{k-1}(1/2)}{G_{k-2}(1/2)}\pm a
       =1/a_k\pm a.
\]
The final Schur complement is \(1/2\pm s-z/(1/a_k\pm a)\). This proves (15).

Use the following finite lists of rational parameter triples. In row position \(r\) (starting at one), let
\[
 (u,v,w)\coloneqq(i/24,j/24,\ell/24),
 \quad\text{except that if }i=j=0\text{ set }v=r/2400.
\tag{16}
\]
Choose the parameters
\[
              a\coloneqq u/a_k,\quad s\coloneqq v/2,\quad
              z\coloneqq\frac{w(1+uv-|u+v|)}{2a_k}.
\tag{17}
\]
For every triple, use both simultaneous signs \((a,s)\) and \((-a,-s)\), with \(z\) unchanged.
\[
\begin{array}{c|l}
 k& (i,j,\ell)\\\hline
8&(0,-23,1),(0,0,21),(11,15,23),(15,21,22),(1,0,3),(9,-12,9),(15,12,15)\\
9&(0,-23,1),(0,0,21),(10,16,23),(16,-3,22),(17,22,21),(3,6,3),(7,21,18),(10,15,7)\\
10&(0,0,21),(10,16,22),(16,22,20),(11,17,7),(20,-1,20),(1,10,3),(4,-4,23),(17,18,17),(19,9,15)\\
11&(0,0,22),(14,22,21),(8,-18,9),(6,-5,2),(20,-12,20),(18,19,18),(19,12,16),(20,4,18),(18,-19,23),(4,-12,4)\\
12&(0,0,22),(2,-14,4),(19,23,20),(0,0,1),(4,20,7),(20,7,16),(20,14,18),(19,20,18),(17,-18,23),(10,-8,3),(20,-14,17)
\end{array}
\tag{18}
\]
Indeed \(0<w<1\), \(|u|,|v|<1\), and \(1+uv-|u+v|\) is the smaller of \((1+u)(1+v)\) and \((1-u)(1-v)\). Thus (15) holds strictly for all rules. The moments, although the spectral nodes may be algebraic, are rational and can be computed exactly as the first coordinate of \(T^n\mathbf e_0\) using (8).

For each row, solve the square system of \(k-1\) equations in the \(k-1\) pair probabilities with columns of mass one and the normalized high even moments of degrees \(2k-2,2k,\ldots,4k-8\) (normalize by the nonzero uniform centered moments). The right side is all ones. The exact verifier checks a nonzero determinant and that each Cramer probability exceeds \(1/1000\). Split every probability equally between a rule and its reflection. The mixture is then exact through degree \(4k-7\): all low moments are fixed, the even high moments are the solved equations, and the odd ones cancel by symmetry. The verifier also checks these identities directly.

For perturbation stability we need full affine rank. The even rank is \(k-2\) by the solved nonzero determinant. In the odd coordinates of degrees \(2k-3,2k-1,\ldots,4k-7\) the \(k-1\) differences between reflected pairs have rank \(k-1\), by a further exact nonzero determinant. The signed rules thus have full affine dimension \(2k-3\) in the high coordinates. Their strictly positive probability mixture puts the uniform target in the convex interior.

## 5. Lifting to Runge–Kutta tableaux

For the lower construction, set \(p=4k-5\) and \(g=p-1\). The positive local-mixture induction in the preceding proof requires each local quadrature to match the moments through degree \(m-1\), where \(m=\max(1,\lfloor g/2\rfloor)\), and the average through degree \(g-1\). Here these are precisely degrees \(2k-4\) and \(4k-7\), respectively. A product of local moments of total weighted grade at most \(g\), with the moment of index \(j\) counted with grade \(j+1\), contains at most one high-index factor \(j\ge m\). Hence the local mixture preserves every such product, not just separate moments. Independently replacing each predecessor by its earlier-stage mixture respects products using the same predecessor, because rooted sums combine those products before applying induction on grade. Scaling a local rule to each prescribed positive clock gives nonnegative coefficients and at most \(k\) strict predecessors. The output uses a positive rational quadrature exact through degree \(p-1\) but not degree \(p\), as in the preceding proof, making the final order exactly \(p\).

The common positive diagonal construction also follows the same induction. At clock \(x\) replace the local strict-part moment functional by \(I_\lambda=I-\lambda\operatorname{ev}_1\), where \(\lambda=\gamma/x\). For small \(\lambda\) use the first recurrence coefficients of the normalized perturbed functional through \(\beta_{k-2}\) and the diagonals through index \(k-3\), and append the same free \(a,z,s\) parameters. These coefficients vary continuously by the finite Gram equations, which remain positive definite near zero. The return-path argument preserves all low moments through degree \(2k-4\); node interior and positive weights persist, and multiply the normalized spectral weights by \(1-\lambda\). The full high-coordinate interior established in §4 persists under this finite perturbation, so the required strict-part local mixtures exist uniformly for small positive \(\lambda\). All predecessor ratios stay uniformly bounded away from zero. One sufficiently small rational \(\gamma>0\) consequently works through the finite recursion, including its one-predecessor base stages at fixed clock. Self-stage terms are expanded recursively in tree order before the local-product averaging, exactly as in the preceding positive-mixture proof.

The spectral nodes and weights and the finite convex solutions can be chosen real algebraic, and the output quadrature and common diagonal rational. Thus the resulting finite tableaux transfer to every real closed field. These results concern existence without restricting the number of stages; they do not claim rational attainment or stability.

## Exact replay

Run `node verify.js` with a JavaScript runtime supporting BigInt. The upper certificate uses integer Bernstein subdivision; the lower certificate uses exact rational recurrence and determinant arithmetic. It checks all five tail/compact partitions at each of the five row caps, Schur guards, positive probabilities, exact local and mixture moments, and both even and odd rank conditions. No floating-point approximation or compiler for Lean is used.


