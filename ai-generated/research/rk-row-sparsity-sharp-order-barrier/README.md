# Sharp order barrier for a cap on the number of predecessors

**Theorem.** Fix integers \(r\ge0\) and \(p\ge1\), and a nonzero commutative unital ring \(R\). There is an explicit Runge–Kutta tableau over \(R\), with at most \(r\) nonzero entries in each row of \(A\), satisfying the algebraic rooted-tree conditions through order \(p\), if and only if \(p\le(r+1)^2\) and \(p!\) is a unit in \(R\). There is no restriction on the output weights or total stage count. Necessity does not need explicitness. In particular, two predecessors permit order nine over the rationals and reals but not order ten.

## 1. A determinant that vanishes at every stage

Use the Butcher tree factorial \(\gamma(\tau)\), and let \(\mathbf c=A\mathbf1\). The chain of size \(p\) first forces \(p!\) to be a unit, so all reciprocals below are used only when the relevant order has been imposed. Write \(n=r+1\), \(d=n^2\), and for \(k\ge1\) define
\[
 M_k(i)\coloneqq (A\mathbf c^{\odot(k-1)})_i.\tag{1}
\]
The matrix \((M_{a+b+1}(i))_{0\le a,b<n}\) is a sum of at most \(r\) outer products: the term for predecessor \(j\) has entries \(a_{ij}c_j^a c_j^b\). Its determinant vanishes by multilinearity, even over a ring with zero divisors.

A term indexed by a permutation \(\pi\) in the determinant expansion is the Butcher weight vector component of a tree with \(n\) corolla children of sizes \(a+\pi(a)+1\). The tree has size \(1+\sum_a(a+\pi(a)+1)=d+1\), and its factorial is \((d+1)\prod_a(a+\pi(a)+1)\). Thus the order-\((d+1)\) conditions would imply
\[
 0=\sum_i b_i\det(M_{a+b+1}(i))_{a,b}
   =\frac1{d+1}\det\!\left(\frac1{a+b+1}\right)_{a,b}.
\]
The Cauchy determinant is a unit: its factors in both numerator and denominator are positive integers at most \(d+1\). For \(r=2\) the determinant is the five-term polynomial
\[
 M_1M_3M_5+2M_2M_3M_4-M_1M_4^2-M_2^2M_5-M_3^3.
\]
The required right-hand side is \(1/21600\).

Adding \(k\) leaves to the root instead shows that the determinant-weighted stage moments of degrees \(0\) through \(p-d-1\) form a constant multiple of \(1/(d+k+1)\). The nonsingular Hankel minor of size \(\lfloor(p-d+1)/2\rfloor\) proves that at least that many distinct abscissae have nonzero grouped determinant weights. Each contains an output-active row with at least \(n\) distinct donor abscissae with nonzero grouped coefficients.

## 2. Attainment by signed interpolation

The case \(r=0\) is Euler order one. For \(r\ge1\), work over \(S=\mathbb Z[1/p!]\). We will realize, as a linear combination of actual stages, the exact stage profile through tree size \(q+1\) for each \(0\le q<p\) and each \(t\in S\):
\[
 F_t(\tau)\coloneqq \frac{|\tau|}{\gamma(\tau)}t^{|\tau|-1}.\tag{2}
\]
For \(q=0\), take the initial zero row. For larger \(q\), fix parameters \((w_j,x_j)_{1\le j\le r}\). Construct the grade-\((q-1)\) stage combination at each \(t x_j\). For each tuple selecting one stage from each of those combinations, append a new stage with those selected predecessors, using coefficients \(t w_j\). If a predecessor repeats, combine its coefficients. In the output combination weight each new stage by the product of the selected combination weights.

In the expansion of a tree weight, assign each child tree \(\tau_k\) to one of the donors. The product of several weights on one donor is the weight of their rooted sum. That sum has grade \(\sum_k(|\tau_k|-1)\le q-1\) for the children assigned there, because the entire tree has at most \(q+1\) vertices. An empty assignment evaluates the constant one, which the leaf condition gives. Induction therefore replaces the donor products by the exact profiles, and the new combination evaluates the tree as
\[
 t^{|\tau|-1}\prod_k\left(\frac{|\tau_k|}{\gamma(\tau_k)}
       \sum_{j=1}^r w_j x_j^{|\tau_k|-1}\right).
\]
It suffices to combine these constructions so that evaluation at \(m_k=1/k\) is matched on all polynomials of weighted degree at most \(q\), where \(m_k\) has weight \(k\) and its parameterized value is \(\sum_j w_j x_j^{k-1}\).

Here is why the interpolation exists. Over any field, the kernel of this substitution (with the list of moment variables extended if necessary) is the ideal of maximal minors of an \((r+1)\)-row Hankel matrix. This follows from the [rational normal secant presentation, §2](https://arxiv.org/html/1709.05685#S2): the change \(w_j=u_j^L,\ x_j=v_j/u_j\) recovers its degree-\(L\) homogeneous parameterization and is injective into the Laurent polynomial ring. The Hankel minors are weighted homogeneous, and each has weight at least \((r+1)^2\) because both its row and its column indices are distinct. Thus all the moment monomials of weight at most \(q<d\) remain linearly independent after substitution. Each parameter has degree at most \(q\). Evaluation on \(\{0,1,\dots,q\}^{2r}\) is injective on polynomials of this separate degree by ordinary tensor-product interpolation, both over \(\mathbb Q\) and modulo every prime greater than \(p\). The integer matrix with those monomials as rows and grid evaluations as columns has full row rank over all these fields. In its Smith normal form, each nonzero invariant factor is therefore a unit in \(S\). Hence the matrix is surjective over \(S\); use it to match the target evaluation on all the moment monomials, including the constant. This completes the induction.

Finally, integrate the profiles at \(q=p-1\) by Lagrange quadrature on \(t=0,\dots,p-1\). The differences in its denominators are units in \(S\), and its elementary weight is \(\int_0^1F_t(\tau)\,dt=1/\gamma(\tau)\). Put the quadrature weights times the stage-combination weights into \(\mathbf b\). This is a finite explicit tableau; its triangular ordering is the order in which the stages were appended. Extension of scalars along \(S\to R\) proves the ring assertion. The construction uses signed coefficients and does not optimize stage count.

## Replay and proof status

Run `node order-nine-two-predecessors.js | diff -u expected.json -`. The rational script selects interpolation stencils by a modular rank check, solves and verifies them exactly over \(\mathbb Q\), and replays the 486 original rooted trees through order nine using a compressed specification of the finite tableau. The general argument is written mathematics using the stated secant theorem; it is not yet formalized in Lean. No priority claim is made.
