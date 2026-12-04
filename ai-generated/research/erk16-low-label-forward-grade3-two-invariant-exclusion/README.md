# A grade-three cyclic head with two invariant forward axes is impossible

**Theorem.** In an original real strictly explicit 25-stage order-sixteen chart with \(f_8=9\), zero first reverse seed and \(\dim L_6=7\), suppose the quadratic seed has at most three numerical labels. If the reverse invariant part of \(L_4\) has rank three, then the combination
\[
                 \dim V=2,\qquad f_3=3
\tag{1}
\]
is impossible, where \(V\) is the maximal clock-invariant part of \(F_5\). This includes the three-label chart and some unmatched one- and two-label charts. It needs no hypothesis on the weighted forward quadratic defect or the number of silent stages.

## 1. The actual invariant part is a pair of clock-homogeneous blocks

Use the [two cyclic chains and weighted comparison](../erk16-low-seed-silent-axis-saturation/README.md#1-two-actual-one-rank-chains-and-the-weighted-trace). With \(C=\operatorname{diag}(\mathbf c)\) and \(\mathbf c=A\mathbf1\), write
\[
                F_m=V+\mathbf w\,\mathbb R[X]_{\le m-3}(\mathbf c),
                           \quad 3\le m\le7.
\tag{2}
\]
For \(m=5,6,7\) these are the original two marked steps. For \(m=3,4\), the upper inclusions come by comparing two or one more \(C\)-marks in \(F_5\); the original \(f_3=3\) and strict growth to \(f_5=5\) give equality. The class of \(\mathbf w\) modulo \(V\) has at least seven nonzero distinct clock components, by the true rank-nine marked space in the cited proof. Moreover \(\mathbf b\odot F_5\) is wholly inside the three-dimensional invariant reverse \(U\), whose numerical support has at most three clocks.

Every original \(\mathbf v\in V\) has physical support on at most the two numerical clocks of \(V\). The genuine products \(\mathbf v^{\odot2}\) and \(\mathbf v\odot\mathbf w\) are in \(F_6\) by (2) and the rooted-grade product law. They vanish off the clocks of \(V\). Their polynomial classes modulo \(V\), of degree at most three, vanish on at least five nonzero quotient clock components of \(\mathbf w\), and hence are zero. Thus \(V\) is closed under pointwise products, by polarization, and \(\mathbf v\odot\mathbf w\in V\) for every \(\mathbf v\in V\).

A real subalgebra of the coordinate algebra is spanned by indicators of disjoint nonempty physical blocks. To see this, identify nonzero coordinate functionals on the subalgebra that agree on all its elements. A generic element takes nonzero, pairwise distinct values on the resulting equivalence classes, and interpolation by polynomials with zero constant term gives their indicators. Here there are two blocks since \(\dim V=2\), and each block is clock homogeneous because \(C\) preserves the algebra. The products of those indicators with \(\mathbf w\) show that \(\mathbf w\) is constant on each block. Subtracting those two constants times their indicators, assume \(\mathbf w\) is zero on both blocks.

## 2. An exact scalar identity on the clean rows

In each block retain all physical reads except the earliest one, replacing the retained reads there by their difference from the earliest read. In coordinates outside the blocks keep the individual coordinate reads. Put the resulting list in physical order, call its map \(\Phi\), and define the section \(S\) by assigning zero to the two deleted coordinates and the reduced value to each retained coordinate. Then \(\ker\Phi=V\), \(\Phi S=I\), and \(T=\Phi A S\) is strictly lower triangular. Each difference read uses only its own coordinate and an earlier coordinate. The reduced clock is \(\mathbf x\), \(\boldsymbol\lambda=\Phi\mathbf1\), and \(\mathbf g=\Phi\mathbf w\). Clock homogeneity gives
\(\Phi P(\mathbf c)=\boldsymbol\lambda\odot P(\mathbf x)\)
for every polynomial \(P\). In particular \(\lambda_i=0\) on difference reads and \(\lambda_i=1\) outside the blocks.

Call a read clean if \(g_i=0\). The section correction
\(\Phi A(\mathbf v-S\Phi\mathbf v)\) lies in \(\Phi F_4\), since \(AV\subseteq F_4\). It vanishes on every clean row, just as all \(\Phi F_7\) columns do. The actual primitive defect for any polynomial \(R\) of degree at most six lies in \(F_7\). Likewise \(A(C^s\mathbf w)\in F_7\) for \(0\le s\le3\). Thus, at every clean row \(i\),
\[
\begin{aligned}
 \bigl(T(\boldsymbol\lambda\odot R(\mathbf x))\bigr)_i
     &=\lambda_i I_{0,x_i}(R),\\
 \bigl(T(\mathbf g\odot\mathbf x^{\odot s})\bigr)_i&=0
                                            &&(0\le s\le3).
\end{aligned}
\tag{3}
\]
These are true original identities in the causal quotient, not order assumptions on a new tableau.

The genuine square \(\mathbf w^{\odot2}\) belongs to \(F_6\). It is zero on the two blocks, so (2) gives \(g_i^2=g_i P(x_i)\) for one polynomial \(P\) of degree at most three. In particular \(P\ne0\), and whenever \(g_i\ne0\), this read is outside the blocks, with \(\lambda_i=1\) and \(g_i=P(x_i)\). In (3), take \(R(X)=P(X)X^s\), then subtract the second identity from the first. The result involves only earlier clean reads:
\[
       \sum_{\substack{j<i\\g_j=0}}
           T_{ij}\lambda_j P(x_j)x_j^s
           =\lambda_i I_{0,x_i}\bigl(P(X)X^s\bigr),
                   \qquad s=0,1,2,3.
\tag{4}
\]
This uses genuine pure advance and scalar primitive budgets through \(F_7\) only.

## 3. The first two distinct nonzero clean clocks contradict (4)

Ordinary scalar quadrature of order sixteen requires at least eight distinct clocks with some nonzero individual output weight. Otherwise the square of the hull of those clocks, of degree at most fourteen, would have zero quadrature but strictly positive integral. At most three of the clocks support \(U\). Every individual live site outside those three clocks is outside the two blocks (because the weighted block indicators are in \(U\)), has \(g_i=0\) (because \(\mathbf b\odot\mathbf w\in U\)), and has \(\lambda_i=1\). Thus there are at least two distinct nonzero clean clocks with \(\lambda_i\ne0\).

Take the first such clock \(a\) in reduced physical order. Every earlier clean input in (4) vanishes for \(s=1,2,3\). After scaling by \(X=aZ\), the resulting three moments uniquely make \(P(aZ)\) a nonzero scalar multiple of
\[
                    Z^3-\frac{12}{7}Z^2+\frac67 Z-\frac4{35}.
\tag{5}
\]
Indeed the three moments are against \(Z,Z^2,Z^3\) on \([0,1]\). Their kernel inside the cubics is one-dimensional by positivity of the weight-\(Z\) Gram matrix on quadratics. The polynomial in (5) directly has the three vanishing moments. This change of variable needs only \(a\ne0\), not \(a>0\).

At the first later clean clock \(b\notin\{0,a\}\) with \(\lambda_i\ne0\), every earlier nonzero clean scalar input has clock \(a\) or zero. Thus the masks \(X(X-a)\) and \(X^2(X-a)\), both allowed by (4), give two zero primitives ending at \(b\). Put \(z=b/a\). The two normalized primitives of (5) are
\[
 \frac{z^2(z-1)^2(5z-2)(7z-6)}{210},
 \qquad
 \frac{z^3(z-1)^2(30z^2-35z+8)}{210}.
\tag{6}
\]
The quadratic \(30z^2-35z+8\) is nonzero at \(2/5\) and \(6/7\), the only other roots of the first polynomial. Hence the only common roots are \(0,1\), both excluded. This contradiction proves the theorem.

The two primitive factorizations can be checked with the standard-library `replay.py`. This is a written structural exclusion, not a native Lean result or an unconditional stronger stage bound.
