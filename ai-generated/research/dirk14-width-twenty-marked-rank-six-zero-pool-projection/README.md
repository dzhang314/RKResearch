# A short projection proof of the width-20 marked rank-six zero-pool exclusion

**Scoped theorem.** A real ordinary lower triangular 20-stage method of order 14 with \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19\) cannot have every numerical pool of the true generator \(q\in\operatorname{Ann}E_{11}\setminus\{0\}\) zero. This proves the **entire** zero-pool branch of that rank tuple, for both grade-seven pure allocations and with or without \(C(2)\). It does not assume a fixed quadrature mesh, a bound on individual clean rows, or any of the earlier dirty-triple chronologies. Live numerical \(q\)-pools and all other rank tuples remain separate.

Use actual grade \(j=\) rooted-tree order minus one, the ordinary and pure spaces \(E_j,F_j\), and the scalar clock \(c_i\) of the original row. The [terminal-one flag](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md#3-a-genuine-quadratic-adjoint-generator-when-e_715-but-e_11-is-nonfull) gives the terminal mark and \(M_j^0=q\mathcal P_{j-2}(1-c)\) for \(2\le j\le7\) on an order-preserving representative with \(D_1=D_2=0,\ A\mathbf e_s=0\). Its low data through grade twelve agree with the original. Here \(M_j=\operatorname{Ann}E_{13-j}\), and \(M_j^0\) consists of its terminal-zero covectors. For \(j\le6\) as used below \(M_j=M_j^0\). Also \(F_6\) is actually terminal-zero. In particular no new rank flag is being assumed in this proof.

## 1. Causal projection over zero pools needs three independent errors

Use reversed physical order, the actual reversed transpose \(N\), the reflected clock matrix \(Y=\operatorname{diag}(1-c)\) in that order, and \(v\) the reversed ordinary weights. Symbols \(q,M_j^0\) also use this simultaneous reversal. In this coordinate order \(N\) is lower triangular. Let \(n\) be the number of actual numerical clocks where any \(q\)-entry is nonzero. Assume that at every such clock its pooled \(q\) is zero. For each such clock \(\xi\), let \(q_\xi\) be the physical restriction of \(q\) to that clock, with zero elsewhere, and let \(p_\xi\) be its first nonzero coordinate in the reversed order. Define the projection onto \(W=\operatorname{span}\{q_\xi\}\) by
\[
                       Pz\coloneqq\sum_\xi
                                  \frac{z_{p_\xi}}{q_{p_\xi}}q_\xi .
\]
It is lower triangular in the actual reversed order, because the nonzero pivot is the first nonzero coordinate of its block vector. It commutes with the numerical clock. Let \(\pi z\) retain the nonpivot coordinates of \((I-P)z\) in their true order, and let \(E\) insert zeros at the removed pivots. Then \(E\pi=I-P,\ \pi E=I\), \(\pi Y=Y'\pi\) for the retained clock \(Y'\), and \(N'=\pi N E\) is lower triangular in the retained order. Summation kills \(W\) by the zero pools. Since \(E\) inserts zeros, the retained coordinate sum satisfies \(\Sigma'\pi z=\Sigma z\), so \(\beta\coloneqq\pi v\) has all the actual reflected scalar moments.

For every polynomial \(f\) of degree at most six, write \(Jf(x)=\int_0^x f(t)\,dt\). The genuine scalar discrepancy \(N(v\odot f(Y))-v\odot Jf(Y)\) is in \(M_7^0=q\mathcal P_5(Y)\subset W\): for monomials these are the true reflected defects, and the last terminal column was made exactly zero. Thus the precise replacement identity is
\[
 \begin{split}
           N'(\beta\odot f(Y'))-\beta\odot Jf(Y')
             &=
              \pi\!\big(N(v\odot f(Y))-v\odot Jf(Y)\big)
                 -\pi N P(v\odot f(Y))\\
             &=-\pi N P(v\odot f(Y))\ \in\ \pi NW .
 \end{split}
\]
Here \(P\) is a linear projection only, and \(N',\beta\) are not asserted to be a smaller RK tableau. The genuine advance \(N M_6^0\subset M_7^0\) gives \(N(q\mathcal P_4)\subset W\). The \(q\)-polynomial subspace of degree at most four has dimension five (the paid true flag has at least six supporting clocks). Therefore
\[
                               \dim\pi NW\le n-5.
\]

Take the first three distinct nonzero retained clocks \(a_1,a_2,a_3\) at actual \(\beta\)-nonzero coordinates. Such clocks exist: otherwise the square of \(x\) times the hull of the at most two such nonzero clocks would contradict the exact positive scalar integral. For
\[
             f(x)=x\prod_{j=1}^3(x-a_j)T(x),\qquad \deg T\le2,
\]
the entire retained scalar input \(\beta\odot f(Y')\) is zero through the third such debut. The lower triangular \(N'\) is therefore also zero there. The previous identity says the three selected coordinates of \(\pi NW\) attain the three values \(-\beta_i Jf(a_j)\). These values have rank three: in their joint kernel \(Jf\) has double roots at \(0,a_1,a_2,a_3\), impossible in degree at most seven unless zero, and then \(T=0\). Each selected \(\beta_i\) is nonzero by construction. It follows \(n-5\ge3\), i.e. **\(n\ge8\)**. This excludes the exactly-seven support case without further physical split or a mesh norm.

## 2. The actual ghost count excludes eight and nine labels, without C(2)

Every dirty label occupies at least two \(q\)-active physical rows because its pool is zero, and \(q_s=0\). Thus among nineteen nonterminal rows \(n\le9\). Also at least seven distinct nonterminal numerical labels have nonzero ordinary \(b\)-pool: if at most six did, let \(V\) be their monic hull and test \((1-c)V(c)^2\), of degree at most thirteen. Its weighted sum would be zero while its scalar integral is positive. The terminal contributes nothing to that test.

For \(k=3,4,5\) and any \(f\in F_k\), the actual product and order pairings give
\[
          q\odot f=qR_k(1-c),\qquad
          \mathbf b\odot f=qS_{k-2}(1-c),
                   \quad \deg R_k\le k,\quad \deg S_{k-2}\le k-2.
\]
Indeed \(q\) annihilates \(F_k E_{11-k}\subset E_{11}\), and \(qf\) is terminal-zero, giving the genuine \(M_{k+2}^0\) in the first identity. The true ordinary pairing of \(F_k\) with \(E_{13-k}\) gives \(M_k\) in the second. Thus \(f\) is constant with value \(R_k(1-x)\) on the dirty coordinates at clock \(x\), and is zero where \(b_i\ne0,q_i=0\). Since \(\mathbf b\odot f\) pools to zero at each numerical clock, \(R_k\) vanishes at every label with nonzero \(b\)-mass on the actual dirty coordinates. If at least \(k+1\) contributing labels retain such mass, \(R_k=0\), so \(F_k\) is supported entirely on the literal joint-zero axes \(b_i=q_i=0\), none at the terminal.

* If \(n=9\), at most one nonterminal raw coordinate is not dirty. At least six of the seven contributing nonterminal labels retain nonzero \(b\)-mass on dirty rows. The \(k=5\) test forces \(F_5\) to have dimension at most one, contradicting its paid dimension at least three.
* If \(n=8\), at most three nonterminal raw coordinates are not dirty. At least four contributing labels retain mass on dirty rows. First \(k=3\) makes all \(F_3\) jointly silent, hence there is at least one literal ghost axis, since \(f_3\ge1\). This leaves at most two \(\mathbf b\)-live clean coordinates, giving at least five dirty contributing labels. Next \(k=4\) pays at least two literal ghost axes as \(f_4\ge2\). There is then at most one \(\mathbf b\)-live clean coordinate, giving the six-label \(k=5\) test. Thus \(F_5\) is exactly the literal at-most-three-axis joint-zero coordinate space (its dimension is at least three), and \(f_4=2\) by strict pure growth.

In the last case take the first two distinct nonzero actual clocks \(a,t\) outside those three literal masks; these exist by scalar quadrature. For \(p=x(x-a)(x-t)T\), \(\deg T\le1\), put \(p(c)\) just on the mask coordinates, a true vector in \(F_5\). It agrees with \(p(c)\) throughout the physical prefix through the second debut. The actual grade-five primitive discrepancy is in \(F_5\), so the two unmasked \(A\)-reads equal \(Jp(a),Jp(t)\). This is a rank-two pair by three distinct double roots in degree at most five. But \(AF_4\subset F_5\) makes those two reads on \(F_5\) kill its two-dimensional \(F_4\), so their rank is at most one. This final contradiction exhausts the zero-pool branch.

The proof first excludes the exactly-seven-label alternative by the causal projection, then excludes both eight and nine by the short original row count. Thus it **supersedes the full marked rank-case zero-pool proof**, not just its difficult final triple, while using the same actual terminal adjoint flag. The explicit meshes and clean-row norm certificates remain independently valid refinements for their hypotheses but are not dependencies of this compact join.

## Replay

The checks independently reproduce the literal causal projection on exact repeated-clock controls and the two detector determinants and physical row counts. The causal rank proof for arbitrary real clocks is the argument above, not a finite enumeration of possible real tableaux or a new native Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
