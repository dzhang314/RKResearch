# Direct cardinal-integral construction of the standard Q/D tableaux

The construction below gives an exact algebraic realization of the standard family described by He and Huang, [arXiv:2605.16995v1, §§4.3–4.8](https://arxiv.org/html/2605.16995v1). We make the particular clock and weight choices seen in their public numerical tables explicit, replace their structured solves by cardinal integrals, and supply a direct rooted-tree proof. This is a reconstruction of a known family, not a new stage upper bound.

## 1. Stages, quadrature and interpolation

Let \(p=2n\ge4\), and set \(m\coloneqq n-1\). Take the \(n+1\) Gauss–Lobatto nodes on \([0,1]\), in increasing order, and write their internal nodes as \(x_1<\cdots<x_m\), with endpoints 0 and 1. The corresponding weight at \(x\) is denoted by \(w(x)\).

For any distinct interpolation nodes \(S\) and \(x\in S\), define the cardinal polynomial

\[
 \ell_x^S(t)\coloneqq\prod_{z\in S,\ z\ne x}\frac{t-z}{x-z}.
 \tag{1}
\]

The Gauss–Lobatto weights are the integrals of (1) for the full node set. They are algebraic and strictly positive. For completeness, the Lobatto node polynomial is proportional to \(t(t-1)L_n'(2t-1)\), where \(L_n\) is the Legendre polynomial. It is orthogonal on \([0,1]\) to degrees at most \(n-2\), by integration by parts and orthogonality of \(L_n\). Polynomial division by the node polynomial therefore proves exact quadrature through degree \(2n-1\). Positivity at an internal node follows by integrating its squared cardinal polynomial divided by \(t(1-t)\); at either endpoint use the square divided by the factor vanishing at the other endpoint. These polynomials have degree at most \(2n-1\), vanish at the other quadrature nodes, and have positive integral. The simple internal roots exist by the usual orthogonal-polynomial zero theorem and Rolle's theorem.

Use the following stage groups in chronological order.

- Initial stage: clock 0, weight \(w(0)\).
- Early groups \(U_j\), \(1\le j<m\), in increasing \(j\), with \(j\) stages at clocks \(x_1,\ldots,x_j\), all weight zero.
- A ghost group \(G=(g_1,\ldots,g_m)\) at the reversed internal clocks \(\xi_i=x_{m+1-i}\).
- Late groups \(V_j=(v_{j,1},\ldots,v_{j,j})\), \(m\ge j\ge1\), in decreasing \(j\), with clocks \(\xi_1,\ldots,\xi_j\).
- Final stage \(s\) at clock 1, weight \(w(1)\).

The nonzero weights at internal nodes are shared equally:

\[
 b_{g_i}=b_{v_{j,i}}\coloneqq\frac{w(\xi_i)}{m-i+2},
 \qquad i\le j\le m.
 \tag{2}
\]

The resulting stage count is \(2+m+m^2=(p^2-2p+8)/4\); the output integrates every clock moment through degree \(p-1\) exactly. Within each interpolation set used below the nodes are distinct, even though different stage groups reuse the same clocks.

We abbreviate the cardinal polynomial for stage \(i\) within a set of stages \(J\) by \(\ell_i^J\): its interpolation nodes are \(\{c_j:j\in J\}\). Set \(U_0=V_0=\varnothing\).

## 2. Explicit coefficient formulas

Start with \(A=0\). First fill the late-to-late coefficients, then the early columns. All coefficients below are rational functions of the distinct algebraic clocks and nonzero quadrature weights.

For each column \(j=v_{h,k}\in V_h\), its incoming late rows are \(J=V_{h-1}\cup\{s\}\). Set

\[
 a_{ij}\coloneqq
   \frac{b_j}{b_i}\int_{c_j}^1\ell_i^J(t)\,dt
 \quad (i\in J),\qquad
 a_{i g_k}\coloneqq -a_{ij}\quad(i\in V_{h-1}).
 \tag{3}
\]

These latter pairs cancel within a single clock cluster. For a ghost column \(g_k\), use \(J=V_m\cup\{s\}\) and set

\[
 \begin{aligned}
 a_{i g_k}&\coloneqq
   \frac{w(\xi_k)}{b_i}\int_{\xi_k}^1\ell_i^J(t)\,dt
   &&(i\in V_m),\\
 a_{s g_k}&\coloneqq
   \frac{w(\xi_k)}{b_s}\int_{\xi_k}^1\ell_s^J(t)\,dt
      -\sum_{h=k}^m a_{s v_{h,k}} .
 \end{aligned}
 \tag{4}
\]

Now for each early row \(i\in U_j\), use columns \(J=\{1\}\cup U_{j-1}\):

\[
                 a_{ik}\coloneqq\int_0^{c_i}\ell_k^J(t)\,dt
                  \quad(k\in J).
 \tag{5}
\]

For every remaining row \(i\) (ghost, late, or final), use columns \(J=\{1\}\cup U_{m-1}\). Fill them by

\[
 a_{ik}\coloneqq
       \int_0^{c_i}\ell_k^J(t)\,dt
        -\sum_{\substack{j<i\\j\text{ ghost or late}}}
              a_{ij}\ell_k^J(c_j)
     \quad(k\in J).
 \tag{6}
\]

The unspecified coefficients stay zero. No coupled linear or nonlinear solve for \(A\) is now necessary. The formulas reduce to integrations of explicit degree-\(m\) or lower polynomials and account for all the actual zero/nonzero blocks in the reconstructed standard tables.

## 3. Forward and backward defects

We prove the order conditions from the construction, with the aim of treating arbitrary rooted trees without enumerating the high-order catalogue. The intermediate goals are to control the stages on which forward defects can live and to show that backward defects annihilate sufficiently small trees.

Let \(C=\operatorname{diag}(\mathbf c)\). Define the nested column and row spaces

\[
 \begin{aligned}
 Q_k&\coloneqq
    \operatorname{span}\{\mathbf e_i:i\in U_j,\ j<k\}
       &&(1\le k\le m),\\
 D_k&\coloneqq
    \operatorname{span}\{(\mathbf e_{v_{j,i}}-\mathbf e_{g_i})^T:
                              i\le j<k\}
       &&(1\le k\le m+1).
 \end{aligned}
 \tag{7}
\]

Every \(Q_k\) is supported on early zero-weight stages. Every \(D_k\) is supported on disjoint late stages and has zero sum on each repeated-clock cluster; it therefore annihilates every clock power and every vector supported on the early stages. Both spaces are invariant under coordinatewise multiplication by clock powers.

**Forward identities.** Equations (5) and (6) integrate the first \(j\) clock moments on each row of \(U_j\) and the first \(m\) on all non-early rows. They also give the inclusions

\[
 A\mathbf c^{\odot(k-1)}-\frac{\mathbf c^{\odot k}}k\in Q_k,
 \qquad A Q_k\subseteq Q_{k+1},
 \tag{8}
\]

with the respective ranges \(1\le k\le m\) and \(1\le k<m\). In particular the row sums are precisely \(\mathbf c\).

**Backward identities.** Define the row

\[
 \mathbf d_{k-1}^T\coloneqq
     \mathbf b^T\! C^{k-1}A-\frac{\mathbf b^T\! (I-C^k)}k .
 \tag{9}
\]

We claim that \(\mathbf d_{k-1}^T\in D_k\) for \(1\le k\le m+1\). To see this, equation (3) gives the exact backward moments on a column from \(V_j\) whenever \(k\le j\), so those components of (9) vanish. Equation (4) gives zero sum of (9) over each entire repeated-clock cluster: the pairs in (3) cancel in that sum, and (4) integrates the required moments exactly on \(V_m\cup\{s\}\). The final-stage component vanishes by triangularity and \(c_s=1\). Thus the late restriction of (9) belongs to the span in (7).

Only the initial-stage column and columns of \(U_{m-1}\) can have any remaining early component of (9), because all other output-weighted rows have zero entries there. For \(0\le j<m\), (8) and the quadrature moments give

\[
 \mathbf d_{k-1}^T\!\mathbf c^{\odot j}
   =\frac1{(j+1)(j+k+1)}
     -\frac1k\left(\frac1{j+1}-\frac1{j+k+1}\right)
   =0.
\]

The late components already annihilate these clock powers. The \(m\) possible early coordinates have distinct clocks, so the \(m\) homogeneous Vandermonde equations force each to be zero. This proves the claim, including \(\mathbf d_0=0\).

Finally,

\[
                         D_k A\subseteq D_{k+1}\quad(1\le k\le m).
 \tag{10}
\]

Indeed take a generator from a group \(V_j\), \(j<k\). Its row differs from the corresponding ghost row in the late block by paired opposite coefficients on \(V_{j+1}\) and \(G\), by (3). These are generators of \(D_{k+1}\). The early entries of the two rows are identical by (6): the target clock is the same and the paired late differences annihilate every cardinal polynomial. This proves (10).

## 4. Proof of order \(p\)

First, for every rooted tree \(t\) of order at most \(m\), the extension stage vector satisfies

\[
             A\boldsymbol\Phi_t(A)-\frac{\mathbf c^{\odot|t|}}{t!}
                         \in Q_{|t|}.
 \tag{11}
\]

Induct on the order of \(t\). The leaf case is the row-sum identity. For a larger tree, its weight vector is the product of the extension vectors of its children. By induction, the product is a pure clock power divided by the product of the child factorials, plus a vector supported on \(Q_{|t|-1}\). Apply \(A\) and use both parts of (8). The factor \(1/|t|\) in (8) supplies the root factor of \(t!\), proving (11).

Next, every row \(\mathbf d^T\) in \(D_k\) annihilates every Butcher weight vector of order at most \(p-k\):

\[
              \mathbf d^T\boldsymbol\Phi_t(A)=0
              \qquad(\mathbf d^T\in D_k,\ |t|+k\le p).
 \tag{12}
\]

If all children have order at most \(m\), expand their extensions by (11). The remainder is supported on early stages and the pure clock term has zero pairing with \(D_k\). Otherwise there is exactly one child \(u\) of order greater than \(m\): two such children would already have total order at least \(2m+2=p\), before adding the root. The small-child remainder again vanishes in the pairing. If their total order is \(a\), the remaining pairing is proportional to \(\mathbf d^T\! C^a A\boldsymbol\Phi_u(A)\). In this case \(k<m+1\), since \(|t|\ge m+2\) and \(|t|+k\le p\). The row lies in \(D_{k+1}\) by clock invariance and (10), and \(|u|+k+1\le p\). Induction on the size of the tree finishes the proof of (12).

We can now check an arbitrary tree \(t\) of order at most \(p\). When all children have order at most \(m\), (11), the zero weights on early stages, and the quadrature moments give the required elementary weight. If there is a unique larger child \(u\), write the small children as \(t_1,\ldots,t_r\), with \(a=\sum_i|t_i|\). Then (9), (11) and (12) give

\[
 \mathbf b^T\boldsymbol\Phi_t(A)
 =\frac{1}{(a+1)\prod_i t_i!}\,
     \mathbf b^T\! (I-C^{a+1})\boldsymbol\Phi_u(A).
 \tag{13}
\]

Here \(a+1\le m+1\) and \(|u|+a+1=|t|\le p\), so the defect in (9) is precisely in the range annihilated by (12).

The first term on the right is a smaller tree \(u\). The second is the tree obtained as the rooted sum of \(u\) with \(a+1\) copies of \([\bullet]\); denote it by \(\widetilde u\). Its total order is \(|t|\), but its largest root child has order strictly smaller than \(|u|\). Thus induction first on total order and then on the largest root-child order evaluates both terms. Since \(\widetilde u!=|t|u!/|u|\), equation (13) becomes

\[
 \frac{1}{(a+1)\prod_i t_i!}
     \left(\frac1{u!}-\frac{|u|}{|t|u!}\right)
       =\frac1{|t|u!\prod_i t_i!}
       =\frac1{t!}.
\]

This proves order at least \(p\), independently of any dimension equality for the generated defect spaces.

Each listed row uses only strictly earlier stage groups. There are exactly \(p\) groups including the initial and final singleton stages, so \(A^p=0\). The order-\(p+1\) chain weight is zero; hence the classical order is exactly \(p\) and the stability polynomial is the truncated exponential

\[
                         R(z)=\sum_{j=0}^p\frac{z^j}{j!}.
\]

This last fact is a property of this standard sparse realization, not a necessary condition for Q/D constructions in general.

The construction gives exact real algebraic coefficients at every even order. The executable fixture here directly reconstructs orders 4–12 in rational or iterated-quadratic algebra coordinates and independently verifies their full classical order. Neither this proof nor the finite audit improves the existing real existence bounds; no new Lean formalization is claimed.
