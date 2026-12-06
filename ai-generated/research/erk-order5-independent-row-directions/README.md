# Five independent nonlinear row directions through order five

Status: mathematical proof and exact polynomial/dual-number replay, independently peer audited. This extends the order-four row-sum sensitivity characterization. It uses bounded **absolute** chain monomial factors, unlike that earlier order-four theorem which required only signed chain bounds. The result concerns uniformly bounded relative coefficient derivatives, not prediction of realized truncation or arithmetic errors.

## 1. The five additional quantities

For an explicit tableau let
\[
 \begin{split}
 L&\coloneqq |A|\mathbf1,\qquad
 Q_j\coloneqq |\mathbf b|^\top |A|^j\mathbf1,\\
 \mathbf d&\coloneqq A\mathbf c,\qquad
 \mathbf g\coloneqq A\mathbf c^{\odot2},\qquad
 \mathbf e\coloneqq A^2\mathbf c,\qquad
 \boldsymbol\ell^\top\coloneqq\mathbf b^\top\! A .
 \end{split}
\tag{1}
\]
Absolute values are entrywise. Thus \(Q_j\) is the absolute chain factor of grade \(j+1\) divided by \((j+1)!\). Let \(B\ge\max_i|c_i|\). Define the following five nonnegative quantities:
\[
 \begin{split}
 U&\coloneqq\sum_i|b_i|L_i|d_i|,\\
 G&\coloneqq\sum_i|b_i|L_i|g_i|,\\
 E&\coloneqq\sum_i|b_i|L_i|e_i|,\\
 J&\coloneqq\sum_i|\ell_i|L_i|d_i|,\\
 T&\coloneqq\sum_i L_i
           |(\mathbf b^\top\operatorname{diag}(\mathbf d)A)_i|.
 \end{split}
\tag{2}
\]

**Theorem.** In any family of explicit RK tableaux with \(B,Q_0,\ldots,Q_4\) uniformly bounded, all actual relative coefficient condition numbers of trees through grade five are uniformly bounded if and only if \(U,G,E,J,T\) are uniformly bounded. This holds for arbitrary stage counts and without assuming the order equations.

Moreover none of the five bounds in (2) follows from the other four, even at bounded abscissae and fixed stability polynomial. More precisely, for any fixed explicit base tableau and any finite grade \(K\ge6\), each of the five quantities can be made to diverge in a separate family with a fixed finite number of stages, while the others remain bounded, the new abscissae are fixed in \([0,1]\), all absolute chain factors converge to those of the base, and every elementary weight through grade \(K\) agrees exactly with the base.

In particular the independence examples can be applied to an exact order-five base tableau and preserve exact order five, the principal error coefficients, and any larger prescribed finite prefix of elementary weights. This establishes irredundance of the five bounds in (2), not a claim that five separate real numbers are necessary for every possible scorecard.

## 2. Why these are the nonlinear directions

For an elementary weight \(w_t=\mathbf b^\top\Phi_t(A)\), define
\[
 \kappa_t\coloneqq
 t!\left(\sum_i|b_i\partial_{b_i}w_t|
               +\sum_{i>j}|a_{ij}\partial_{a_{ij}}w_t|\right).
\tag{3}
\]
All derivatives are of the signed polynomials, evaluated before taking absolute values. A chain of grade \(n\) has \(\kappa_t\le n\,n!Q_{n-1}\), from its path monomials and homogeneity.

At grade four the only nonlinear weight whose derivative can become unbounded under the stated chain and clock bounds is \(\mathbf b^\top C A\mathbf c\). The previous row-sum theorem gives
\[
            \left|\frac{\kappa_t}{8}-U\right|
                            \le 2B^2 Q_1+B Q_2 .
\tag{4}
\]
Indeed the row-sum-mediated component is
\(\sum_i L_i|b_i d_i+(\mathbf b^\top C A)_i|\).
Its difference from \(U\) is bounded by \(B Q_2\), and the output and direct stage contributions are each bounded by \(B^2Q_1\).

At grade five there are four new potentially unbounded deviations. The following table gives each elementary weight, the quantity from (2) it isolates, and a bound on the difference between that quantity and \(\kappa_t/t!\).

| Elementary weight | \(t!\) | Isolated quantity | Bound on difference |
|---|---:|---:|---:|
| \(\mathbf b^\top C A\mathbf c^{\odot2}\) | 15 | \(G\) | \(2B^3Q_1+2B^2Q_2\) |
| \(\mathbf b^\top C A^2\mathbf c\) | 30 | \(E\) | \(3B^2Q_2+B Q_3\) |
| \(\mathbf b^\top A C A\mathbf c\) | 40 | \(J\) | \(3B^2Q_2+B Q_3\) |
| \(\mathbf b^\top\mathbf d^{\odot2}\) | 20 | \(2T\) | \(3B U\) |

All four relations come directly from differentiating the weights. In the first row, the relative stage derivative is
\[
 a_{ij}\big[b_i g_i+b_i c_i c_j^2+
                            2c_i(\mathbf b^\top C A)_i\big].
\]
The first summand gives \(G\) when summed in absolute value. The last has absolute sum at most \(2B^2Q_2\); the middle and the output derivative contribute at most \(B^3 Q_1\) each.

The second and third relative stage derivatives are respectively
\[
 \begin{split}
 a_{ij}\big[b_i e_i+b_i c_i d_j+
       (\mathbf b^\top C A)_i c_j+
                           (\mathbf b^\top C A^2)_i\big],\\
 a_{ij}\big[\ell_i d_i+b_i c_j d_j+
           \ell_i c_i c_j+(\boldsymbol\ell^\top C A)_i\big].
 \end{split}
\tag{5}
\]
The first summands isolate \(E,J\). In each case the two middle terms and the output derivatives are bounded by \(B^2Q_2\) each; the last term is bounded by \(B Q_3\). These bounds follow by replacing factors of \(A,\mathbf b\) by absolute values and using \(|\mathbf c|\le B\mathbf1\).

For the fourth row of the table, the stage derivative is
\[
          2a_{ij}\big[b_i d_i c_j+
            (\mathbf b^\top\operatorname{diag}(\mathbf d)A)_i\big].
\tag{6}
\]
Its last term isolates \(2T\). The first is bounded by \(2B U\) and the output derivative by \(B U\), because \(|d_i|\le B L_i\).

In each row, the stated difference bound follows by taking absolute values of the isolated term and applying the triangle inequality and its reverse to the remaining terms.

For completeness, the other four nonchain weights at grade five are bounded under the same hypotheses once \(U\) is bounded. Three of them have the single-path form \(\mathbf b^\top A^k\mathbf c^{\odot r}\): for such a weight,
\[
       \frac{\kappa_t}{t!}
             \le (k+1)B^r Q_k+r B^{r-1}Q_{k+1}.
\tag{7}
\]
The \(k+1\) terms come from the output and the \(k\) explicit matrix occurrences. Differentiating the abscissa power at the end adds one path edge, giving the last term. This also treats all the other nonchain weights through grade four.

The remaining weight \(\mathbf b^\top C^2 A\mathbf c\) has row-sum derivative
\(2b_i c_i d_i+(\mathbf b^\top C^2 A)_i\); its direct and output contributions are each bounded by \(B^3Q_1\). Thus
\[
                 \frac{\kappa_t}{10}
                       \le 2B U+2B^3Q_1+B^2Q_2 .
\tag{8}
\]
Equations (7)–(8) and the chain bound finish all nine trees of grade five. In the reverse direction, (4) first bounds \(U\); the four difference inequalities in the table then bound \(G,E,J,T\). This proves the boundedness equivalence.

All five quantities in (2) are nonincreasing under the canonical quotient by identical Butcher weight-vector profiles. The vectors \(\mathbf c,\mathbf d,\mathbf g,\mathbf e\) are constant on classes. Quotient row sums satisfy \(\bar L_G\le L_i\) for each \(i\) in a class \(G\); the output weight and the backward rows \(\mathbf b^\top A,\mathbf b^\top\operatorname{diag}(\mathbf d)A\) aggregate by summation over each class. The triangle inequality proves the claim for each of (2). Pruning stages with no active path to a nonzero output weight leaves the quantities unchanged. This is the same aggregation principle as for the previous row-sum component.

## 3. Construct exact independence examples

Use the first stage of the base tableau as an origin, denoted \(O\). All its nonleaf weight vectors are zero there. We leave the base tableau unchanged. The additional stages depend only on each other and the origin; the origin has \(L_O=0\).

For example, a new stage with one coefficient \(x\) pointing to \(O\) has \(c=x\) and \(d=g=e=0\). All constants used as clocks below are distinct numbers in \((0,1)\), except where equality is specified. They may be chosen differently from the finite set of base clocks.

### A common cancellation mechanism

For all five constructions, \(K+1\) copies of a small additional pattern use \(X=(j+1)M\) in copy \(j\), where \(j=0,\ldots,K\) and \(M>0\). The copies may share fixed predecessor stages, but only their terminal stage has a nonzero output weight. Give that terminal stage weight
\[
              \epsilon\,(-1)^j\binom Kj ,
\tag{9}
\]
with \(\epsilon=M^{-3/2}\) for the first four patterns and \(\epsilon=M^{-5/2}\) for the fifth. Every row coefficient in a pattern is affine in \(X\). Consequently the terminal-stage value of the weight vector of a tree of grade \(n\) is a polynomial in \(X\) of degree at most \(n-1\). The finite difference (9) cancels the contributions of all copies through grade \(K\), exactly.

Each pattern below has depth at most three, so its terminal-stage weights for chains of more than four vertices vanish. All chains are therefore preserved exactly. In the first four patterns a path has at most one growing edge of size \(O(M)\); in the fifth at most two. Hence the added absolute chain factors are \(O(\epsilon M)\) or \(O(\epsilon M^2)\), respectively, and tend to zero. The base and added contributions to (2) are disjoint, except for the origin whose \(L_O\) is zero, so they add without interference.

The patterns are as follows.

### Only \(U\), or only \(G\), diverges

Share two fixed one-edge predecessor stages \(P,Q\) with clocks \(x,y\), in addition to \(O\). Let \(v=(v_O,v_P,v_Q)\). For the \(U\) construction choose
\[
 v^\top\mathbf1=0,\quad v^\top(0,x,y)^\top=1,\quad
                             v^\top(0,x^2,y^2)^\top=0;
\]
for the \(G\) construction choose the last two right-hand sides to be \(0,1\), respectively. The three-node Vandermonde matrix is invertible, and all three entries of either \(v\) are nonzero.

In each copy the terminal row has coefficients \(a(1,0,0)+Xv\) into \(O,P,Q\), with \(a\) its fixed clock. Its absolute row sum \(L\) is \(\Theta(M)\). In the \(U\) case \(d=X,g=e=0\); in the \(G\) case \(g=X,d=e=0\). Thus the indicated quantity is \(\Theta(\epsilon M^2)=\Theta(M^{1/2})\), while the other forward quantities are zero. Every possible predecessor in \(J\) has \(d=0\). In the \(G\) case \(T=0\) because the terminal \(d\)'s vanish. In the \(U\) case the backward row in \(T\) vanishes on the shared predecessors by (9), since each contributed \(d\) times row coefficient is a polynomial of degree at most two in \(X\). This gives separate \(U\)-only and \(G\)-only divergence.

### Only \(E\) diverges

Share one stage \(P\) of clock \(x\) pointing to \(O\) and another stage \(Q\) with the same clock \(x\), pointing to \(P\) with coefficient \(x\). They have \(d_P=0,d_Q=x^2\). In each copy use the terminal row with coefficients \(a,-X,X\) into \(O,P,Q\). The terminal clock is \(a\), with \(L=a+2X\), \(d=g=0\), and \(e=x^2 X\). Therefore \(E=\Theta(\epsilon M^2)\); \(U,G,T\) vanish on the added stages. The backward row \(\boldsymbol\ell^\top\) on the shared predecessors cancels by (9), so \(J=0\) as well.

### Only \(J\) diverges

Share a stage \(P\) of clock \(x\) pointing to \(O\). In each copy make a zero-output stage \(H\) with coefficients \(a-X,X\) into \(O,P\), and then a terminal stage pointing to that copy's \(H\) with coefficient \(u\). The clocks of \(H\) and the terminal stage are \(a,u\). At \(H\), \(L=\Theta(M)\), \(d=xX\); its backward coefficient \(\ell_H\) is precisely \(u\) times the terminal output weight. Thus \(J=\Theta(\epsilon M^2)\).

Only the terminal stage contributes to \(U,G,E\). There \(L=u\), \(d=u a\), \(g=u a^2\), and \(e=u xX\), giving contributions \(O(\epsilon),O(\epsilon),O(\epsilon M)\), respectively. The backward row for \(T\) has its only new nonzero component relevant to \(L\) at \(H\): its size is \(O(\epsilon)\) because the terminal \(d\) and its edge to \(H\) are fixed. Hence \(T=O(\epsilon M)\). All four quantities other than \(J\) remain bounded.

### Only \(T\) diverges

Share the stages \(P,Q\) of clocks \(x,y\) as in the \(G\) construction, and a further one-edge predecessor \(R\) of clock \(z\ne a\). In each copy let the zero-output stage \(H\) use the \(G\)-pattern row \(a(1,0,0)+Xv\) into \(O,P,Q\). Then \(c_H=a\), \(L_H=\Theta(M)\), \(d_H=0\), \(g_H=X\). The terminal row has coefficients \(X,u-X\) into its own \(H\) and the shared \(R\). Its clock is \(u\), and
\[
 L=\Theta(M),\qquad d=uz+X(a-z),\qquad
             g=uz^2+X(a^2-z^2),\qquad e=0 .
\tag{10}
\]
Since \(a\ne z\), the terminal \(d\) grows linearly in \(M\).

Only this terminal stage has nonzero output weight. Thus \(U,G=O(\epsilon M^2)\), \(E=0\); \(J=0\) because the terminal predecessors \(H,R\) both have \(d=0\). But the backward component of \(T\) at \(H\) is the terminal output weight times its \(d\) times its edge \(X\) to \(H\). This component cannot cancel with other copies because each has its own \(H\). Multiplying by \(L_H=\Theta(M)\) gives
\[
                            T=\Theta(\epsilon M^3).
\tag{11}
\]
With \(\epsilon=M^{-5/2}\), it diverges as \(M^{1/2}\), while \(U,G=O(M^{-1/2})\). This proves the last independence assertion.

In every case the number of stages is fixed for the given \(K\). The parameter can be restricted to \(M=m^2\) so that the added tableau and weights are rational whenever the clocks are rational. Every added stage lies on an active path to its copy's terminal output, and the vectors \(c,d,g,e\) distinguish every new profile (the two same-clock predecessors of the \(E\) construction differ in \(d\)). If the base is a minimal full-series realization, then these choices keep all profiles distinct and all stages live for sufficiently large \(M\). The coordinate-indicator and active-path stump argument therefore proves full-series minimality, as in the earlier finite-prefix theorem. No independence example relies on redundant stages.

## 4. Exact replay and interpretation

The companion script verifies the grade-four and grade-five bounds on 35 rational tableaux, using independent dual-number computation of every relative derivative contributing to the selected weights. It verifies 3,850 such derivative terms.

It also constructs all five patterns with \(K=6,9\), verifies every prefix cancellation as a rational-polynomial identity in \(m\) (2,615 tree identities total), checks that every absolute chain contribution tends to zero, and verifies the exact asymptotic degree of all five quantities. In each example precisely the designated quantity grows linearly in \(m=\sqrt M\); the other four are bounded. The stage-profile and active-path checks are separate. There is no statistical fit or ODE sampling.

The result explains why a single linear/path score can fail to detect nonlinear coefficient sensitivity even at orders four and five, and gives a compact matrix-vector characterization of the missing directions under bounded absolute chain factors. It does **not** establish which directions dominate practical roundoff distributions or the truncation errors of physically well-conditioned methods. That remains a separate experimental question.
