# A proper live offseed column needs at least seven later ordinary clocks

Consider an original real strictly explicit 26-stage ordinary order-sixteen Runge–Kutta tableau with \(f_8=10\), zero first reverse seed, \(\dim L_6=6\), eight quadratic seed labels on sixteen physical sites, and \(f_7=8\). In this remaining paired chart, every individually live proper offseed row (clock strictly between \(0\) and \(1\)) must have at least seven distinct ordinary living clocks represented at later physical stages. In particular at least six seed fibres are ordinary pooled-living. If exactly six are pooled-living, each one must still have a physical member after the last proper live offseed row.

There is no literal-terminal-axis assumption.

Use the [paired-grid result](../erk16-width26-f8-ten-zero-first-rank-six-eight-paired-grid/README.md): the nine ordinary living sources are exactly the nine Lobatto nodes, the literal origin belongs to the clock-zero source, the literal terminal is live at clock one, and at \(f_7=8\) all ordinary pooled-dead seed pairs are individually silent. A living source is either a pooled-living seed pair or one physically live offseed row. Choose a proper offseed row \(i\) with \(b_i\ne0\), clock \(a\), and let \(S\) consist of the distinct ordinary living clocks with at least one individually live physical representative later than \(i\), including the actual terminal clock \(1\). No other individually live offseed row shares the clock \(a\), and no living seed fibre has that same clock, by uniqueness of the nine sources. Thus \(a\notin S\).

The original reflected scalar discrepancy rows \(\mathbf r_j=(j+1)A^\mathsf T(Y^j\mathbf b)-Y^{j+1}\mathbf b\), for \(Y=I-C\) and \(0\le j\le6\), belong to \(L_6=D_6\), supported on the actual seed. On the offseed column \(i\) they are zero. Changing from reflected monomials to ordinary polynomials yields the exact port
\[
                     \sum_{u>i}b_u a_{ui} p(c_u)
                                     =b_i\int_a^1 p(X)\,dX
                                     \qquad(\deg p\le6).
\]
All summands are on the later living clocks \(S\): a pooled-dead seed site has zero individual weight here, as do silent offseed stages. This uses sign cancellation only where actual source weights have already been proved zero individually, not just zero pooled weight.

If \(|S|\le3\), use the square of its monic hull, whose degree is at most six. Its exact weighted sum is zero, contrary to the positive integral on \((a,1)\) times \(b_i\ne0\). If \(4\le |S|\le6\), its monic hull \(H_S\) must satisfy
\[
                            \int_a^1 X^j H_S(X)\,dX=0
                                  \qquad(0\le j\le6-|S|).
\]
The attached standalone dyadic interval verifier uses the exact fixed Lobatto roots. It checks all \(245,245,147\) possible pairs \((a,S)\) at sizes \(4,5,6\), respectively (proper \(a\), \(1\in S\), \(a\notin S\)). In every case at least one of these necessary hull integrals has a strictly nonzero enclosed sign. Hence \(|S|\ge7\).

If at most six seed fibres are ordinary pooled-living, there are at least three live offseed rows. The last live offseed row before the terminal is then proper: a clock-zero live offseed row, if present, is the original origin and occurs first, and there are no other offseed rows at either endpoint. After the last proper live offseed row there are only the terminal and members of the living seed pairs as possible later weighted clocks. Thus \(|S|\le r+1\), where \(r\) is the living seed-fibre count. The new lower bound gives \(r\ge6\), with every living seed clock represented later in the case \(r=6\).

Equivalently no proper live offseed row can occur once two other ordinary living sources have already entirely closed, since its own singleton source also disappears from the later-source count. This gives at most two proper live offseed rows, or at most one if the origin is itself live offseed. No exclusion of all paired tableaux is asserted.
