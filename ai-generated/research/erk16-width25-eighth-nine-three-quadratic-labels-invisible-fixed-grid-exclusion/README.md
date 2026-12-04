# The invisible paired three-clock tableau cannot have ten silent head sites or a fixed live grid

**Theorem.** Consider a real strictly explicit 25-stage Runge–Kutta tableau of ordinary rooted order sixteen. Use rooted grade equal to tree size minus one. Assume \(f_8=9\), zero first reflected seed, \(\dim L_6=7\), and three numerical labels on the original reflected quadratic seed \(\mathbf d\). Suppose the forward quadratic defect \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\), \(\mathbf c=A\mathbf1\), has \(\mathbf b\odot\mathbf q\ne0\), but \(\mathbf b\odot F_4=U\), the three-fibre signed seed span. Use the original paired chart left by the [small terminal-fit theorem](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-small-terminal-fit/README.md) and [paired-axis theorem](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-small-pair-axis/README.md). Then:

* The actual silent pure support \(G\) cannot have ten physical sites. This excludes both ten distinct numerical clocks and the genuinely nonuniform repeated nine-clock case.
* With nine physical \(G\)-sites, the actual numerical live nonseed grid cannot be the fixed nine-node Lobatto grid. This includes a possible extra silent site or a duplicate physical unit in that grid.

The remaining possibilities in this chart have nine physical silent support sites, and either nine distinct live nonseed labels with a silent origin and no live zero, or ten distinct live nonseed labels including both literal endpoints. Neither of these moving-grid cases is excluded here.

## 1. Exact original live reads at grades eight, nine and ten

Let \(Q\) be the physical support of \(\mathbf q\), \(C=\operatorname{diag}(\mathbf c)\). The earlier results give three forward quadratic labels, the genuine silent column \(\mathbf g\) on \(G\) disjoint from \(Q\), and the invariant pure space \(V\subseteq F_4\) spanned by the three literal \(Q\)-fibre indicators. Every true seed site belongs to \(Q\) and is live; its quadratic reverse seed value times a nonzero scalar equals \(b_iq_i\). There are three physical true seed pairs and at least nine distinct live nonseed labels. Each original signed reverse seed fibre row belongs to \(L_3=E_{11}^{\perp}\). Its two nonzero entries are opposite. Thus every pure column of grade at most eleven has equal entries on each physical true seed pair; the ordinary weights cancel on each such pair. Also every pure column vanishes at the literal origin by strict explicitness.

Suppose for now that the live nonseed numerical grid is the fixed nine-node Lobatto grid. Its pooled ordinary weights are the nine exact ordinary Lobatto weights, by cancelling the true seed pools and scalar precision. At the seven proper labels the actual live sites are singletons: the paired-axis theorem prohibits same-clock copies of two nonterminal sites outside \(Q\cup G\), so only a possible repeated unit (one copy the literal terminal) can occur. The same fact, with the literal origin which is outside \(Q\cup G\), ensures that a live zero label is the literal origin itself and has no extra copy.

Write \(x\) for one of the eight nonzero numerical live nonseed labels, and \(\Pi(X)\) for their monic nodal polynomial. For a pure column \(\mathbf v\in F_k\), \(k=8,9,10\), the pooled numerical row \(\sum_{c_i=x,\ i\ \mathrm{live\ nonseed}}b_i v_i\) has vanishing scalar moments through degree \(15-k\), by the true pure product order law. The true seed contributions cancel by the preceding paragraph and the zero-clock origin read is zero. On the eight remaining numerical labels these are \(16-k\) independent Vandermonde equations. The pooled row is therefore a polynomial of degree at most \(k-9\) evaluated on the eight labels and divided by \(\Pi'(x)\), with degree bound \(-1\) meaning zero. Indeed such rows have the claimed zero moments by the leading coefficient in Lagrange interpolation and form the full kernel by dimensions.

In particular on proper live nonseed sites the following original read laws hold:
\[
 \begin{array}{c|c}
 \text{grade}&\text{read at a proper live nonseed clock }x\\ \hline
 8&0\\
 9&\beta(x)\ \text{times a constant}\\
 10&\beta(x)\ \text{times an affine polynomial in }x ,
 \end{array}
 \qquad \beta(x)\coloneqq x L_8(x).
 \tag{1}
\]
Here \(L_8\) is shifted Legendre degree eight. To verify the normalization, up to a common factor \(\Pi(X)=(X-1)L'_8(X)\), so at a proper Lobatto label \(\Pi'(x)\) is \(72L_8(x)/x\) up to that factor, by the shifted Legendre differential equation. The ordinary weight of that singleton is \(1/(72L_8(x)^2)\). Thus \(1/(b_i\Pi'(x))\) is a common nonzero multiple of \(\beta(x)\), absorbed into the constant or affine polynomial. The possible duplicate unit requires only pooling at that numeric label, not equal reads at its two physical sites. The proper read formulas require division only at proper singletons, where \(\beta(x)\ne0\).

## 2. Three early receivers and six actual moment constraints

Write \(a,b,c\) for the first three physical proper live nonseed sites' clocks, all distinct fixed interior labels. They are not assumed numerically increasing. We use either of the following two setups, with a nonzero target polynomial \(P\).

* **One clock to mask.** \(\deg P\le4\), and \(P(\mathbf c)=\mathbf g\) at all ghost sites except possibly sites at a single clock \(\eta\). Any additional scalar input site not yet cleared (for example a separate silent stage, or an earlier live unit copy) is at this same clock. Put \(Z(X)=X-\eta\) and \(\mathbf u=\mathbf g\in F_4\).
* **Exact degree-five model.** \(\deg P\le5\), and \(P(\mathbf c)=\mathbf u\) on all ghost sites, where \(\mathbf u=M(C)\mathbf g\in F_5\) for a polynomial \(M\) of degree at most one. There is no additional input site. Put \(Z(X)=1\).

For a polynomial \(J\) with factors \(X\) and \(Z(X)\), take the actual input
\[
       J(C)(P(\mathbf c)-\mathbf u)
                      -\sum_{\alpha}J(\alpha)P(\alpha)\mathbf1_{Q_\alpha},
 \tag{2}
\]
where the \(\mathbf1_{Q_\alpha}\) are the literal pure indicator columns in \(V\) of the physical forward quadratic fibres. These indicators exactly clear the \(Q\)-sites, since \(\mathbf u=0\) there. The input is zero on every \(G\) and at any possible exceptional site at \(\eta\), and its origin input is zero. For the masks below, every prior proper live site of a chosen receiver is also killed by its clock factor. Thus strict \(A\) gives actual zero at that receiver.

Write \(I_J(x)=\int_0^x J(X)P(X)\,dX\). The difference between the \(A\)-advance of (2) and \(I_J(\mathbf c)\) is a pure column: the forward primitive error for input degree \(\deg(JP)\) belongs to \(F_{\deg(JP)+1}\), and the two actual removed terms advance into \(F_{\deg J+5}\) in the one-clock case or \(F_{\deg J+6}\) in the degree-five case for the \(\mathbf u\)-term, and into \(F_5\) for the seed indicators. In the one-clock case, degree \(d=\deg(J/Z)\) therefore gives grade at most \(d+6\), because \(\deg J=d+1\); in the degree-five case the same bound follows from \(\deg J=d\). The scalar input degrees in the two cases are both at most \(d+5\), never above nine here. The negative of this pure column has read \(I_J(x)\) at each receiver where the input advance was zero.

Use the first two masks \(J=XZ,\ X^2 Z\) at \(a\), and \(J=X(X-a)Z\) at \(b\). Their pure grades are at most seven or eight, so the three stopped integrals are zero by (1). Next use \(J_3=X(X-a)(X-b)Z\) at all three proper sites \(a,b,c\). They are all stopped; the true grade-nine read law says their three \(I_{J_3}(x)/\beta(x)\) are equal. Finally use \(J_4=X(X-a)(X-b)(X-c)Z\) at those same three sites. Each is stopped again; the genuine grade-ten law says \(I_{J_4}(x)/\beta(x)\) is affine in \(x\) on these labels. This gives six linear equations on \(P\). The last three equations are obtained by evaluating **the same input and its same pure error at the three sites**, not by combining independently chosen error columns.

Explicitly, put \(r_b=\beta(b)/\beta(a),\,r_c=\beta(c)/\beta(a)\). Besides the three zero stops, the three rows are
\[
 \begin{split}
    I_{J_3}(b)-r_b I_{J_3}(a)&=0,\\
    I_{J_3}(c)-r_c I_{J_3}(a)&=0,\\
 (b-a)\bigl(I_{J_4}(c)/r_c-I_{J_4}(a)\bigr)
       -(c-a)\bigl(I_{J_4}(b)/r_b-I_{J_4}(a)\bigr)&=0 .
 \end{split}
 \tag{3}
\]
There is no assumption on how the proper clocks \(a,b,c\) are ordered numerically.

## 3. Exact arithmetic closes both masked systems

For the degree-five case, the six rows in (3) and the zero stops give a six-by-six homogeneous system on \(1,X,\ldots,X^5\). The exact replay verifies its determinant is nonzero at all 210 ordered distinct proper triples in the good prime-103 Lobatto reduction. Consequently \(P=0\), a contradiction.

In the one-clock case they are six rows on \(1,X,\ldots,X^4\). All entries are affine polynomials in the unknown \(\eta\). The two five-row subsets \((1,2,3,4,5)\) and \((1,2,3,4,6)\) give determinant polynomials of degree at most five (using the listed order of the three zero stops followed by (3)). Over the same prime-103 field the two determinants have degrees exactly five and gcd one for all 210 proper triples. Therefore their characteristic-zero resultant has nonzero reduction, so there is no common root for any actual \(\eta\). This gives the required rank irrespective of the physical placement or numerical value of the masked clock. All primitive denominators here are integers at most ten and are units at 103. The fixed seven proper roots reduce simply away from both endpoints, and the \(\beta\)-ratios and root differences used in the affine test are nonzero in the reduction. Hence either arithmetic check transfers to the real fixed grid.

## 4. Apply the two systems to the actual support census

The preceding paired-axis result gives at least nine distinct \(G\)-labels and nine distinct live nonseed labels. There are six live true seed sites. If \(G\) has ten physical sites, all 25 slots are accounted for by those three disjoint roles; the live nonseed sites are physically distinct and include the literal origin (it is not a true seed nor in \(G\)) and terminal. Their numerical rule is therefore the fixed nine-node Lobatto rule, by orthogonality of the seven-node interior nodal polynomial against \(X(1-X)dX\) through degree six.

* Ten physical \(G\)-sites on nine labels means a single repeated pair at \(\eta\). With \(\mu_x=\sum_{c_i=x}h_i g_i\) and \(\nu_x=\sum_{c_i=x}h_i g_i^2\) on \(G\), every one of the nine \(\mu_x\) is nonzero and the first four \(\nu\)-moments vanish. The degree-at-most-four polynomial \(R\) for \(\nu_x/\mu_x\) is actual, by weighted Vandermonde and the eight \(\mu\)-moments. It equals \(g_i\) at all singleton ghost sites. Thus the repeated clock is the only possible mismatch, exactly the one-clock case with \(P=R\). This closes the genuinely nonuniform repeated chart; neither the value \(\eta=1\) nor any chronology of the repeat pair needs to be assumed or excluded separately.
* Ten physical \(G\)-sites on ten labels gives simple clocks. A zero \(\mu\)-label would mean a zero head read on a nonorigin silent off-\(Q\) stage, already excluded by the paired-axis theorem. Let \(\Lambda\) be the monic ghost nodal polynomial. The eight \(\mu\)-moments and four \(\nu\)-moments give \(\mu_x=M(x)/\Lambda'(x)\), \(\nu_x=P(x)/\Lambda'(x)\) with \(\deg M\le1,\deg P\le5\), by the leading-coefficient interpolation identity; all \(\mu_x\ne0\). Thus \(P(c_i)=M(c_i)g_i\) on every actual ghost site. There is no extra site, so the exact degree-five setup applies and excludes the entire rational case, not just its zero-residue subcase.

Finally, if \(G\) has nine physical sites, each has a distinct label. The same nine-label weighted Vandermonde argument gives \(R(c_i)=g_i\) on all of \(G\), \(\deg R\le4\). If the live numerical nonseed grid is fixed Lobatto, the six true seed, nine ghost and nine distinct live labels leave at most one extra physical site. It can be a silent site outside \(Q\cup G\), in which case choose its actual clock for \(\eta\); or it can be a duplicate live unit, in which case choose \(\eta=1\), killing its possible early contribution. It cannot be both. A silent site also in \(Q\) already clears by (2). If there is no extra input to clear, choose any \(\eta\) and retain the same argument. This is precisely the one-clock setup and closes every such fixed-grid case. The previous paired-axis result ensures no distinct physical nonterminal live duplicate and no live zero if the literal origin is silent, so the two moving-grid remainders in the statement are exhaustive in the paired chart.

The arithmetic counts are finite exact rank checks, not a claim of formal Lean verification or an unconditional order-sixteen stage bound.
