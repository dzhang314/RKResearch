# A causal parameter reduction for the nonuniform repeated silent clock

Work in the real paired, invisible-fourth, three-quadratic-label width-25 chart of the [paired-axis theorem](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-small-pair-axis/README.md) and [dual chronology theorem](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-small-dual-chronology/README.md). Thus the original tableau is strictly explicit of rooted order sixteen, \(f_8=9\), \(\dim L_6=7\), the first reverse seed vanishes, and the original quadratic reverse seed has three physical pairs at three numerical labels. The forward defect \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\) is nonzero under ordinary multiplication by \(\mathbf b\), but the weighted fourth space is contained in the signed seed span \(U\). Put \(Q=\operatorname{supp}\mathbf q\), \(G=\operatorname{supp}\mathbf g\), \(C=\operatorname{diag}(\mathbf c)\), where \(\mathbf g\) is the actual nonzero silent generator and
\[
 V=\mathbf q\,\mathbb R[X]_{\le2}(\mathbf c),\quad
 F_j=V+\mathbf g\,\mathbb R[X]_{\le j-4}(\mathbf c)\ (4\le j\le7),\quad
 W=F_7+CF_7 .
 \tag{1}
\]
This note concerns \(m_G=10,\ n_G=9\): ten actual \(G\)-sites with nine distinct numerical clocks. There is a repeated physical pair at numerical clock \(\eta\), ordered \(i<j\). We give a reduction, not an exclusion.

## 1. The exact scalar variables and the signed ghost/ordinary profiles

The physical count is saturated. There are six live true seed sites (three pairs), ten silent \(G\)-sites disjoint from \(Q\), and exactly nine live nonseed sites with distinct numerical labels. There are no other sites; in particular \(Q\) is exactly the true seed support, and the literal origin is live nonseed. The live nonseed rule is therefore precisely the fixed Lobatto rule, with individual literal endpoint masses \(1/72\); the ordinary seed pools cancel. Put
\[
                              D(X)\coloneqq X L_8'(X)/72
 \tag{2}
\]
where \(L_8\) is shifted Legendre degree eight. This polynomial vanishes at the **eight nonterminal** live nonseed clocks, not at the literal unit terminal. The earlier theorem gives \(\mathbf f_t\notin W\), so \(F_8=W+\mathbb R\mathbf f_t\), where \(\mathbf f_t=\mathbf e_t-D(\mathbf c)\). Thus every \(F_8\)-read on the live nonseed sites is zero.

For each numerical ghost clock \(x\), set \(\mu_x=\sum_{c_k=x,k\in G} h_k g_k\) and \(\nu_x=\sum_{c_k=x,k\in G} h_k g_k^2\), where \(\mathbf h\) is the actual reverse head. All nine \(\mu_x\) are nonzero; they have zero moments through degree seven, and the \(\nu_x\) through degree three. There is a polynomial \(R\) of degree at most four with \(R(x)=\nu_x/\mu_x\) at every ghost clock: the degree-four evaluations fill the five-dimensional kernel of the four weighted tests with the \(\mu_x\). At each singleton ghost site \(R(c_k)=g_k\), but at the repeated pair the two \(g\)-values differ and both head reads are nonzero, by the earlier paired-axis result. Both differences \(g_i-R(\eta)\) and \(g_j-R(\eta)\) are therefore nonzero. Consequently
\[
            \mathbf z\coloneqq\mathbf g^{\odot2}-R(C)\mathbf g
\]
is nonzero precisely on that pair, is in \(F_8\) and cannot be in \(W\) (a degree-four polynomial could not isolate the one label among nine). Thus \(F_8=W+\mathbb R\mathbf z\).

Write \(T(X)\) for the monic degree-eight nodal polynomial on the eight singleton ghost labels, and \(\Lambda(X)=(X-\eta)T(X)\). The actual terminal fit gives a polynomial \(S\) of degree at most four and scalar \(\kappa\ne0\) with \(D(c_k)=g_k S(c_k)+\kappa z_k\) on \(G\) (absorb the sign in \(S,\kappa\)). Therefore
\[
   D-RS=\alpha T,\qquad
   S(\eta)=\kappa(R(\eta)-g_i-g_j),\qquad
   D(\eta)=-\kappa g_i g_j\ne0 .
 \tag{3}
\]
The second and third identities are the difference and substitution at the two actual members. In particular \(\eta\) is neither zero nor a proper Lobatto clock; numerical one is **not** excluded.

For completeness the signed numerical moments are fixed by these scalar variables. Let \(J\ne0\) be the constant with \(\mu_x=J/\Lambda'(x)\), from the eight zero moments. At the repeat put \(\tau=h_i+h_j\), \(\mu=\mu_\eta\), \(\nu=\nu_\eta\). Because \(\mathbf z\in E_8\), its signed \(\mathbf h\)-pairing vanishes, and (3) gives \(D(\eta)\tau=S(\eta)\mu\). The numerical discrepancy is nonzero:
\[
 \varepsilon\coloneqq R(\eta)\tau-\mu
   =\frac{\tau\nu-\mu^2}{\mu}
   =\frac{h_i h_j(g_i-g_j)^2}{\mu}
   =-\frac{J\alpha}{D(\eta)} .
 \tag{4}
\]
Here \(\mu=J/T(\eta)\). In particular \(\alpha\ne0\), so \(T\) is determined as the monic normalization of \(D-RS\), and must have eight distinct real roots disjoint from \(\eta\) and from the roots of \(R\).

The ordinary scalar moments of \(\mathbf h\odot R(\mathbf c)\) through degree seven vanish by \(E_{11}^\perp\). On the three physical \(Q\)-fibres the contribution separately vanishes, because \(V\) contains their literal indicators. Subtract the matching ghost \(\mu\)-moments: the remaining numerical measure consists of the eight nonterminal live values \(h_kR(c_k)\) and the discrepancy \(\varepsilon\) at \(\eta\). Their eight zero moments on nine distinct labels give the unique barycentric row, with
\[
          h_k R(c_k)= -\frac{J\alpha}{(c_k-\eta)D'(c_k)}
                   \quad\text{for each nonterminal live nonseed }k .
 \tag{5}
\]
For example its exceptional weight is \(-J\alpha/D(\eta)\), fixing the normalization. Thus neither \(h_k\) nor \(R(c_k)\) is zero at any of these eight live sites, including the literal origin. At the singleton ghost sites \(h_k=J/(R(c_k)\Lambda'(c_k))\); at the pair, \(\tau\) and \(\mu\) determine \(h_i,h_j\) linearly given their actual distinct \(g_i,g_j\). The values \(g_i,g_j\) themselves are the two distinct nonzero real roots of the quadratic with coefficient \(\kappa\) specified by (3). These facts eliminate all free numerical head weights except the common scale \(J\); the remaining coefficient choices must still satisfy the true causal equations.

## 2. Three first-receiver placements give at most a two-dimensional projective polynomial family

Let \(a\) be the clock of the first physical proper live nonseed stage \(k\). This is one of the seven interior Lobatto labels. In particular \(\eta\ne a\). For \(m=1,2,3\) use the actual input \(C^m(R(\mathbf c)-\mathbf g)\), clearing its \(Q\)-entries by the literal indicator columns of \(V\). The corrections advance no later than \(F_8\), and the scalar primitive is paid through input degree \(m+4\le7\); all their pure reads vanish at this live receiver. At predecessors the input vanishes except on already present members of the repeated ghost pair, since the literal origin has clock zero and no other proper live nonseed precedes \(k\). Thus strictness gives the **three actual** equalities
\[
 \int_0^a X^m R(X)\,dX
       =\eta^m\, \sum_{\substack{s\in\{i,j\}\\s<k}}
                         a_{ks}\bigl(R(\eta)-g_s\bigr),
                      \qquad m=1,2,3 .
 \tag{6}
\]
Here \(a_{ks}\) are actual entries of \(A\), not numerical pool coefficients assigned by a new tableau.

Taking differences gives two independent constraints
\[
                 \int_0^a X^m(X-\eta)R(X)\,dX=0,\qquad m=1,2 .
 \tag{7}
\]
Independence on degree at most four follows by testing any linear relation on the polynomial \((X-\eta)(c_0+c_1 X)\), so its weighted quadratic norm on \([0,a]\) would vanish. Thus for each of the seven possible \(a\) and a chosen real \(\eta\) outside the eight nonterminal fixed labels, the nonzero \(R\) lies in at most a two-dimensional projective family (rescaling \(\mathbf g\) rescales \(R\)).

There are sharper restrictions for the three physical placements.

* If both copies occur after \(k\), all three unmasked moments in (6) vanish. Their rows are independent by the \(X\,dX\) Gram matrix on \(\{1,X,X^2\}\), leaving only one projective parameter for \(R\).
* If both copies occur before \(k\), apply the actual scalar primitive to \(X(X-\eta) R\) at the two repeat sites, after removing the corresponding \(C(C-\eta I)\mathbf g\) and clearing the three \(Q\)-fibres. Its degree-six input and its corrections advance within \(F_7\). The strict \(A\)-read is zero at both repeat sites: all preceding ghost inputs are killed, there are no proper live nonseed predecessors yet, and the origin has clock zero. The \(F_7\)-reads there are the same scalar multiplier times the two different \(g\)-values, so comparison gives
\[
                         \int_0^\eta X(X-\eta)R(X)\,dX=0 .
 \tag{8}
\]
This is a third independent condition. After rescaling \(a\) to one and putting \(t=\eta/a\), the minor on \(1,X,X^2\) for (7)–(8) is
\[
                       -\,t^3(t-1)^2(5t^2-6t+2)/7200,
\]
nonzero for all permitted real \(t\) because the quadratic has negative discriminant and \(t\ne0,1\). Thus again there is only one projective parameter.
* If exactly one copy, necessarily \(i\), occurs before \(k\), call its physical tap \(a_{ki}\). If the tap vanishes then again all three unmasked moments vanish. Otherwise \(R(\eta)-g_i\ne0\), \(\eta\ne0\), and (6) gives the further causal form
\[
                \eta=\frac{\int_0^a X^2 R(X)\,dX}{\int_0^a X R(X)\,dX},
                    \qquad a_{ki}=\frac{\int_0^a XR(X)\,dX}
                                             {\eta(R(\eta)-g_i)} .
 \tag{9}
\]
Both denominators are nonzero by the actual tap and (6).

## 3. The second repeat is not among the first four ghost occurrences

At least four distinct numerical \(G\)-labels, counting any zero label, precede the second repeated member \(j\). Suppose at most three precede it. In the prefix before \(j\) every \(G\)-label is physically singleton. No proper live nonseed stage can occur in that prefix: at its first such occurrence both \(A(C^m\mathbf g)\) for \(m=0,\ldots,3\) and the advances of the \(Q\)-indicators vanish at that receiver by \(F_8\)-vanishing. If there are at most four preceding singleton ghost labels, their Vandermonde system kills every individual ghost tap, while the earlier \(Q\)-contribution to \(A\mathbf c\) is zero by the indicator identities. Then \(A\mathbf c=0\) there contradicts the true quadratic error \(2A\mathbf c-\mathbf c^{\odot2}=0\) at that nonzero-clock site. Under our supposition there are at most three predecessors of this type, so this applies.

Now compare the actual rows at \(i,j\) after division by their respective nonzero ghost values. For \(m=0,1,2\), the normalized values of \(A(C^m\mathbf g)\) coincide by the pure fits \(F_5,F_6,F_7\) and the common numerical clock \(\eta\). The differences of the actual preceding \(G\)-taps, weighted by their nonzero \(g\)-values, have three zero moments on at most three distinct singleton labels. Interpolation makes each difference zero, using a zero entry for a predecessor of \(j\) that is not a predecessor of \(i\). The normalized sums of taps into the individual physical \(Q\)-fibres also match, since each of the \(A\)-advances of its indicator belongs to \(F_5\) and has an affine multiplier of \(\mathbf g\) on the ghost sites. Earlier nonseed live rows have only the literal origin, which contributes zero to \(\mathbf c\). Thus the normalized values of \(A\mathbf c\) at \(i,j\) coincide. Both actual quadratic errors vanish there, so this says \(\eta^2/(2g_i)=\eta^2/(2g_j)\), impossible. This proves the four-label predecessor restriction. The dual chronology further puts both members before the earliest completed true seed pair, and puts the second repeated member after the first appearance of the third distinct forward seed clock (on the earlier strict interval \(\boldsymbol\delta\) is proportional to \(\mathbf g\), while both repeat \(\boldsymbol\delta\)-values would equal \(\eta\ne0\)).

The coefficient replay verifies the one exact normalized minor. Equations (3)–(9), the signed determinations, and the physical timing restrictions are necessary conditions only. They do not exclude every parameter value or the paired invisible chart.
