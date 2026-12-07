# Full-eleven M4 one-axis C(2) zero pools: uninterrupted first five even with missing forward refund

**Scoped theorem.** Consider the original real ordinary lower-triangular width-twenty order-fourteen rank tuple
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})
                           =(13,15,16,17,19,20)
\]
with \(C(2)\), one-dimensional reverse invariant core, and all numerical \(q\)-pools zero. In the actual causal numerical projection along the full forward invariant \(U_f\), the prefix through the fifth distinct proper base-live clock has no zero-base row with nonzero projected head and no two base-live rows of equal clock with unequal projected heads. Equal physical copies are allowed and are not assumed consecutive. This is true **without** \(U_f\subset F_5\).

The argument uses a solely cubic scalar/marked bank. It proves an exact chronological restriction of the missing-refund case, not exclusion of the entire missing-refund tableau or any unrestricted stage bound.

## 1. The paid cubic bank and ordinary grid

Use the [real one-core zero-pool census](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-zero-pool-census/README.md), §§1–3. It earns \(z=\dim U_f=3\), \(n=8\), the actual fixed terminal scalar identity
\[
 e_s=G(\mathbf c)+u_s,\quad u_s\in U_f,\qquad G(x)=xD_6(x),
\]
where \(D_6(x)=1-27x+225x^2-825x^3+1485x^4-1287x^5+429x^6\) is the fixed normalized shifted-Legendre derivative. It also gives \(F_6=U_f+\mathbf h\mathcal P_2(C)\), \(F_7=U_f+\mathbf h\mathcal P_3(C)\) (no extra scalar seventh under \(C(2)\)), the literal origin at zero with zero row, last terminal at one, and all eight nonzero ordinary pooled weights on the fixed grid. Here grades are rooted-tree order minus one.

Project along the actual invariant \(U_f\) by earliest local pivots, with \(\pi,E,Q=I-E\pi,T=\pi AE\) as in the census. Normalize the nonzero entries of \(\boldsymbol\beta=\pi\mathbf1\) to one by clock-commuting diagonal similarity, and write \(\mathbf g=\pi\mathbf h\) for the corresponding projected head. All scalar moments transfer and \(T\) is lower triangular in actual retained chronology. The literal origin/terminal are still retained. Projection is a statement about these numeric linear relations, not about the order of a smaller RK tableau.

Even when \(U_f\not\subset F_5\), its true advance is \(AU_f\subset F_7\), since \(U_f\subset F_6\). Thus for scalar \(\deg p\le6\),
\[
 T(\boldsymbol\beta p)-\boldsymbol\beta Jp
    =\pi(Ap(\mathbf c)-(Jp)(\mathbf c)-AQp(\mathbf c))
               \in\mathbf g\mathcal P_3(C),\qquad
                     Jp(x)=\int_0^x p(t)\,dt .
\tag{1}
\]
The same omitted correction for the genuine \(F_6\) inputs \(\mathbf h,C\mathbf h,C^2\mathbf h\) pays
\[
                    T\mathbf g,\ T(C\mathbf g),\
                              T(C^2\mathbf g)\in\mathbf g\mathcal P_3(C).
\tag{2}
\]
We make **no quadratic scalar degree-five improvement** in this packet.

The terminal identity projects to \(e_s=\boldsymbol\beta G(\mathbf c)\), hence the only nonterminal base-live clocks are zero and the six distinct proper roots of \(D_6\). Each proper root has a base-live representative because its ordinary pooled weight is preserved and nonzero. A base-live proper row with zero head has exact scalar primitives through degree six by (1). Take the degree-six cardinal on the seven nonterminal grid labels for another proper grid clock. Its scalar input \(\boldsymbol\beta p\) on the actual causal prefix is the indicator of the base-live rows at that label, and is zero on every zero-base row. Its exact primitive at the distinct proper row is nonzero by the integrated-cardinal arithmetic below. Thus every other proper label must already have a base-live representative. The first five distinct proper base-live debuts all have nonzero head.

Denote their numerical clocks in actual order by \(g_1,\ldots,g_5\) (these are scalar labels, distinct from the vector \(\mathbf g\)), and scale the clocks and numerical \(T\) by \(2/g_1\), so the fixed role values are \(g_i=2R_i/R_1\) for distinct ordered roots of \(D_6\). The scalar primitive and homogeneous marked bands maintain (1)–(2) under this scaling. Let \(w_i\) be the reciprocal of the nonzero head at the \(i\)-th proper grid debut, and let \(p_r(x)=x\prod_{j\le r}(x-g_j)\).

Through the \(r\)-th distinct proper base-live clock and until the next one the scalar input \(\boldsymbol\beta p_r\) is zero on the entire physical causal prefix. For \(r=4\), \(\boldsymbol\beta xp_4\) is also zero there. Their degrees are at most six. Thus the negative primitive values of these scalar inputs have genuine cubic head multipliers on those prefixes by (1), with no fourth-degree component.

## 2. Any actual exceptional clock is impossible

Call a numerical clock exceptional through the first fifth proper grid debut if either there is a zero-base row with nonzero head at that clock, or there are two base-live rows there with distinct heads. In particular any active base-live zero-clock row is counted because the literal origin has head zero. This definition treats the actual causal numerical rows before any further trace compression.

No exceptional clock equals one of the five proper grid labels. Use scalar input \(\boldsymbol\beta p_5=0\) on the named entire prefix. At a zero-base row of nonzero head, its actual scalar identity (1) forces the cubic head primitive multiplier for \(p_5\) to vanish at that clock. At two equal-clock base-live rows with different head, their scalar primitives agree because \(\beta=1\); subtracting their identities likewise forces that multiplier to vanish at their clock. If this were a proper grid label \(g_i\), the actual primitive evaluation \(Jp_5(g_i)\) on its base-live debut would be zero. The fixed replay verifies every such value is nonzero for all roles, contradiction.

If there is any exceptional clock, it has appeared (or its unequal pair is complete) strictly before the fifth proper grid debut, since that debut is a new proper base-live label and neither kind of exception can occur at that label. Thus one can take a prefix containing the exception and exactly four distinct proper base-live grid labels, still strictly before the fifth, extending as far as the fourth grid debut if necessary. If there are multiple exceptions, take a prefix including all desired exceptions through the fourth grid labels but before the fifth. On such a prefix the scalar inputs \(\boldsymbol\beta p_4,\boldsymbol\beta xp_4\) are identically zero; on the prefix through the fifth \(\boldsymbol\beta p_5\) is zero. The head polynomials representing each of the three primitive restrictions all vanish at the included exceptional clocks, by the preceding exact zero-base or unequal-pair difference argument. No quadratic bank is needed.

**Two distinct exceptional clocks.** Suppose at least two such clocks occur, \(\theta_1,\theta_2\). They are distinct from every \(g_i\) by the above. Divide those three head polynomials by both factors \(x-\theta_1,x-\theta_2\). This leaves degrees at most one. Put
\[
                          z_i=\frac{w_i}{(g_i-\theta_1)(g_i-\theta_2)}
                                     \qquad(1\le i\le5).
\]
These are true nonzero values. The fixed weighted scalar values
\[
 \{z_iJp_4(g_i):i\le4\},\qquad
 \{z_i J(xp_4)(g_i):i\le4\},\qquad
 \{z_iJp_5(g_i):i\le5\}
\tag{3}
\]
must interpolate in degree one on their respective label sets. These are homogeneous linear constraints on the five \(z_i\) with coefficients in the fixed algebraic root field: extrapolate the first two values to each of the later ones in that set. Their rank is five by the exact split-prime arithmetic for every ordered role. Indeed the replay performs ordinary finite-field row reduction and verifies full column rank, certifying a nonzero fixed minor in characteristic zero. This contradicts the nonzero vector of weights. The same argument applies if there are more than two clocks, choosing any two.

**A sole exceptional clock.** Let it be \(\theta\), distinct from all five proper grid labels. Divide each of the three primitive head polynomials by \(x-\theta\), put \(z_i=w_i/(g_i-\theta)\ne0\), and conclude that (3) instead interpolates in degree at most two. In particular retain three exact linear constraints: extrapolate the first three values at \(g_1,g_2,g_3\) to \(g_4\) for each of \(Jp_4,J(xp_4)\), and to \(g_5\) for \(Jp_5\). They involve all five \(z_i\). The fixed \(3\)-by-\(3\) submatrix in columns \(3,4,5\) is invertible in every ordered role by the exact replay. Hence use \(z_1=1,\ z_2=X\) after a nonzero common normalization and solve
\[
                     z_j=C_j+B_jX,\qquad j=3,4,5 ,
\tag{4}
\]
with coefficients in the fixed root field. Each actual \(z_j\ne0\). We do not need any particular value of \(\theta\) to get (4).

Consider the two actual marked inputs \((C-\theta I)\mathbf g\) and \(C(C-\theta I)\mathbf g\). Their advances are genuine cubic by (2). They are zero on all zero-base rows of the entire prefix through the fifth grid debut, because either the head there is zero or its clock is the sole exceptional \(\theta\). At base-live zero-clock rows they are also zero: either all those heads equal the literal zero origin, or zero is the exceptional clock and the factor kills them. The head values agree at every proper grid label since none is exceptional. Thus these marked inputs agree on the *entire physical prefix* with \(\boldsymbol\beta P(\mathbf c)\), where \(P\) is their scalar degree-five interpolant on zero and the five proper grid labels. This equality allows their true numerical actions to be compared without deleting heads from any matrix row.

For either such interpolant, (1) and (2) show that the primitive \(\boldsymbol\beta(JP)(\mathbf c)\), by subtracting the scalar discrepancy from the marked advance, is equal to a head cubic on the entire prefix. It too has a root at \(\theta\), by the actual zero-base head or unequal pair there. Dividing by \(x-\theta\) reduces its normalized scalar primitive to degree at most two on the five proper grid values, using \(z_i=w_i/(g_i-\theta)\). The erased marked input at the grid labels is \(g_j^\ell/z_j\), \(\ell=0,1\), where common nonzero scaling is harmless. This is the exact effect of the root refund; one is not presuming a quadratic marked bank.

Write
\[
 J_{ij}=\int_0^{g_i}\frac{x\prod_{k\ne j}(x-g_k)}
                                  {g_j\prod_{k\ne j}(g_j-g_k)}\,dx
\]
for the fixed integrated anchored cardinal, and \(\lambda_i^{(d)}\) for the coefficients of the value at \(g_d\) minus degree-two extrapolation from \(g_1,g_2,g_3\), \(d=4,5\). The four necessary marked comparison equations are
\[
   \sum_{j=1}^5 \frac{g_j^\ell}{z_j}
          \sum_{i=1}^5\lambda_i^{(d)}J_{ij}z_i=0,
                               \qquad \ell=0,1,\ d=4,5 .
\]
Insert the affine weight forms (4), and clear their true nonzero product. This gives four polynomials in \(X\):
\[
 R_{\ell,d}(X)=
    \sum_{j=1}^5g_j^\ell
       \left(\sum_{i=1}^5\lambda_i^{(d)}J_{ij}z_i(X)\right)
                  \prod_{\substack{k\le5\\k\ne j}}z_k(X).
\tag{5}
\]
Each has degree at most five (five affine factors). The exact replay verifies all four attain degree five and have gcd one for every ordered fixed role at both split prime fields. The coefficient-field lifting below excludes their common real root, contradicting this sole-exception chronology. No assumption relating \(\theta\) to the omitted invariant correction, or any fixed numerical mesh label, has been used.

Consequently there is no exceptional clock at all through the named first-five grid prefix.

## 3. Exact arithmetic and scope

The standard-library replay uses the split prime fields of sizes 202751 and 202987. It verifies primality and the six distinct nonzero roots of \(D_6\), none equal to one; all thirty nonzero integrated-cardinal taps at different proper labels on the nonterminal grid; and for every one of the 720 ordered choices of five roles:
1. every \(Jp_5(g_i)\ne0\);
2. column-rank five of the linear degree-one comparison matrix (3);
3. invertibility of columns \(3,4,5\) in the three retained degree-two comparisons, and the affine solution (4);
4. all four polynomials (5) of full degree five with gcd one.

All fixed inversions used in constructing and integrating cardinals, normalizing by the first grid label, and solving the fixed three-column system are tested units. To lift, the six unscaled grid labels are algebraic in the splitting field of \(D_6\). At either chosen prime place its leading coefficient 429 is a unit, so the roots are integral and reduce distinctly to the six checked field roots. Thus the ordered normalized roles reduce to the enumerated roles. Nonzero determinants or primitive values over the finite field imply their exact characteristic-zero nonzero counterparts. The affine solve uses an integral inverse with unit determinant. Each polynomial pair or family of full upper degree bounds has unit leading coefficient there. A hypothetical common real root of the four nonzero polynomials (5) is algebraic and integral at an extending place, and must reduce to a common root in the residue field extension. This contradicts the checked gcd one. No freely chosen tableau parameter or head value is reduced modulo a prime.

The sole conclusion here is the uninterrupted first-five chronology in the original real one-core \(C(2)\) zero-pool rank tuple. When an original tableau has \(U_f\subset F_5\), a stronger full-exclusion proof is available; when the full refund fails, the present result imposes this necessary chronology but does not by itself exclude the uninterrupted case. Later interpositions after the fifth distinct proper base-live debut are not addressed here. No native Lean theorem or unrestricted stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
