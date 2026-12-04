# The dead-at-origin Radau chart forces late original pair closures

Consider the real order-sixteen explicit width-26 chart with \(f_8=11\), nine numerical quadratic-seed labels on eighteen physical sites, and eight living seed fibres. Assume that its single pooled-dead pair contains the literal origin. All pairs and closures below refer to actual original sites. An opening of a living label is its first physical site; its closure is its second. Then:

* The second living-pair closure cannot occur before six living labels have opened.
* The third living-pair closure cannot occur before seven have opened.
* The fourth living-pair closure cannot occur before all eight have opened.

Moreover, the second closure at exactly six openings and the third closure at exactly seven openings each force an explicit finite algebraic exceptional family. This is a chronological obstruction, not a full exclusion of the dead-at-origin chart.

## 1. The actual extra ordinary pool is present throughout

Use the original [high pooled-rank description](../erk16-width26-maximal-m19-excluded-m18-pruned/README.md). The pure ranks through seven are \((f_5,f_6,f_7)=(5,7,9)\). The seven silent offseed axes span \(G\subset F_7\), there is a grade-six direction \(\mathbf w\) with nonzero signed pool at every seed label, and \(F_7=G+\operatorname{span}(\mathbf w,C\mathbf w)\). The dead seed clock is zero. All eight living seed clocks are distinct and nonzero, and are distinct from the literal terminal at \(1\): if the nine living sources collided, there would be at most eight nonzero ordinary numeric pools with an endpoint at \(1\), or at most seven if that terminal pool canceled, impossible for degree-fifteen scalar quadrature.

Use the actual terminal-cardinal vector
\[
                  \mathbf u=\mathbf e_t-b_t\,\mathbf c\odot L_8'(\mathbf c)
                                \in F_8 ,
\]
where \(L_8\) is shifted Legendre normalized at one. Its ordinary weighted pool vector \(\boldsymbol\omega\) on the nine living labels is nonzero. Otherwise the scalar polynomial \(b_t X L_8'(X)\) would vanish at all eight nonzero living seed clocks, though it has only seven possible nonzero roots. Since \(\omega\) annihilates scalar polynomials through degree seven, its nine entries are all nonzero by Vandermonde. In particular \(u_t\ne0\) because that label is the individually live terminal. All of \(G,\mathbf w,C\mathbf w,C^2\mathbf w\) vanish there, and the three seed columns are independent modulo \(G\) by their signed pools. Thus
\[
                   F_8=G+\mathbf w\,\mathbb R[X]_{\le2}(\mathbf c)
                                      +\mathbb R\mathbf u .
\]
The ordinary weighted pool of every \(F_8\) row is proportional to \(\omega\). In contrast, those of \(G\) and the three marked columns vanish, since \(\mathbf b\odot\mathbf w\in D_6\) has zero signed pools. Here \(D_j=\mathbf d\mathbb R[Y]_{\le j-1}(\mathbf y)\), \(Y=I-C\), and the actual pure assertions are those of the [saturated midpoint](../erk16-width26-saturated-midpoint-eight-labels/README.md).

Let \(K_j\) be the monic orthogonal polynomials for weight \(1-X\) on \([0,1]\), and \(J_7\) the monic interior Lobatto-9 polynomial (proportional to \(L'_8\)). The monic hull of the eight living seed clocks has the form
\[
                    H_8=K_8+\eta K_7=XJ_7+\alpha K_7 .
\]
Both forms follow from orthogonality through degree six, by exact scalar quadrature. The roots of each real \(K_8+\eta K_7\) are simple and interlace \(K_7\): at successive roots of \(K_7\) the values of \(K_8\) alternate by the positive-coefficient monic recurrence, with the two outside intervals supplied by the leading coefficient. Counting these eight roots also excludes multiple roots. In the second form \(\alpha\ne0\) because the live seed hull does not contain \(0\). At every living seed clock \(a\), \(U(a)\coloneqq u_i=-b_t a L_8'(a)\) (the same at both sites) is therefore a fixed nonzero scalar multiple of \(K_7(a)\). At the dead origin pair \(\mathbf u\) has zero coordinates. These facts use the actual extra profile; it is not set to zero.

To make the ordinary profile explicit, let \(x\) range over the nine seed inputs (including the dead clock zero), and \(a\) over the nine distinct living sources (including the terminal). Set
\[
 K_{a x}\coloneqq
      \sum_{i\ {\rm in\ source}\ a} b_i
      \sum_{j\ {\rm in\ seed\ fibre}\ x} a_{ij}.
\]
For every scalar input polynomial \(p\) of degree at most seven, the actual \(F_8\) primitive discrepancy has pooled ordinary profile along \(\omega\). The offseed inputs not already zero-weight are from the silent axes \(G\), and \(A G\subset F_8\); their contribution has the same profile. Hence
\[
           \sum_x K_{a x} p(x)=B_a I_a(p)+\omega_a\,\Lambda(p),\qquad
                    I_a(p)=\int_0^a p(X)\,dX ,
\]
with a single linear functional \(\Lambda\) of the input and \(B_a\) the true ordinary pool at \(a\). The terminal column does not enter, by strictness. This is an identity on the original rows, not a collapsed tableau.

The exact reverse scalar identities for degrees zero through six also hold on these aggregate columns: their actual original monomial defects are already in \(D_6\), with zero pools in each physical seed fibre. Thus if \(L_x\) denotes the degree-seven cardinal on the eight living seed labels (and \(L_0=0\)) and \(\lambda_x\) the barycentric coefficient on all nine seed labels, the aggregate has the form
\[
     K_{a x}=B_a I_a(L_x)+\omega_a
                      \left[c_x+(\lambda+\nu a)\lambda_x\right].
\]
For the derivation, forward moments give the first term, plus \(\omega_a c_x=\omega_a\Lambda(L_x)\), plus one null row direction \(\lambda_x\). The first term satisfies the reflected degree-six equations by polynomial integration by parts and exact ordinary quadrature through degree fifteen; the terminal input evaluation has zero reflected multiplier. The \(\omega\)-term vanishes in the reverse tests through degree six. The remaining row multiplier has moments zero through degree six on the nine live labels, hence is \((\lambda+\nu a)\omega_a\). In particular the unknown real \(c_x\) and the two row parameters are retained.

## 2. The first three closures

Suppose \(k\le6\) distinct living seed labels have opened by the last closure in a proposed set of closures, and \(T\) is their full set. For each of those completed output pairs, let
\[
                         H_T(X)=X\prod_{z\in T}(X-z).
\]
For any \(p\) divisible by \(H_T\) of degree at most seven, every seed input before any of the considered closures is zero. Therefore on these outputs \(I_a(p)\) is proportional to \(U(a)\), with the same proportionality factor for every such \(a\). Offseed data need not vanish; the proportionality is exactly the leftover \(-\Lambda(p)\).

For \(k\le3\), two distinct output values cannot have this property for all such inputs. Otherwise a nonzero combination of \(I_a(H_T Q)\) and \(I_b(H_T Q)\) vanishes for all \(\deg Q\le6-k\). Its signed density is a nonzero piecewise constant times \(H_T\) on the intervals from zero to those two endpoints. On the nonzero support it changes sign at most \(k-1\) times: the two outer endpoints are zeros, and any internal step is at one of the remaining roots. This applies with the usual orientation of the integrals also when one endpoint is negative. A polynomial \(Q\) with one simple root at each sign change and an appropriate overall sign gives a strictly nonzero integral, and has degree at most \(k-1\le6-k\), a contradiction.

For \(k=4,5\), the two test inputs \(H_T,XH_T\) are paid. For any two closed endpoints \(a,b\), both differences
\[
               K_7(b)I_a(X^j H_T)-K_7(a)I_b(X^j H_T),
                      \qquad j=0,1
\]
would be zero. The exact modular check below excludes this for every real admissible \(\eta\). Thus a second closure cannot occur before the sixth active label opens.

For \(k=6\), the first input \(H_T\) remains paid. Three completed endpoints would give three equal ratios \(I_a(H_T)/K_7(a)\). A second exact modular check below excludes this, so the third closure must wait until the seventh label opens. Two completions at \(k=6\) remain possible only on a finite algebraic family, also quantified below.

## 3. The last unopened living column and fourth closure

If four distinct living output labels have closed but the last living seed label \(y\) has not yet opened, then \(K_{a y}=0\) at all four output labels by strictness. The full aggregate formula, **including \(c_y\)**, implies
\[
             \frac{I_a(H_8(X)/(X-y))}{K_7(a)}
                               \quad\text{is affine in }a
\]
on those four labels: multiply the equation for this column by its scalar cardinal denominator and use \(\omega_a/B_a\propto K_7(a)\). Thus for each chosen triple of the four outputs, the determinant with columns \(K_7(a),\,aK_7(a),\,I_a(H_8/(X-y))\) vanishes. The exact norm test below excludes four such outputs for any admissible \(\eta\). Hence the fourth closure cannot precede the final living opening.

## 4. Exact symmetric norms

All norms here are products over indicated **unordered** root choices of the monic polynomial \(H_8=K_8+\eta K_7\). The factors are invariant under permutations of the chosen roots in their stated roles. With the indicated Vandermonde division the factors are polynomials in the root variables, so their products are symmetric polynomials and hence rational polynomials in \(\eta\). Their coefficients are integral at the replay prime \(4001\): the monic polynomials, primitive denominators and division by the alternating factors are defined over its local coefficient ring. Replacing \(K_7(a)\) by \(-K_8(a)/\eta\) uses the actual root equation; the replay instead uses the \(K_8\) determinants, retaining the resulting necessary factor \(\eta\). It treats \(\eta=0\) by independent dyadic interval evaluation on the simple roots of \(K_8\).

For \(k=4,5\), make pair factors \(g_0,g_1\) by substituting \(K_8\) for \(K_7\) in the two differences of Section 2, and dividing by \(a-b\). Take the norms of \(g_0\) and \(g_0+g_1\) over all \(k\)-element \(T\)'s and all pairs \(a,b\in T\). A common vanishing forces both norms zero. At large real \(\eta\), the eight roots have one diverging root \(-\eta+O(1)\) and seven finite roots tending to the distinct zeros of \(K_7\). If the diverging root is a selected endpoint, the divided factor has degree of growth at most eight (the largest term is a degree-eight \(K_8\) times an integral linear in that root, divided by their difference). If an unselected member of \(T\), growth is at most one; outside \(T\), it is bounded. Thus the degree cap is
\[
           8\cdot7\binom6{k-2}
              +\binom72\binom5{k-3}=945,\ 1330 .
\]
The exact modular interpolation reaches these degrees, and the modular gcds are respectively \(\eta^{420}\) and \(\eta^{560}\). Those are exact characteristic-zero common factors: every pair factor contains \(\eta\) by the root equation and the number of choices is respectively 420 and 560. Dividing by the forced factors leaves relatively prime modular polynomials of unchanged leading degree. It follows that no nonzero \(\eta\) is a common root in characteristic zero. The exact sample tests exclude \(\eta=0\) itself.

For \(k=6\) use \(g_0\) only. Over each unordered triple in each six-element \(T\), form the sum of its three pair squares and the sum of the same squares weighted by \(1+\) the third node not in the pair. Three equal ratios force both sums zero. When the diverging root is in the triple the growth cap is sixteen, and when elsewhere in \(T\) it is two; the squares involving it as a **weight only** have smaller growth. Both caps give norm degree \(16\cdot210+2\cdot210=3780\). The exact modular interpolants attain degree 3780 and their gcd is \(\eta^{1120}\), exactly the forced factor squared per choice. This proves the \(k=6\) assertion. For only two closes at \(k=6\) the single pair norm would have degree at most \(8\cdot105+210=1050\) and forced \(\eta^{420}\); its quotient is nonzero by the exact sample check at \(K_8\). Thus such a timing can only occur at at most 630 real algebraic parameter values (not a candidate-tableau count).

For the last-column test use a missing label \(y\) and four other roots as possible closed labels. For each triple from the four, divide the Section 3 determinant, with \(K_8\) in place of \(K_7\), by the three-point Vandermonde. This is a symmetric polynomial on the three selected output labels. Form the sum of its four squares and the sum of the same squares weighted by \(1+\) the fourth label not in each triple. Take the products over all 280 choices of \(y\) and four output labels. Both norms have forced factor \(\eta^{1120}\): there are two \(K_7\) columns, and the factors were squared.

For a diverging selected output label, the normalized determinant grows at most as \(\eta^8\): its second column grows as the ninth power of the diverging label, and another row's primitive as the first power, followed by division by the two diverging differences in the Vandermonde. If the diverging root is neither selected nor \(y\), growth is at most one. If \(y\) is the diverging root, it actually decays at least as \(\eta^{-2}\). To see the last claim, put \(\epsilon=1/\eta\). Using the monic recurrence \(K_8=(X-c)K_7-\rho K_6\), we have \(y=-\eta+c+O(\epsilon)\) and
\[
                       H_8/(X-y)=K_7-\epsilon\rho K_6+O(\epsilon^2).
\]
On the other seven roots, \(K_7/K_8=-\epsilon\), and \(K_6/K_8=-[1+\epsilon(X-c)]/\rho\). The exact rational primitive identities express \(I_X K_j\), for \(j=6,7\), as an affine polynomial times \(K_j\) plus a constant times \(K_{j+1}\). It follows that \(I_X(H_8/(X-y))/K_8(X)\) is affine through first order in \(\epsilon\). The normalized determinant is thus \(O(\epsilon^2)\). Counting the three placements of divergence bounds the two norm degrees by
\[
                           16\cdot140+2\cdot105-4\cdot35=2310 .
\]

There is also an exact factor at the inadmissible terminal-overlap parameter \(\eta_t=-81/272\), where \(y=1\) is a root. For that root branch set
\[
 Q_0=(K_8+\eta_tK_7)/(X-1),\qquad
 \eta'_t=\left.\frac{d}{dy}(-K_8(y)/K_7(y))\right|_{y=1}=-81/32,
 \qquad Q_1=(Q_0+\eta'_t K_7)/(X-1).
\]
Thus \(H_8/(X-y)=Q_0+(y-1)Q_1+O((y-1)^2)\). The exact rational identities checked by the replay are
\[
       I_X Q_0= (9/128)K_7+\frac{X-1}{8}Q_0,\qquad
       I_X Q_1\equiv (9/32)K_7\pmod{Q_0}.
\]
At any other moving root \(a\), \(Q_0(a)=(\eta_t-\eta)K_7(a)/(a-1)\). Thus \(I_a(H_8/(X-y))/K_7(a)\) is constant across those roots through first order in \(y-1\). All corresponding normalized triple determinants vanish to order at least two, and \(y-1\) has order one in \(\eta-\eta_t\) since \(\eta'_t\ne0\). Therefore the 35 quadruples with \(y\) on this branch give the exact additional common factor \((\eta-\eta_t)^{140}\). The modular norms reach degree 2310 and their gcd is precisely the product of the two forced factors. Stripping them proves coprimality of the reduced norms by degree preservation, and excludes the admissible parameters. The exact \(K_8\) sample handles \(\eta=0\).

For only three closures with seven opened labels, take the single norm of the normalized triple determinant over the 280 choices of \(y\) and triple. The same asymptotics give degree at most \(8\cdot105+140-2\cdot35=910\), with forced \(\eta^{560}\). The exact sample at \(K_8\) shows the stripped norm is not identically zero. This yields at most 350 real algebraic parameters for that early timing, again not a count of tableaux.

## 5. Reproducibility and scope

The modular replay uses FLINT in Python at the prime 4001. It evaluates the symmetric products for sufficiently many distinct field parameters, skipping repeated-root samples. At each sample the finite extension degree is the least common multiple of factor degrees of the monic input polynomial; this contains all eight simple roots. The symmetric product itself is checked to lie in the base field. Exact interpolation uses the degree caps above, checks the full computed degrees, and then checks the four precise gcds. The required rational orthogonal-polynomial and primitive identities are verified before the modular loop. The separate dyadic replay checks all sample cases at \(\eta=0\) with exact rational root brackets and interval operations.

The proof retains the extra ordinary pooled profile and its unrestricted constants until the relevant mask or missing-column equation cancels them. It does not use the fixed-Lobatto exclusion and does not rule out the original real width-26 Radau chart.
