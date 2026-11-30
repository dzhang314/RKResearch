# Fixed two receiver clocks exclude first-Beta 11 in the signed two-mode chart

This is a scoped necessary-condition obstruction, not a real order-twelve stage bound. It concerns the [actual two-paid-mode ingress](../erk12-beta-virtual-five-two-paid-phase/README.md) with \(x=3/20,\ \zeta=51/100,\ e=1/2\), 19 precursor rows and the final two precursor clocks fixed, chronologically, at \(b=49/50,t=19/20\). The nine ordinary live precursor clocks are distinct from each other, \(0,e,x,1,\zeta\) and the six reference atoms. The first eleven rows and the two-mode profile are held as in the ingress, and the actual through-six profile has rank thirteen on the appropriate early donor set, as certified on the [first-Beta-nine fixture](../erk12-beta-virtual-five-two-paid-phase-nine/README.md). The six-atom quadrature mechanism (disjoint atoms, nonzero reserves, ordinary nodal gates, and phase split) is retained, but all earlier ordinary clocks can move as far as these hypotheses permit. No restriction on the two unknown receiver clocks' signs or interval \([0,1]\) is used except the stated active-site and collision guards.

In this chart an ordinary order-twelve endpoint with actual \(bA=p\) would require true first-Beta through eleven. The assumptions alone imply that at the fourth-last live ordinary receiver this is impossible: all three regular real third-last branches fail the two simultaneous necessary equations. Moving either of the final two clocks, or changing the actual profile, is not excluded.

## Actual null rows, not a nominal high-order assumption

Use the same normalization \(F_\bullet=\mathbf1,\ F_{[u_j]}=\prod_j |u_j| A F_{u_j}\), and \(T_j(X)=\int_X^1 (1-v)v^{j-1}dv/(1-X)\). If \(p\) pays first-Beta through eleven then for \(0\le j\le4\),
\[
       W_j=(p C^j) A-pT_{j+1}(C)
          \quad\text{annihilates }\mathcal{V}_{10-j}.
\]
Indeed \(C^j A F_u\) is the actual normalized root with child \(u\) and \(j\) extra leaves, after dividing by \(|u|\). The powers in \(T_{j+1}F_u\) are actual roots obtained by adding leaves to \(u\) itself. Their targets agree by ordinary Fubini with density \(1-X\); the largest size tested is at most eleven. In particular \(S=W_0\) kills actual through ten, so \(SA\) kills through nine by unary attachment, and \((SC)A\) kills through eight by attaching a leaf alongside the unary child.

The grade-six physical model has arbitrary values on the five early rough axes and an eight-dimensional nominal-polynomial plus two-mode part (six nominal coefficients and two genuine coefficients). Full rank thirteen implies that those five axes can be tested individually. It also lets us test the two actual raw linked modes \(h,k\), with \(h=(C-\zeta)k\). For rows annihilating \(\mathcal{V}_n\), \(8\le n\le10\), the five old rough coefficients are therefore zero. On the twelve distinct raw scalar nodes \(0,e,x\) and the nine ordinary sites, ordinary power tests \(C^j,\ j\le n-1\), force the aggregate weights to have the form
\[
          \frac{P(c_i)}{N_{\mathrm{raw}}'(c_i)},\qquad
               \deg P\le 11-n .
\]
The three physical family weights have a free linear moment in \(u=(t-1)/2\) beyond their aggregate weight at \(e\). Let its discrepancy from the continued \(K(e)\) phase be \(\epsilon\). Since \(\deg P+\deg H\le8\), the \(h\) test forces \((e-\zeta)\epsilon=0\). The \(k\) test then forces \(P(\zeta)=0\): divide \(P(X)H(X)/(X-\zeta)\) into its degree-at-most-seven polynomial part and its single nonzero-denominator residue, using
\[
          \sum_i\frac{1}{(c_i-\zeta)N_{\mathrm{raw}}'(c_i)}
                    =-\frac{1}{N_{\mathrm{raw}}(\zeta)} .
\]
Here \(H(\zeta)\ne0\). Thus \(P=(X-\zeta)Q\) with \(\deg Q\le10-n\), and the family uses its aggregate at the matching phase \(\delta=K(e)\), up to one \(\Theta\) coordinate. The latter has zero constant and first parameter moments; because the three literal family rows are affine in \(u\), \(\Theta A=0\). It has no entries on the terminal ordinary columns. These deductions apply to all five null rows \(W_0,W_1,SA,W_2,(SC)A\) with \(n=10,9,9,8,8\) respectively.

Write \(N\) for the nine-site ordinary nodal and \(R_6=(X-e)H(X)\) for the six reference atom nodal. The finite functional \(\Lambda\) has all six nonzero reference weights \(\lambda_\nu\). Its gates \(\Lambda(X^jN)=0,\ j=0,\ldots,4\), force the six values \(\lambda_\nu N(r_\nu)\) to be a common nonzero scalar times \(1/R'_6(r_\nu)\). Thus
\[
          p_i \ \text{is proportional to}\
            \frac{(1-c_i)(c_i-\zeta)^2}{R_6(c_i)N'(c_i)}
                    \quad\text{at every ordinary live }c_i ,
\]
by the cardinal formula and simple partial fractions. Also \(N_{\mathrm{raw}}=X(X-e)(X-x)N\). Since \(S\) has degree one aggregate numerator \(Q(X-\zeta)\) with \(Q\) constant, its physical ratio on the terminal ordinary sites is necessarily
\[
          r(X)=\frac{S_i}{p_i}\bigg|_{c_i=X}
            = k\,\frac{H(X)/X}{(X-\zeta)(1-X)(X-x)} .
\]
The last-column rule \(r(t)=-T_1(t)\) determines the nonzero constant \(k\); in particular the hidden \(\Theta\) cannot evade it. The five required physical adjoint equations, restricted to ordinary columns, are therefore
\[
 \begin{split}
        pA &= pT_1+S,\qquad pCA=pT_2+SL,\qquad SA=SP,\\
        (p C^2)A&=pT_3+SQ_2,\qquad (SC)A=SR_2 ,
 \end{split}
\]
where \(L,P\) are affine and \(Q_2,R_2\) have degree at most two. These are derived necessities in the stated actual chart, not the stronger chosen right-hand sides of the first-Beta-nine solver.

## Triangular receiver gates

At last two columns \(t,b\), strict triangularity fixes \(L(t),L(b),P(t),P(b)\). At third last \(a\), use \(u_j=p_j A_{j,a}/p_a\), with \(j=b,t\). Its first two rows require
\[
  u_b+u_t=T_1(a)+r(a),\qquad
  b u_b+t u_t=T_2(a)+r(a)L(a).
\]
Thus its third row \(r(b)u_b+r(t)u_t=r(a)P(a)\) is a single rational gate. Removing the excluded collisions \(a=b,t\) and nonzero pole denominators leaves the irreducible cubic
\[
  7560697738572395095970X^3
 -11681629517068932795619X^2
 +4903198539302538484128X
 -492777300578347508629 .
\]
All three real roots are separately bracketed, near \(0.147214,0.485017,0.912816\). The exact last-three receiver matrix with rows \(1,C,r\) is invertible in that cubic field, hence at every embedding. The known columns \(a,b,t\) determine \(Q_2,R_2\) by quadratic interpolation. At a fourth distinct live ordinary column \(z\), solve the three rows \(1,C,r\) on the actual three later stages. Applying the two further rows \(C^2,rC\) to that forced solution and comparing the two targets gives two necessary rational equations in \(z\).

The exact replay clears only the explicitly guarded \( (z-\zeta)(1-z)(z-x)\), then divides the two numerators by the collision nodal \((z-a)(z-b)(z-t)\). Both remainders are cubic; their exact gcd is one in \(\mathbb Q[a]\) modulo the irreducible cubic above. This eliminates all remaining real fourth clocks for every oriented \(a\). No assumption about signs of the tableau coefficients is made. Repeated terminal clocks, a zero ordinary \(p\) at any of these last four sites, a quadrature/reference collision, or failure of the physical \(\mathcal{V}_6\) rank are outside the stated regular chart and are not eliminated by this computation.

## Replay

With the sibling two-mode packets available and Python 3, SymPy and python-flint installed:

~~~sh
python3 -B tail11.py
sha256sum -c MANIFEST.sha256
~~~

The output real brackets are diagnostic; the elimination itself uses exact rational polynomial identities and a field gcd.
