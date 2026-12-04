# Strict real order eleven from the F5 exterior-clock rank-one continuation

There is a **strict real 19-stage explicit Runge–Kutta tableau of order eleven** in the dense-three \(5+14\) layout, using the exterior second honest clock and zero score on the old endpoint. The actual first five rows are classical RK4 and its evaluation stage, not a padded copy of the older F7 replay. The code `erk12-f5-exterior-rank-one-order11-20261204.py` certifies a real six-variable fixed point and checks all **3,047 original rooted weights** through order eleven using both the normalized and original unscaled recursions. The actual order-twelve bush has normalized residual \(+4.0053507833596954\cdot10^{-7}\), so it is not an order-twelve method. No unrestricted ERK11 or ERK12 bound improves.

## Allocation and exact finite system

Use the already certified exterior rank-one low core: scored honest primitive errors obey \(U=\kappa L\), and the second honest reflected clock is \(x=-b/(2(1+b))\). The old endpoint stage still feeds the decoder but its scalar endpoint mass is wholly retained on the live terminal. The real solution has \(a=0.24095118566722604\), \(b=0.3272317906398504\), \(x<0\), terminal score \(0.001949648245619566\ldots\), and nonzero \(\alpha=0.01709876203475123\ldots\).

Two extra scalar coefficients \((u,v)\) are used in the actual 13-label quadrature. At a scalar node \(s_i\), the perturbation of its degree-twelve cardinal weight is \((u+v(s_i-1/2))/P'(s_i)\). It has precisely zero moments through degree ten. Its degree-eleven reflected moment is \(v\); this also gives the rational-polynomial explanation of the size-twelve bush residual without a cancellation-prone independent calculation.

A new exact third cofactor direction is used for \(N=\nu B\):
\[
 N=\bigl(\beta(T-v_*)-\gamma\rho_*\bigr)\nu+\gamma D_3,
 \qquad \rho_*=-a v_*^2/2,
\]
where \(v_*\) is the last nonterminal reflected clock. This relation is not assumed for all tableaus. The two last causal columns determine \(\beta\) after \(\gamma\) is chosen, and the next column determines the remaining quadratic coefficient of \(\nu\) by one linear equation. The fourth late-column moment matrix uses the additional row \(\nu_i/\lambda_i-\gamma T_i^3\); its right side is \((\beta(T_j-v_*)-\gamma\rho_*)\nu_j-\gamma\lambda_jT_j^4/4\). This ensures the actual \(N\) identity while keeping the original pure \(D_0,D_1,D_2\) weights. The \(\nu,D_3\) cofactor polynomials are constrained to vanish at reflected zero, paying the \(JK\) boundary terms in the low rank-one honesty reconstruction.

The 77 named linear rows include the rank-one core and the necessary size-six marked rows, and leave one free weighted entry. The homogeneous variation leaves \(L=B e_r\) unchanged: its first three entries are fixed by the literal one-, two- and three-donor honesty pivots; the last nine weighted entries are fixed by \(1,T,\ldots,T^5,\nu/\lambda,T\nu/\lambda,D_3/\lambda\). These same weighted rows prove the rank-one honesty relation by recovering its last nine residuals. Thus the extra tableau control is determined by the literal linear \(\nu T B L=0\) equation, leaving these six scalar gates:
\[
 \nu T^2 L=0,\quad D_3 T L=0,\quad D_3 B\,EJK=0,\quad
 \sum_i\lambda_i L_i^2=0,\quad D_3 B L=0,\quad D_4 L=0 .
\]
Here \(D_4 EJK=\nu T B EJK=0\) were already imposed in the linear solve. All pivots are checked independently over the contraction box. The fixed-derivative contraction has radius \(10^{-122}\), derivative norm below \(4.38\cdot10^{-62}\), and center correction below \(4.22\cdot10^{-154}\). The stored decimals are the exact rational gauge choices and a starting point; the proof of existence is not a declaration that those approximations solve the equations.

## Why these gates determine original order eleven

Write \(V_j=EH_j+\mathbb R e_r\) for \(j\ge5\). Up to actual source grade eight, a rooted tree has at most one child of size at least four. A normalized compensated weight therefore has an endpoint-vanishing ordinary polynomial component, and the operations \(B\) and \(T\)-multiplication of a smaller compensated weight. This gives
\[
\begin{array}{c|l}
6&V_6+B V_5\\
7&V_7+B V_6+TB V_5+B^2V_5\\
8&V_8+B V_7+TB V_6+T^2B V_5+B^2V_6+BTB V_5+TB^2V_5+B^3V_5 .
\end{array}
\]
These are inclusions for the actual source spaces, not heuristic compressed moment counts. The extra term from the terminal mirror difference is absent at the grades in this induction: its coefficient multiplies a previously equal signed pair. The polynomial correction from the dense decoder vanishes at both endpoints because the old fifth row is the decoder integral.

The linear rows and six gates make \(\nu\) annihilate the grade-eight space, \(D_3\) the grade-seven space, \(D_4\) the grade-six space, and \(D_5\) the grade-five space. For \(\nu B^2,\nu BTB,\nu B^3\) use \(N\) as the explicit linear combination of \(\nu,T\nu,D_3\) above. The \(V_5\) input reduction uses
\[
 B EK=\kappa L+EJK-JK(a)e_r,\quad
 B EQ'=-EQ+Q(a)e_r,\quad
 B E(TQ)'=-E(TQ)+\alpha L+aQ(a)e_r .
\]
The new \(JK\) terms are specifically paid; they do not disappear simply because the old endpoint score is zero. The remaining \(D_6(EQ')\) identity is scalar integration by parts using the already earned exact degree-ten quadrature. These checks pay all roots with one large child by the actual adjoint identity, including every single-error term of a mixed root.

At order eleven the possible two-large-child sizes are \(4+4,4+5,4+6,5+5\), with admissible smaller children. A size-four primitive error occurs only at the signed rough pair, where the relevant primitive errors are matched and cancel. The \(5+5\) primitive products reduce to the signed square of \(L\) on the scored receivers by rank-one honesty; that exact zero is separate from the marked single-error cancellations. No three-large-child case fits below order twelve. Thus every original rooted equation through eleven follows exactly, and the two original recursive replays serve as a separate check of the bookkeeping.

The strict order-eleven conclusion is over the real numbers. The companion rank-77 rational reference audit is `erk12-f5-exterior-rank-one-continuation-rank-20261204.py`.

A literal paired-profile audit also finds the first separation of the two signed copies at grade ten. Turning off their terminal transmission changes an original order-eleven unary elementary weight in the normalized recursion by approximately \(-1.53729495493851\cdot10^{-5}\). The zero-score old endpoint has a nonzero forward column and is not a removable stage.