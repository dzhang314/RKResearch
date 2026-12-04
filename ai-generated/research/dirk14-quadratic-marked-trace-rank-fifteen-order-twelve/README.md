# A quadratic relation on the weighted stages and a true rank-fifteen order-twelve DIRK

There is a real twenty-stage lower-triangular tableau with fourteen distinct abscissae carrying nonzero \(b_i f_i\), true through-eight stage rank **fifteen**, and ordinary order **exactly twelve**. The [previous rank-sixteen example](../dirk14-fourteen-mark-real-original-order-twelve/README.md) was blocked at order thirteen already by products of its low vectors. Here the low-product ranks through sizes nine, ten and eleven are 17, 18 and 20: the earlier size-ten rank-19 obstruction is genuinely removed. The first two new physical rows obey the stronger order-thirteen chronological constraints. The remaining obstruction at this particular parameter is instead at the last four physical stages; it does not apply to neighboring points of the parameterized family.

Throughout, \(h=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\), \(f=Ah\), and \(V_n\) is the span of actual Butcher weight vectors of trees with at most \(n\) vertices. Products of stage columns are entrywise. The same nine-row lower-triangular inlet as the linked example is kept; old stages 2,4 have zero output weights, and new stages are numbered 10 to 20. The five old marked abscissae are the roots of \(R\), and \(p\) is their quartic interpolant for \(f\). The four unmarked stages of nonzero weight include 0 and \(s=c_5=c_6\); the row at \(s\) with \(f=0\) is separate from the marked row at \(s\).

## Build the desired rank reduction into the quadrature

The obstruction being repaired was the independent contribution of \(f^2,cf^2\) to \(V_{10}\). It disappears if on every weighted physical stage one has
\[
 f_i^2+S(c_i)f_i=T(c_i),\qquad \deg S\le4,\quad\deg T\le8.
 \tag{1}
\]
Thus products through ten coming just from the clock and these discrepancies lie in \(P_9+fP_5+\operatorname{span}(h,h^2)\), of dimension at most eighteen. The four unmarked abscissae must be roots of \(T\). To retain scalar moments through degree thirteen and marked moments \(\sum b_i f_i^d c_i^j=0\) when \(1\le d\le3,\ j\le13-4d\), (1) requires \(T\perp P_5\) for integration on \([0,1]\). Write \(T=\kappa T_0\), where \(T_0\) is the unique combination of shifted Legendre polynomials of degrees \(6,7,8\) vanishing at 0 and \(s\) whose degree-eight Legendre coefficient is 1. All eight roots are simple and real. In ascending order they are approximately \(0,.063258,.201377,.389987,.596471,.785166,s,.990418\). For this point, take
\[
 M(x)\coloneqq x(x-s)(x-.063258\ldots)(x-.596471\ldots),
 \qquad S\coloneqq\kappa S_1-p,
 \tag{2}
\]
where the displayed decimal roots specify the isolated roots of \(T_0\), and the quartic \(S_1\) interpolates \(T_0(r)/f(r)\) at the five old marked sites.

Choose \(L,F\) of degrees at most three and seven, respectively, and set
\[
 G\coloneqq F^2+SLF-TL^2,\qquad
 f(r)\coloneqq F(r)/L(r),\qquad
 b(r)\coloneqq\frac{\kappa L(r)^2}{F(r)G'(r)}
 \quad(G(r)=0).
 \tag{3}
\]
The fourteen roots of \(G\) will be the physical marked abscissae. To produce actual real sites, (3) by itself is not enough: every root must be simple and real, all denominators separated, and the old data and all scalar moments imposed. The following interpolation accomplishes the scalar part. Set
\[
 H(t)\coloneqq\int_0^1\frac{T_0(x)}{x-t}\,dx
 \qquad (T_0(t)=0).
 \tag{4}
\]
At each of the four roots of \(T_0\) not selected in \(M\), prescribe \(F(t)=-1/H(t)\). At the other four put weight \((H(t)+1/F(t))/T_0'(t)\) on their *unmarked* physical stages.

To prove these prescriptions, let \(q\in P_{13}\). By division by \(T_0\), its integral is \(\sum_{T_0(t)=0}H(t)q(t)/T_0'(t)\). The contribution of the fourteen marked roots equals \(-\sum_{T_0(t)=0}q(t)/(F(t)T_0'(t))\): apply the sum of rational residues first to \(qL^2/(FG)\), then to \(q/(FT)\). At roots of \(F\) the two principal parts are opposite because \(G=-TL^2\) modulo \(F\); more explicitly their sum is \(q(F+SL)/(TG)\), regular at every root of \(F\). Neither function has a residue at infinity in this degree range. There is no need for the roots of \(F\) to be simple or real. Also, a root of \(M\) can coincide with a marked abscissa; those contributions go to separate physical stages. The weight prescriptions now give ordinary quadrature. From (3), the once-marked and twice-marked coefficients are \(\kappa L/G'\) and \(\kappa F/G'\); their required moments vanish by polynomial interpolation. Finally \(f^3=Tf-Sf^2\) gives the three-marked moments. This proves all 32 equations.

One transparent chart for the \(F,L\) interpolation is
\[
 F=pL+R\big[(a_0+a_1x)(x-1)+d L(1)\big],
 \quad f_\star=p(1)+R(1)d.
 \tag{5}
\]
The old five marks are automatic. Impose \(f_\star(f_\star+S(1))=T(1)\) to make 1 the last, marked abscissa. For a fixed \(\kappa,d\), (4) gives four linear equations on the four coefficients of \(L\) and \(a_0,a_1\). This leaves two shape parameters before the requirements on genuine stage outputs.

## Pay the first two chronological constraints on the true eighth profiles

The old inlet's through-seven column span is \(P_6+fP_2+\operatorname{span}(h,h^2)\); its nine independent basic columns can still be used as decoder coordinates. The three other inputs, zero on all old rows, have expressions \(P_j+fQ_j\) from equation (3) of the linked rank-sixteen seed. For their unary outputs, simply making all prescribed moments agree does not ensure that row 10 depends only on the first available evaluation and that row 11 depends only on the first two.

We need a row annihilating the low through-ten products and zero at the final coordinate. On the eighteen weighted coordinates such a row is, up to normalization,
\[
 \rho_i\coloneqq b_i\left[K(c_i)-K(1) f_i/f_\star\right]
 -\begin{cases}\displaystyle\int_0^1 K(x)L_{c_i}(x)\,dx&
     \text{if \(i\) is one of the four unmarked measured stages},\\0&\text{otherwise},\end{cases}
 \qquad K\coloneqq T_0/M .
 \tag{6}
\]
Here \(L_m\) is the cardinal polynomial for the four measured nodes, not the polynomial \(L\) in (3). Set both zero-weight coordinates of \(\rho\) to zero. For a clock polynomial of degree at most nine, division by \(M\) reduces the \(K\)-weighted ordinary quadrature to those four cardinal weights: the quotient term is \(T_0P_5\) with zero integral and zero weighted sum. The \(f\)-weighted term vanishes. The row kills \(fP_5\) as well by the once- and twice-marked moments. It is zero at the terminal site. Choose its scale to make \(\rho_{19}=b_{19}(1-c_{19})^3/6\) for the specified chronology.

For a true unary output of size eight, sufficient requirements for the order-thirteen construction are: its ordinary moments on \(P_5\) equal the scalar target \(IP_j(x)=\int_0^xP_j(t)dt\), its \(bf\)-moments on \(P_1\) vanish, and its \(\rho\)-moments on \(P_2\) vanish. The first two sets come from the order budget; the last ensures that the stage-eight output, its product with \(c\), and its product with \(c^2\) do not destroy the reserved size-ten null row.

For each input \(j\), add a combination of the degree-six and degree-seven shifted Legendre polynomials to \(IP_j\) to form \(A_j\) vanishing at 0 and \(s\). Similarly form \(D_8\) from the degree-eight shifted Legendre polynomial. Let \(B_j,V\) be the respective quartic interpolants of \(-A_j/f,-D_8/f\) on the five old marked rows. The following form, with the *same* scalar \(\lambda\) for all three inputs, automatically vanishes at all seven old weighted rows:
\[
 W_j(x,z)\coloneqq A_j(x)+zB_j(x)
  +\lambda [x^4]B_j(x)\,[D_8(x)+zV(x)] .
 \tag{7}
\]
The actual old outputs are zero; \(h,h^2\) correct the two old dead coordinates in the representation (7). Ordinary moments against \(P_5\) and once-marked moments against \(P_1\) have just the stated values by scalar exactness, Legendre orthogonality, and the first two marked moments.

For the remaining constraint, a pair of polynomials \(E,J\) of degrees at most ten and six vanishing as \(E(c_i)+f_iJ(c_i)\) at all seventeen *nonterminal* weighted coordinates is obtained explicitly. Put \(U=M(f_\star+S(1))/M(1)\), and take
\[
 E\coloneqq (FU-TL)/(x-1),\qquad
 J\coloneqq (F+SL-LU)/(x-1).
 \tag{8}
\]
Both are polynomials, including at 1. At the four measured sites \(E=0\), and at the other marked sites \(L E+F J=G/(x-1)=0\). Therefore \(\rho\) kills the values of this pair, and also every pair of respective degrees at most nine and five. To have \(\rho\) kill \(c^2 W_j\), it suffices that their leading pair be proportional to \(([x^{10}]E,[x^6]J)\); the lower powers are already killed. This gives the last scalar equation in the replay. It is the reason for the single common correction in (7), not an arbitrary fit.

On stages 10 and 11, write \(z_i=f_i\). Impose (3) at the two unknown abscissae (so the prescribed \(z_i\) each satisfy the quadratic equation and \(F(c_i)=L(c_i)z_i\)). Require the three \(W_j(c_{10},z_{10})\) to be proportional to the three \(P_j(c_{10})+z_{10}Q_j(c_{10})\), and the row of the three \(W_j(c_{11},z_{11})\) to be in the span of the first two input rows. These are two first-site minors and one second-site determinant. The necessary pivots do not vanish.

The thirteen polynomial equations are thus: one terminal equation, four quadrature interpolations, two equations at each new site, the three chronological equations, and the one leading-pair equation. In order, the variables are \(c_{10},c_{11},z_{10},z_{11},\kappa,\lambda\), four ascending coefficients of \(L\), \(a_0,a_1,d\). Their Jacobi determinant in the precise row order in the replay lies in \((-4.301,-4.300)10^{-40}\). A direct contraction on radius \(10^{-82}\) has center displacement \(<2.2\cdot10^{-96}\) and sup-norm Lipschitz constant \(<4\cdot10^{-66}\), using the upper endpoints for every coordinate and row. This establishes a genuine real algebraic solution. Its first two new clocks are approximately .851553375970 and .801987040457. The remaining sites are specified by sign-isolated simple real roots. All fourteen sites have separation \(>.00594\), all eighteen nonzero output weights have absolute value \(>.000929\), and all fourteen \(|b_i f_i|>1.319\cdot10^{-7}\).

## A lower-triangular tableau, not just a signed quadrature rule

The first three available input rows for \(P_j+fQ_j\) are independent. After rows 10 and 11, (7) is therefore attained by solving three linear equations on earlier-or-current columns. For each new row the old nine-coordinate inverse realizes the basic unary outputs; their discrepancies on the weighted stages are the same low polynomials in \(f\) as in the pinned inlet. Use the final two rows to make \(\mathbf b^\top A=\mathbf b^\top(I-C)\) and \(\mathbf b^\top(I-C)A=\mathbf b^\top(I-C)^2/2\) globally. This respects (7) and all basic inputs by the zeroth and first ordinary moments and scalar integration by parts. Consequently genuine profiles through seven have their low scalar-plus-\(f\) form. A non-unary profile of size eight is in \(P_7+fP_3+\operatorname{span}(h,h^2)\). In (7), each unary profile is in the very same space plus **one** new direction: the two leading coefficients are proportional to the same pair for all three \(j\). Hence the actual \(V_8\) has dimension at most fifteen. The fourteen base columns and the first of the three actual unary outputs have a first-fifteen-coordinate determinant in \((9.462,9.463)10^{-40}\), giving equality.

Apply the [five-row order-twelve repair](../dirk14-fourteen-mark-real-original-order-twelve/README.md), this time using (6), not a multiple of \(bf(1-c)\), for the desired residual \(d_2^\top=\mathbf b^\top(I-C)^2A-\mathbf b^\top(I-C)^3/3\). It already has the forced last two coefficients. It kills non-unary products through nine by (1), (6), and the construction of (7). The last three receivers set \(d_2=\rho\) without changing either complete adjoint or the profiles through eight. The last five receivers then make \(d_3\) and \(\rho^\top A\) vanish on \(V_8\), preserving all three preceding adjoints. The first-fifteen minor and terminal five-by-five matrix furnish actual solvable corrections. As before these updates vanish on \(V_7\), so the earlier profiles are not changed by their own repair. It follows that \(d_2\) kills all of \(V_9\). Moving a unary factor to its root polynomial by integration by parts now proves the ordinary order-twelve conditions: a size-eight branch retains its ordinary and once-marked moments, and for larger branches the largest required residuals are \(d_2|_{V_9}\) and \(d_3|_{V_8}\). Products of smaller branches use the scalar and marked moments already proved. These identities are exact independently of the numerical replay.

All 7,813 true elementary weights through order twelve are replayed, as are the actual equations defining \(c,h,f\), the two full adjoints, the complete \(d_2\) row, the two remaining annihilator identities, and all admissible order-thirteen-budget ordinary and once-marked moments on true profiles through eight. A literal size-thirteen tree has positive residual in \((1.0125,1.0126)10^{-5}\). The full tableau and weights are available as A12 and w.

## Why the next gate is at the terminal stages

This last assertion fixes the scalar data, the through-eight physical profiles, the first two new rough rows, and the final marked site at 1, while permitting the remaining eight nonterminal new weighted stages to be ordered arbitrarily with their profile data. It is not a no-go theorem for the complete moving family.

For \(n=9,10,11\) consider the true columns \(P_{n-1},h,h^2,fP_{n-5}\). At size nine append \(cW_1\). Exact first-coordinate minors give ranks \(17,18,20\), respectively. At size ten their annihilator is spanned by \(\ell^\top=\mathbf b^\top\operatorname{diag}(f)\) and \(\rho^\top\). At size nine the corresponding space is spanned by \(\ell,\rho,\rho(1-c)\): the first two are zero on all the displayed columns; the third is zero there by (7)-(8) and the \(\rho c^2W_1\) condition. Independence follows from the nonzero terminal \(\ell\), zero terminal \(\rho\), and nonzero \(\rho\) on distinct clocks.

In an order-thirteen completion the full size-eleven span forces \(d_0=d_1=0\) globally. The residual \(d_2\) lies in the size-ten annihilator and has last entry zero, so is a nonzero multiple of \(\rho\); its penultimate coefficient is forced to be \(b_{19}(1-c_{19})^3/6\). Similarly both \(d_3\) and \(\rho^\top A\) lie in the displayed size-nine annihilator and have zero terminal coefficient; thus both are affine functions of \(1-c\) times \(\rho\).

Take the three nonterminal sites immediately preceding the endpoint, with \(y_i=1-c_i\). Interpolate the cubic \(P\) with \(P(0)=0\) and \(P(y_i)=\rho_i/b_i\) at these three sites. Lower triangularity means that in each of those three columns \((\rho^\top A)_i\) equals \((\mathbf b^\top P(I-C) A)_i\), since only those rows and the endpoint are available. The already fixed first through third adjoint residuals then imply that \(\int_0^{y_i}P(u)\,du\) is an affine function of \(y_i\) times \(P(y_i)\), with the same affine function at all three sites. This condition is homogeneous in the normalization of \(\rho\). For all 56 subsets of three of the eight remaining sites the determinant of the three columns \(P(y_i),y_iP(y_i),\int_0^{y_i}P\) has absolute value \(>3.57\cdot10^{-25}\) in the fixed replay normalization. No reordering of these same sites by itself repairs this order-thirteen obstruction.

Run the replay with Python, python-flint and SymPy; the source and all nested data are hash-pinned. No improved general DIRK stage bound or Lean certificate is claimed.
