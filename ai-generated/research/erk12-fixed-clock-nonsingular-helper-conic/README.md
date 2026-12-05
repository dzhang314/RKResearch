# A nonsingular third tap and its full fixed-clock cofactor conic

The third honest row has a genuinely free tap that controls its size-four primitive error. This opens a different inlet from the singular third-tap construction. With the fixed early clocks below, the actual fourth-row compatibility is a conic in the two free quadratic-cofactor coefficients. Two explicit real points give literal fourth and fifth honest rows, with a nonzero tap into the silent helper. Nevertheless, no guarded point of the **whole conic** yields order twelve in this specific architecture. The exclusion permits the free helper kernel tap and covers the exceptional rank-five fibers separately. It does not change an unrestricted stage-count bound.

## Physical layout and exact early freedom

Use reflected clocks \(T=1-X\) and normalized original Butcher weight vectors
\[
 \boldsymbol\Psi_t\coloneqq (t!/|t|)\boldsymbol\Phi_t(A).
 \tag{1}
\]
The three old rows are the two Heun rows and an evaluation of their output. They decode old-stage values with \(D(X)=(1-X,3X(1-X),3X^2-2X)\). The physical order is: these three rows; one rough row at \(a=19/35\); three honest rows at
\[
 b=\tfrac15,\qquad x=\tfrac25,\qquad y=\tfrac13;
\]
one output-silent helper at \(h=3/5\); the fourth honest row at \(z=7/10\); eight further honest rows; the rough mirror; and the retained endpoint at \(T=0\). This is a 19-stage layout. The twelve honest clocks are distinct and avoid \(0,1,a,h\), all Jacobi roots and all poles of the cofactor. Let \(H\) be their monic nodal polynomial, and let \(J_5\) be the monic degree-five Jacobi polynomial for \(T(1-T)\).

The strictly lower raw matrix \(B\) excludes the mirror. Its input \(\mathbf S_t\) is the raw vector minus the decoded old values. The actual primitive is the old decoder integral plus \(B\mathbf S_t\), except for the described mirror and endpoint adjustments. The rough row of \(B\) is zero, the mirror primitive subtracts \(\boldsymbol\nu^\top\mathbf S_t\) from the rough primitive, and the rough and mirror weights are \(1,-1\). The retained row adds \(-a/\lambda_0\) times the mirror evaluation minus the rough evaluation, with \(\lambda_0\) its nonzero weight. The helper has zero output weight and zero \(\nu\), but its donor is not discarded. The old scalar score is supported at \(T=1\).

Write \(Jf(T)=\int_T^1 f(u)\,du\), \(K(T)=T(T-1)\), and take \(X_K\) to equal \(JK\) off the rough row, with zero rough value. Require the usual lower primitive identities \(BK=JK\) and \(B(TK)=J(TK)\) at the honest, helper and retained rows. The size-four primitive error direction is \(\mathbf U=B X_K-J^2K\); set \(U_h=1\) and allow an arbitrary actual kernel tap on the helper row, preserving the three lower targets. On honest rows require
\[
 R(T)\coloneqq T^2+r_1T+r_0,\qquad
 \mathcal W(T)\coloneqq J_5(T)/R(T),\qquad
 U_i=\mathcal W(T_i)F_1(T_i),\quad
 Z_{t,i}=\mathcal W(T_i)F_t(T_i)\quad(|t|=5).                         \tag{2}
\]
Here \(\mathbf Z_t\) is the actual size-five primitive error, \(F_1\) is affine, and \(\deg F_t\le2\). The retained errors are zero. Do not impose the honest trace at the helper. Require coprimality of \(R,J_5\).

The actual \(x\)-tap in the \(y\)-row changes \(U_y\) with nonzero response \(\xi\); this differs from the chart with \(x=15/43\). Solving the two lower quantities gives a particular row and a one-dimensional null direction, so the free tap is \((\mathcal W(y)F_1(y)-U_y^{\,0})/\xi\). Multiplying the \(y\)-donor column by \(R(y)\) clears its only variable denominator. The true size-five errors read at \(y\) are affine in this tap; multiplying them by \(R(y)\) therefore makes their cofactor interpolation data linear in the homogeneous coefficients of \(R\). Multiplying the fourth-row target by \(R(z)\) clears its target denominator as well. The nine literal size-five conditions, together with the three lower targets, yield the conic
\[
 \begin{split}
 0={}&1448589870261160r_0^2+606259303841062r_0r_1
       +47149287055789r_0\\
   &+37979823669364r_1^2-28708510780954r_1-14224796432184 .
 \end{split}                                                        \tag{3}
\]
The rank-five solve and both nonzero consistency residuals are computed on actual rooted profiles. No projected equation is used as sufficient without checking the others.

For \(r_1=-1\) the two real roots of (3) give literal fourth rows and nonzero helper taps. The first six raw donors have rank six on the relevant lower input space. The replay assembles the actual fifth honest row at \(9/10\) at both embeddings and checks the nine original primitive targets. It also constructs the generic lower row on the conic and checks all original size-five target identities after clearing the prescribed denominator. These are local feasibility results, not a full order certificate.

## Necessary order-twelve pairings

Assume scalar quadrature through degree eleven and the genuine first marked adjoint
\[
       (\boldsymbol\lambda^\top T)B-\boldsymbol\lambda^\top T^2/2
                      =-a\boldsymbol\nu^\top .                      \tag{4}
\]
As in the silent-helper cofactor chart, the honest masses are
\[
 \lambda_i=-\frac{c_*R(T_i)d(T_i)}{T_iJ_5(T_i)H'(T_i)},\qquad
 \nu_i=\frac{c_*R(T_i)}{H'(T_i)},\qquad
 d(T)=TR(T)q_1(T),\quad \deg q_1\le1,                               \tag{5}
\]
with \(c_*\ne0\), \(d\) coprime to \(J_5\), and \(\nu\) zero at the rough row, helper and retained row. The scalar rough and helper entries of \(\boldsymbol\lambda\) are zero. In particular the multiplier \(q_1\) cannot be zero. No further adjoint identities are assumed.

The first marked primitive residual equals one half the reflected-square profile residual plus \(a^2/2\) times the mirror profile minus the rough profile. In fact, integration in the two orders gives the profile term; the mirror primitive contributes \(a\boldsymbol\nu^\top\mathbf S_t\), which cancels (4); and the endpoint correction is multiplied by its zero clock. Adding leaves to the original trees realizes both residuals by order conditions with at most \(|t|+2\) vertices. Applying this to a unary extension of a tree \(u\) proves \(\boldsymbol\nu^\top\mathbf S_u=0\) through \(|u|=9\) if the method has order twelve. At a size-six original primitive error \(\mathbf E_t\), this yields
\[
 (\boldsymbol\lambda^\top T^j)\mathbf E_t=0\quad(0\le j\le5),\qquad
 (\boldsymbol\nu^\top T^j)\mathbf E_t=0\quad(0\le j\le2).
                                                                    \tag{6}
\]
For the first family use original roots with child \(t\) and up to five leaves, since the rough and mirror primitives agree on \(t\). For the second use \(\boldsymbol\nu^\top\mathbf S_u=0\) with child \(t\) and zero, one or two leaves; the scalar and decoder terms have degree at most eight, which the numerator \(c_*R/H'\) annihilates.

The actual size-four child with seven leaves has a nonzero highest error moment if \(q_1\) is linear and \(F_1\) is nonconstant: the honest masses \(\lambda_i\mathcal W(T_i)=-c_*R(T_i)q_1(T_i)/H'(T_i)\) then give a degree-eleven numerator with nonzero leading coefficient. At the zero-\(F_1\)-slope exceptional projection, all nine size-five \(F_t\) still have genuine quadratic terms. A size-five child with six leaves gives the same nonzero moment there. Each is an original order-twelve root; polynomial quadrature, rough-pair cancellation and the stated honest error shape justify the deductions. Thus \(q_1\) must be constant throughout the guarded conic.

Take \(H_s\) over the first five *physical* honest clocks, and \(H_\ell\) over the other seven. Choose
\[
 P_4\coloneqq[H_\ell/d\bmod J_5],\qquad
 Q_2\coloneqq(P_4d-H_\ell)/J_5 .
                                                                    \tag{7}
\]
Here \(\deg Q_2\le2\) because \(d\) has degree three. The row \(\boldsymbol\lambda^\top T P_4+\boldsymbol\nu^\top Q_2\) annihilates every \(\mathbf E_t\) by (6), vanishes at the seven complementary honest clocks and the three zero coordinates, and equals \(-c_*/(\mathcal W(T_i)H_s'(T_i))\) at the first five. Consequently the fourth divided difference of those five values of \(E_t/\mathcal W\) vanishes: they must fit a cubic.

## The original fifth-clock obstruction and the denominator

Let \(s\) be the fifth physical honest clock, \(H_4\) the product of the first four factors, and \(F_t^{(4)}\) the cubic interpolant of the original size-six cofactor errors there. When the six-source minor is nonzero, the lower primitive targets determine the literal row at \(s\), and the necessary extrapolation is
\[
        \eta_t(s)\coloneqq
        \frac{R(s)E_t(s)-J_5(s)F_t^{(4)}(s)}{H_4(s)}=0.              \tag{8}
\]
The two original nonunary columns \(0,7\) in the replay are independent of the helper kernel tap. Their quartics have no common root at either calibration point \(r_1=-1\). For the full conic, the resultant is computed in the degree-two extension in \(r_0\) over \(\mathbb Q(r_1)\). Its norm numerator has irreducible factor degrees \(2,8,18\), with respectively \(2,8,14\) real roots. The only parameter denominator of the two quartics and their resultant is an irreducible cubic \(G\). The actual raw six-source determinant is checked separately: its numerator has projection factors of degree one and three. The degree-one projection is on a pole of the raw expression and therefore is not a physical rank drop. The degree-three projection is \(G\).

On the degrees \(2,8\) resultant fibers, the exact fifth-clock gcd is linear and gives \(R(s)=J_5(s)=0\), which is forbidden. For degree \(18\), write the resultant as \(p+q r_0\) in its quadratic-coordinate basis. The reduction at \(101\) with \(r_1=96\) has \(q\ne0\) and gives \(r_0=88\), so the exact candidate lies on the unique \(r_0=-p/q\) branch. At this reduction both quartic degrees are retained and the gcd is linear, giving \(s=14\). This proves the exact gcd also has degree one: its resultant is zero and the reduced Sylvester rank bounds the characteristic-zero gcd degree from above. The degree-one subresultant gives the same root under reduction. The two actual unary size-six affine-tap constraints, columns \(11,13\) zero-based, then reduce to rows \((67,95)\) and \((15,4)\), determinant \(55\bmod101\). All divisions used in this specialization are guarded. Therefore the characteristic-zero determinant is nonzero, and no real helper tap can meet both original unary equations.

At the three real roots of \(G\) the conic has two distinct \(r_0\) branches. On one branch the actual source rank drops to five. The first five donors still have rank five. The literal next-row compatibility gives a degree-seven polynomial in \(s\) and leaves the \(z\)-tap free. Equating the two original nonunary extrapolations and eliminating that actual sixth-donor tap leaves a common factor of degree four, all of whose roots are forbidden fifth clocks. The other conic branch has rank six and can be solved directly without the singular generic inverse; the original common factor again has degree four and is completely removed by the same clock guards. This covers the true denominator exception rather than treating division as reversible there.

## Replay

Run with Python 3 and SymPy:

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
python3 -B replay.py | cmp - replay.expected.txt
~~~

The arithmetic is exact and the local construction is independent of any assumption of order twelve. The two anchors are not asserted to extend to a full ordinary scheme. No claim is made about a different early clock, a helper with nonzero scalar or mirror mass, coincident Jacobi clocks, or general 19-stage methods. The result is not a Lean formalization.
