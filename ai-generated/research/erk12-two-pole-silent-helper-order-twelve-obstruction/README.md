# A live silent helper in the two-pole Heun construction

Moving the fourth honest clock gives a real 19-stage architecture with a genuinely used, output-silent helper. Its original size-five forward conditions and a separate real scalar and late-column construction are feasible. Nevertheless, the architecture described below cannot have order twelve. The obstruction includes both degrees of the remaining scalar multiplier, permits an arbitrary helper kernel tap, and imposes no ansatz on the higher adjoints. It does not give a bound for arbitrary 19-stage methods.

## The physical layout and its hypotheses

Use the reflected clock \(T=1-X\), with \(X\) the usual stage abscissa. In physical order take the three Heun rows, a rough row \(a=19/35\), three honest rows at
\[
       b=\tfrac15,\qquad x=\tfrac{15}{43},\qquad y=\tfrac{127}{491},
\]
a helper at \(T=1\), the fourth honest row at \(z\), eight further honest rows, a mirror at \(a\), and the retained endpoint at \(T=0\). The twelve honest clocks are distinct and avoid \(0,1,a\), the roots of \(J_5\), and the roots of the quadratic \(R\) used below. Here \(J_5\) is the monic degree-five Jacobi polynomial for the weight \(T(1-T)\). Require \(R\) coprime to \(J_5\).

For each original tree, normalize its weight vector by
\[
 \boldsymbol\Psi_t\coloneqq\frac{t!}{|t|}\boldsymbol\Phi_t(A).
 \tag{1}
\]
The three Heun rows decode via \(D(X)=(1-X,3X(1-X),3X^2-2X)\). If \(\mathbf S_t\) is the vector of raw values minus the decoded old-stage values, then the raw primitive is the integral of the decoder plus \(B\mathbf S_t\), where \(B\) is strictly lower triangular and excludes the mirror. The rough row of \(B\) is zero. The mirror has weight \(-1\), the rough row has weight \(1\), and the mirror primitive is the rough primitive minus \(\boldsymbol\nu^\top\mathbf S_t\). The retained row adds \(-a/\lambda_0\) times the mirror evaluation minus the rough evaluation, with \(\lambda_0\) the nonzero retained weight. The helper has **zero output weight and zero \(\nu\)**. The old scalar score is supported at the origin. Write \(\boldsymbol\lambda\) for the raw scalar weights; its rough coordinate is zero. Assume scalar quadrature through degree eleven and the actual first marked adjoint
\[
  (\boldsymbol\lambda^\top T)B-\boldsymbol\lambda^\top T^2/2
        =-a\boldsymbol\nu^\top.                                    \tag{2}
\]

Write \(Jf(T)=\int_T^1f(u)\,du\), \(K(T)=T(T-1)\), and take the raw input \(X_K\) equal to \(JK\) off the rough row and to zero at the rough row. The first two honest primitive identities are \(BK=JK\) and \(B(TK)=J(TK)\). The third primitive error is \(\mathbf U=B X_K-J^2K\). At the first honest row only \(a\) is available as a raw donor. At the second only \(a,b\) are available. These literal rows are determined by the two first equations. At \(y\), set the \(x\)-tap to \(q=518064749748/28536943843451\) and solve the remaining two taps. On the literal size-five columns, the three honest primitive error values at \(b,x,y\) have rank exactly two at this \(q\).

The helper solves the two zero primitive targets on \(K,TK\) and has \(B_h X_K=1\). In raw donor order \((a,b,x,y)\) a solution is
\[
 \left(-\frac{2333625}{165376},-\frac{6461125}{60928},
        0,\frac{591853855}{5544448}\right).                          \tag{3}
\]
Keep an arbitrary multiple \(\tau\) of the one-dimensional kernel of the three target columns. This is a physical helper, not an honest row: it has zero weight but its size-four primitive error does not vanish. The theorem also allows any nonzero helper amplitude instead of \(1\). Up to size six a nonleaf helper profile is either a unary profile, which scales linearly with its row, or zero: with two nonzero child primitives both children would have size at least four. The old decoder at \(X=0\) contributes zero on nonleaf profiles. Rescaling the helper amplitude therefore rescales its low donor column, and compensating its later taps inversely leaves the relevant honest primitive values unchanged. The only remaining shape is the free normalized kernel parameter \(\tau\).

Prescribe the following genuine honest error shapes:
\[
 \mathcal W(T)\coloneqq J_5(T)/R(T),\qquad
 U_i=\mathcal W(T_i)F_1(T_i),\qquad
 Z_{t,i}=\mathcal W(T_i)F_t(T_i),\quad |t|=5.                         \tag{4}
\]
Here \(\mathbf Z_t\) is the actual error of the size-five primitive, \(F_1\) is affine, and each \(F_t\) has degree at most two. The retained errors are zero. Neither \(\mathcal W\) nor a truthful stage profile is prescribed at the helper. With \(H\) the monic product of the twelve honest factors, assume the honest masses are
\[
 \lambda_i=-\frac{c_*R(T_i)d(T_i)}{T_iJ_5(T_i)H'(T_i)},\qquad
 \nu_i=\frac{c_*R(T_i)}{H'(T_i)},\qquad
 d(T)=TR(T)q_1(T),\quad \deg q_1\le1,                               \tag{5}
\]
where \(c_*\ne0\), \(d\) is coprime to \(J_5\), and \(\nu\) is zero at the rough and retained stages as well as the helper. In particular \(q_1=0\) is excluded. This is the scope of the result, not a claim that every two-pole arrangement has these masses or this prefix.

## The actual moving inlet

At the fourth honest row the available raw donors are \(a,b,x,y,h\), where \(h\) denotes the silent helper. The replay solves a rank-five primitive system on those donors. Clearing the factor \(R(z)\) makes the right sides linear in the three homogeneous coefficients of \(R\). The condition at \(y\) and one of the original size-five compatibility rows have a cross product equal to \((z-b)(z-x)(z-y)\) times a vector of quartics with no common zero. Thus the quadratic \(R\) is forced up to scale for every guarded \(z\). Every other original compatibility row annihilates that vector identically. At \(z=7/10\) the actual \(h\)-to-\(z\) tap is \(-64461749/18064960000\), so the helper really is used.

The first six raw donors, now through \(z\), give a six-input determinant proportional to
\[
                  (z-1)(5z-1)(43z-15)(491z-127).
\]
It is nonzero on the entire stated clock chart. This determines the literal next row for any new honest clock. All nine original size-five target identities hold as polynomials after the prescribed denominator is cleared. The replay also builds the actual fifth honest row at \(9/10\) when \(z=7/10\) and checks the nine unprojected primitive targets by rooted recursion. No output claim is inferred from these local equations.

Through size four, the compensated inputs lie in the span of \(K,TK,X_K\). This can be checked on the rough coordinate and the pure polynomial part: the ideal size-four profile at honest and retained stages is \(X^3\), and subtracting its old decoder gives a polynomial of degree at most three that vanishes at \(T=1\); \(K,TK,JK\) span that polynomial space. At the helper every size-two through size-four profile is zero. The replay checks that the actual coefficients on the rough coordinate agree with the same three-input representation. It verifies for the nine-target setup that every original size-four primitive error is the corresponding fixed multiple of \(\mathbf U\), with at least one of those multiples nonzero.

## What order twelve would force

First obtain the pairings needed for the early elimination. The exact first marked primitive identity from (2), including the actual mirror and retention, is
\[
 \mathbf b^\top T(A\boldsymbol\Psi_w-X^{|w|}/|w|)
 =\tfrac12\mathbf b^\top T^2(\boldsymbol\Psi_w-X^{|w|-1})
  +\tfrac{a^2}{2}\bigl(\Psi_w(\mathrm{mirror})-\Psi_w(\mathrm{rough})\bigr).
                                                                    \tag{6}
\]
The scalar integration identity and the mirror contribution \(a\boldsymbol\nu^\top\) cancel the raw residual in (2); the retention correction has no first-mark contribution because its clock is zero. The two elementary-error pairings in (6) are linear combinations of original rooted conditions with at most \(|w|+2\) vertices, obtained by adding leaves and expanding \(T=1-X\). Taking \(w=[u]\) shows that order twelve implies \(\boldsymbol\nu^\top\mathbf S_u=0\) for every \(|u|\le9\).

Let \(\mathbf E_t\) be the actual primitive error of a size-six tree \(t\) at honest and retained stages. In particular the mirror and rough primitives agree on \(t\). Original roots with child \(t\) and up to five leaves therefore give \((\boldsymbol\lambda^\top T^k)\mathbf E_t=0\) for \(0\le k\le5\). Taking \(\boldsymbol\nu^\top\mathbf S_u=0\) with \(u\) having child \(t\) and zero, one, or two leaves gives \(\boldsymbol\nu^\top X^k\mathbf E_t=0\) for \(0\le k\le2\). The pure and decoder parts here have degree at most eight, and \(\boldsymbol\nu\) annihilates those polynomials by (5). Thus
\[
 (\boldsymbol\lambda^\top T^k)\mathbf E_t=0\quad(0\le k\le5),\qquad
 (\boldsymbol\nu^\top T^k)\mathbf E_t=0\quad(0\le k\le2).             \tag{7}
\]
One may also obtain the last \(\nu\) moment from the original mixed \(5+6\) tree when \(q_1\) is constant and a genuine quadratic \(F_t\) is present, by subtracting the pure and the two single-error conditions. Using (6) instead covers the degree-drop case without a quadratic premise.

If \(q_1\) is genuinely linear, the masses \(\lambda_i\mathcal W(T_i)\) are \(-c_*R(T_i)q_1(T_i)/H'(T_i)\). A size-four child with seven leaves gives a top degree-eleven numerator whenever \(F_1\) is genuinely affine. It has a nonzero barycentric pairing, since all terms of degree less than eleven vanish. The same argument with a size-five child and six leaves applies whenever any \(F_t\) is genuinely quadratic. Order twelve with linear \(q_1\) consequently forces both drops. The exact slope of \(F_1\) and the gcd of the nine leading quadratic numerators are proportional to the same irreducible quartic
\[
 942608150691z^4-2035831802247z^3-286933299508z^2
         +2455873123588z-1104638227504.                                \tag{8}
\]
It has four real roots. The constant \(q_1\) case does not require such a drop.

## Eliminate the seven complementary honest clocks

Let \(H_s\) be the product of the first five *physical* honest clocks, and \(H_\ell\) the product of the remaining seven. For a polynomial \(L\) of degree at most one, define
\[
 P_4\coloneqq[LH_\ell/d\bmod J_5],\qquad Q\coloneqq(P_4d-LH_\ell)/J_5.
                                                                    \tag{9}
\]
Coprimality makes the remainder well-defined. If \(q_1\) is constant, choose \(L=1\) and then \(\deg Q\le2\), since \(d\) has degree three. If \(q_1\) is genuinely linear, the numerator has degree at most eight and cancelling its degree-eight coefficient is one homogeneous linear equation in the two coefficients of \(L\). Choose a nonzero solution; again \(\deg Q\le2\).

In either case (7) annihilates the row \(\boldsymbol\lambda^\top T P_4+\boldsymbol\nu^\top Q\) on \(\mathbf E_t\). The row is zero at retention, the rough coordinate, the helper, and the seven complementary honest clocks. At each early honest \(T_i\) it equals \(-c_* L(T_i)/(\mathcal W(T_i)H_s'(T_i))\). Thus its effect on the five honest values of \(\mathbf E_t/\mathcal W\) is the fourth divided difference of their product with \(L\).

Write \(s\) for the fifth physical honest clock; only the six previously earned raw donors can enter its row. Let \(F_t^{(4)}\) interpolate the first four honest values of \(E_t/\mathcal W\), and let \(H_4\) be their monic nodal polynomial. The exact next-row solve computes the polynomial
\[
 \eta_t(s)\coloneqq
   \frac{R(s)E_t(s)-J_5(s)F_t^{(4)}(s)}{H_4(s)}.                    \tag{10}
\]
The denominator clears as a polynomial, and is nonzero at an admissible \(s\). This uses the literal original profiles on the first six donors, not an assumed truthful helper. In particular the helper tap cancels out of (10) for nonunary size-six sources. On unary size-six sources it enters affinely: the change of the actual profile is supported only at the helper, where it is \(5\) times the kernel tap applied to the size-five compensated child. The later size-five target solves are unaffected by that tap.

For constant \(q_1\), the divided difference forces every \(\eta_t(s)=0\). The nonunary columns \(0,7,8,9,10\) yield a resultant gcd in \(z\) with irreducible degrees \(3,12,17\), with \(1,8,7\) real roots respectively. The replay dispatches each exact number field. Each fifth-clock gcd is linear. The degree-three and degree-twelve fibers force \(R(s)=J_5(s)=0\), contrary to the hypotheses. The degree-seventeen fiber passes those guards, but the affine equations for original unary columns \(11,13\) have nonzero determinant, so no helper tap works. The only nonconstant denominator in the displayed nonunary polynomial projections is proportional to \(15712z-135195\); it is already forbidden since \(R(z)\) has that factor times \(J_5(z)\).

For genuine linear \(q_1\), work in the field defined by (8). The nonzero affine \(L\) gives a nonzero linear functional on the two-dimensional quotient of quartic interpolation polynomials by the quadratics. The first-five cofactor profiles must therefore have rank at most one there. Their top two coefficients can equivalently be taken as the cubic coefficient of \(F_t^{(4)}\) and \(\eta_t(s)\), by a nonsingular change of coordinates involving \(J_5(s)\) and the sum of the four earlier clocks. The actual nonunary rank-one minors have gcd of degree four in \(s\). Intersecting this gcd with the affine-tap determinant of original unary columns \(11,13\) gives degree zero. This excludes the simultaneous degree-drop strip in all four real embeddings, without assuming a quadratic or cubic higher adjoint.

## Separate feasible scalar and late-column data

This check shows that the guarded chart is not empty at the level of scalar and late-column equations. Use \(z=7/10\), \(v=4/5\), \(u=5/18\) and a constant \(q_1\). The order of the last four honest rows is \(l,u,w,v\). At \(v,w\), the first three marked adjoint constraints give the ratios \(v^2/(2a)\) and \(w^2(3v-2w)/(2av)\). Set \(q_1\) from the first ratio and use the second to obtain a quartic for \(w\) after removing \(w=v\). The last three donor columns \(v,w,u\) then determine quadratic multipliers for the third marked adjoint and \(\boldsymbol\nu^\top B\). At \(l\), the four scalar-marked column equations use exactly the four later receivers \(u,w,v,0\). Interpolating their actual ratios by a cubic reduces the remaining \(\boldsymbol\nu^\top B\) condition to an exact quartic in \(l\), after removing \(u,w,v\). The replay isolates \(w\) and \(l\) in \((.8383013935,.8383013937)\) and \((.549767529,.549767533)\).

Let \(H_f\) have the first four and final four honest clocks as roots, and let \(Q_J\) be the cardinal companion of \(T(T-1)J_5\). Form the other four honest clocks as the roots of the monic remainder proportional to
\[
       [(T-1)T R(T)^2 q_1/(Q_J(T)H_f(T))\bmod J_5(T)] .
\]
Outward intervals isolate four distinct real roots, with nonzero honest weights and a nonzero five-receiver readout determinant on \(1,T,T^2,T^3,\nu/\lambda\). The companion formula gives scalar quadrature through eleven: the cardinal numerator of \(T(T-1)H\) differs from \((Q_JH-c_*(T-1)R d)/J_5\) by a polynomial of degree at most one by Jacobi orthogonality. Hence its divided values have the same first twelve moments. The origin and retained scalar masses are \(1/42\); the helper has zero mass. This verifies the scalar rule and four literal late columns, not an ordinary order-twelve or order-eleven tableau.

## Replay

Run using Python 3, SymPy and mpmath:

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
python3 -B replay.py | cmp - replay.expected.txt
python3 -B scalar.py | cmp - scalar.expected.txt
~~~

The symbolic replay verifies the actual inlet, all guarded resultant fibers, and the exceptional coefficient drop. The scalar replay independently checks the stated algebraic brackets. Neither is a Lean formalization.
