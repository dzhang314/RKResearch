# The late ghost at a dead third debut: an explicit parameter restriction

Consider the real normalized width-twenty DIRK14 seven-pair chart with \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, and exactly one ordinarily weighted exterior singleton. Suppose the third proper retained debut has zero sixth head and the second proper retained debut is physical stage \(7\). Then physical stage \(8\) is an active exterior ghost. In clock units where the third proper debut has clock \(1\), write \(a,b,d\) for the first proper, second proper, and last ghost clocks. The ghost diagonal is \(1-d\), and its clock satisfies
\begin{equation}
   1-d=\frac{\int_0^1 [x(x-a)(x-b)]^2\,dx}{(1-a)^2(1-b)^2}>0 .
\tag{1}
\end{equation}
For this chart the ordinary weighted-grid parameter is a zero of the explicit unexpanded norm in §4, a nonzero polynomial of degree at most \(1050\). This is a necessary condition for the physical \(b=\text{stage }7\) placement, not an exclusion of that placement, a restriction on the \(b=\text{stage }8\) branch, or a new unrestricted stage bound.

## 1. The two live rows and the late physical ghost

The [dead-third restriction](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-second-tap/README.md) supplies the physically weighted dead row at stage \(9\), two earlier live proper rows, all five ghosts before stage \(9\), and no early pair completion. The original clock \(r=c_9\) is nonzero and row \(9\) has diagonal zero. Divide the leading tableau and its clocks by \(r\). Its scaled row \(9\), with zero ninth entry removed, is the output \(\boldsymbol\beta^{\mathsf T}\) of a genuine order-seven eight-stage DIRK tableau \((A,\boldsymbol\beta)\). The genuine first adjoint identity
\begin{equation}
                 \boldsymbol\beta^{\mathsf T}A
                    =\boldsymbol\beta^{\mathsf T}(I-C)
\tag{2}
\end{equation}
was earned before deleting stage \(9\) and restricts to this actual prefix. The normalized non-ghost clocks are \(0,a,b\) and are distinct, with \(a,b\ne1\), by distinctness of the proper weighted classes.

If stage \(7\) is the row at \(b\), stage \(8\) must be a ghost. Its coefficient in the actual output \(\boldsymbol\beta\) is nonzero. Otherwise, because the five ghost coefficients are a nonzero multiple of the true mask covector \(\alpha\), the four earlier coefficients would be active at four distinct clocks. In that case the true kernel \(F_3=\ker(\alpha,\alpha C,\alpha C^2,\alpha C^3)\) on the ghost axes would be the eighth axis alone. But the true cubic defect is nonzero at the first nonzero clock, which precedes stage \(8\), by the parent's original \(C(2)\) and cubic calculation. No repeated-clock assumption is made about the remaining ghosts.

Set
\begin{equation}
     P(x)\coloneqq x(x-a),\qquad
     G(x)\coloneqq P(x)(x-b),\qquad
     J_s f\coloneqq\int_0^s f(x)\,dx .
\tag{3}
\end{equation}
The actual ghost taps of each live row \(s=a,b\) have the form \(\beta_i Q_s(c_i)\) on every ghost axis \(i\), with \(\deg Q_s\le2\). Indeed these live rows kill \(AF_4\subset F_5\), and \(F_4\) has annihilator \(\alpha\mathcal P_2(C)\) on the five physical ghost axes. Both live rows precede the active stage \(8\), so \(Q_s(d)=0\), with no presumption that \(d\) is a weighted class clock. Define their affine factors by
\begin{equation}
                 Q_s(x)\coloneqq (x-d)(u_s+v_s x),\qquad s\in\{a,b\}.
\tag{4}
\end{equation}

For \(j=0,1\), the actual \(C(5)\) identity at the row \(s\) integrates \(x^jG\) (degree at most four); the non-ghost inputs vanish at \(0,a,b\). The output \(\boldsymbol\beta\) integrates \(x^jGQ_s\) through degree six, with the same three zero non-ghost inputs. Thus
\begin{equation}
                  J_s(x^j G)=J_1(x^j G Q_s),\qquad j=0,1 .
\tag{5}
\end{equation}
Put \(m_j\coloneqq J_1(x^jG(x)(x-d))\) for \(j=0,1,2\). Equations (5) determine \((u_s,v_s)\) via the common moment matrix \(\bigl[\begin{smallmatrix}m_0&m_1\\m_1&m_2\end{smallmatrix}\bigr]\). Its image contains the two moment columns of \(J_a,J_b\) on \(G,xG\). Those columns have determinant \(a^3b^3(a-b)^3/120\ne0\). Hence this common moment matrix is invertible and \(Q_a,Q_b\) are independent.

The leading-coefficient pair \((v_a,v_b)\) is proportional to the genuine sixth-head restriction to the two live raws. To see this, choose an actual \(\boldsymbol\xi\in F_5=\ker(\alpha,\alpha C)\) on which \(\alpha C^2\) is nonzero; the at least four supported clocks give such a choice. Then \((A\boldsymbol\xi)_s\) is a nonzero common multiple of \(v_s\). By \(AF_5\subset F_6\) these two values lie in the head line, since \(F_6^0\) is supported on the ghost axes. Independence in (5) shows that not both leading coefficients are zero. In particular they are both nonzero because both heads are live.

Take a nonzero linear combination of the live rows cancelling this leading-coefficient pair. Its ghost polynomial is a nonzero multiple of \(x-d\) by independence, and it annihilates the two values of every genuine \(F_6\) residual. Apply it to the degree-five input \((G^2)'\): the scalar primitive discrepancy lies in \(F_6\), and the input and its two primitives vanish at \(a,b\), with zero input also at \(0\). The weighted ghost sum for \((x-d)(G^2)'\) is therefore zero. Its degree is six, and its three non-ghost inputs vanish, so the true output converts it to \(J_1((x-d)(G^2)')=0\). Integration by parts proves (1); \(\int_0^1G^2>0\) does not require any clock order or weight sign. Finally (2) at the last physical column, using \(\beta_8\ne0\), sets \(A_{88}=1-d\).

## 2. The second adjoint at the physical second live raw

The row
\begin{equation}
      \boldsymbol\rho^{\mathsf T}\coloneqq
         \boldsymbol\beta^{\mathsf T}(I-C)A
                  -\tfrac12\boldsymbol\beta^{\mathsf T}(I-C)^2
\tag{6}
\end{equation}
annihilates \(E_4\) by the rooted order-seven identities, as in the [second adjoint calculation](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-tail/README.md#3-the-backwards-exactness-and-terminal-diagonal). Its ghost coordinates therefore have the form \(\beta_i R(c_i)\) for a quadratic \(R\). The actual final ghost column gives \(\rho_8=\beta_8(1-d)^2/2\ne0\), so \(R(d)=(1-d)^2/2\). Testing (6) on \(G,xG\), which are in \(E_4\) and kill the non-ghost coordinates, gives \(J_1(GR)=J_1(xGR)=0\). These three conditions uniquely identify \(R\): after fixing its value at \(d\), the free polynomial is a multiple of \(x-d\) by an affine polynomial, and the same invertible matrix in (5) determines its coefficients. This argument uses neither positivity of \(\boldsymbol\beta\) nor an assumption that the clock \(d\) is fixed beforehand.

Write \(B\) for the actual output entry at stage \(7\), and \(\delta\) for the actual diagonal at stage \(7\), both in the normalized prefix. Since \(P\) vanishes at \(0,a\) and \(P(b)\ne0\), the exact \(C(5)\) equations at the two live rows and scalar degree-six exactness of \(\boldsymbol\beta\) give
\begin{align}
   B Q_a(b)&=\frac{J_1(Q_a P)-J_a P}{P(b)}, \tag{7}\\
   \delta-B Q_b(b)&=\frac{J_b P-J_1(Q_b P)}{P(b)}. \tag{8}
\end{align}
There is no tap from the earlier \(a\) row to \(b\). At \(b\), the tap into \(a\) is not assumed zero; its coefficient is multiplied by \(P(a)=0\).

Annihilation of \(P(\mathbf c)\in E_4\) gives the stage-\(7\) component of (6) as \(B R(b)-J_1(R P)/P(b)\). In the actual column only rows \(7,8\) enter. Equation (2) gives \(\beta_8 A_{87}=B(1-b-\delta)\). With (6), this proves
\begin{equation}
  B\bigl[(1-b)\delta-\tfrac12(1-b)^2+(1-d)(1-b-\delta)\bigr]
                        =B R(b)-\frac{J_1(RP)}{P(b)} .
\tag{9}
\end{equation}
No tap into another ghost, or any other chronological symmetry, is used.

## 3. The two pivot branches

The integer polynomials \(H,F,S\) are the functions \(\texttt{guard},\texttt{adjoint},\texttt{diagonal}\) in [the arithmetic certificate](replay.py). Their total degrees are \(6,5,7\).

If \(Q_a(b)=0\), \(Q_a=(x-b)\) times an affine polynomial. At the actual \(a\) row, apply \(C(5)\) to \(P,xP,x^2P\); their inputs vanish at \(0,a\), and the future \(b\) has no tap. After multiplication by \(Q_a\), the corresponding scalar inputs at \(0,a,b\) all vanish and the degree is at most six, so the output supplies the moment column of \(J_1\) on the ghost terms. Therefore the determinant with the three columns
\[
    \bigl(J_a(x^jP)\bigr)_{j=0}^2,\qquad
    \bigl(J_1(x^jG)\bigr)_{j=0}^2,\qquad
    \bigl(J_1(x^{j+1}G)\bigr)_{j=0}^2
\]
must vanish. Its exact value is \(-a^3H(a,b)/1512000\), proving \(H(a,b)=0\). This includes \(d=b\) and does not divide by the vanishing pivot.

If \(Q_a(b)\ne0\), (7) and (8) determine \(B,\delta\). Solve (5) for the \(Q_s\), and subtract the right-hand side of (9) from the left-hand side, substituting (1). Exact simplification yields
\begin{equation}
                  -\frac{F(a,b)\,\delta^2}
                         {210\,b^3(a-b)^3(b-1)^2}.
\tag{10}
\end{equation}
The denominator consists only of the earned proper-clock differences. Therefore \(F(a,b)=0\) or \(\delta=0\). In the latter case the exact computation of (8) forces \(S(a,b)=0\). More explicitly, writing \(D=m_0m_2-m_1^2\) and \(T=25200D Q_a(b)/(a^3(b-d))\), the arithmetic verifies \(2T\delta=b(a-b)K(a,b,d)\), where \(\texttt{k_poly}\) is the explicitly given rational-clock polynomial \(K\), and \(-30(a-1)^2(b-1)^2 K(a,b,d)=S(a,b)\) at (1). The nonzero pivot implies \(b-d\ne0\) by (4). The resulting implication never divides by \(\delta\) or any output weight. Both replay modes verify (10), one from fraction-field row formulas and one by clearing \(Q_a(b)^2\) and expanding the original integral expressions.

## 4. The explicit nonzero weighted-grid norm

For \(\phi=H,F,S\) respectively let \(n=6,5,7\) and homogenize in the three **original** proper clock roles:
\begin{equation}
                  \phi^\#(u,v,w)\coloneqq w^n\phi(u/w,v/w).
\tag{11}
\end{equation}
At the original clocks of the first two live raws and the dead third raw, \(w=r\ne0\), so the multiplication in (11) neither adds nor drops a possible zero at that tuple. It clears the power of the actual endpoint \(r\), not a fixed unit scale in the ordinary-grid hull.

Define the parameter polynomial as the product of \(H^\#,F^\#,S^\#\) over all \(7\cdot6\cdot5=210\) ordered triples of distinct root indices of the ordinary proper-root hull \(W_\theta=J_7+\theta J_6\) from the [weighted-grid reduction](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md). Here \(J_7,J_6\) in the hull denote the given shifted Jacobi polynomials, not the primitive operator \(J_s\) of (3). Section 3 makes at least one factor zero at the actual tuple. The product is symmetric in the seven roots and belongs to \(\mathbb Z[1/6435][\theta]\) by the fixed leading coefficient of \(W_\theta\).

The degree bound follows before modular verification. As real \(\theta\) tends to \(+\infty\), six roots stay bounded near the six distinct roots of \(J_6\), and the remaining root is \(O(\theta)\). Each position of the triple uses the large root in 30 ordered roles. From the exact monomial supports, the maximal exponents of \((u,v,w)\) in the three factors in (11) are \((4,2,6),(3,3,4),(4,3,6)\), respectively. Consequently the three factor products have degrees at most \(360,300,390\), and the entire product has degree at most \(1050\).

The nonzero assertion uses a separate good specialization, \(\theta=0\) modulo \(19\). At this specialization the leading coefficient is a unit and the hull is square-free with factor degrees \(1,3,3\); its split roots are nonzero and distinct. Both modes evaluate every ordered triple, obtain no zero factor, and obtain the three products \(13,18,8\) in \(\mathbb F_{19}\). Hence the characteristic-zero product is nonzero. The specialization operates on a symmetric polynomial, not on an assumed residue tableau or a reversed implication about the valuations of actual coefficients.

## Replay

The two short modes check the exact row-moment algebra and the good specialization. They do not expand the univariate norm or compute its roots.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
