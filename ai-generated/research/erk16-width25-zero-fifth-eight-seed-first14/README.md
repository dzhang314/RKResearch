# The normalized live-blind eight-seed chart needs four early silent internal providers

Consider an original strictly explicit width-25 tableau of ordinary
order sixteen, with actual pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
zero fifth fit, and exactly eight numerical labels of the reflected
quadratic seed. Work over a characteristic-zero field or in
characteristic \(103\). Use the
[normalized chart](../erk16-width25-zero-fifth-eight-seed-normalization/README.md)
and assume its
[nonzero common blind tap alternative](../erk16-width25-zero-fifth-eight-seed-suffix/README.md).
Then **at least four distinct internal zero-output seed rows precede
the first nonorigin output**, which is therefore at physical stage
**14 or later**. In particular an earlier zero-clock origin mate
cannot make a three-internal-provider case viable. The zero-blind
alternative, first nonorigin outputs from stage 14 onward, other
seed counts and other pure ranks remain outside this result.

## 1. Three early providers would determine all their row polynomials

By the [prior timing comparison](../erk16-width25-zero-fifth-eight-seed-live-first-output/README.md),
all eight original blind stages are earlier than the first nonorigin
output, and the number of earlier internal zero-output seed rows
is at least three. Suppose exactly three precede it, in physical
order \(s_1,s_2,s_3\). Their nonzero forward clocks are distinct,
because each internal label has exactly one zero-output copy.
Their clocks divided by the first output clock \(u\ne0\) are
\(r_1,r_2,r_3\). One \(r_j\) may be \(1\) (the output may have an
earlier silent mate). At this point no assumption is made about
the position of the zero-output zero-clock mate of the origin.
The [first three-row rigidity replay](../erk16-width25-zero-fifth-eight-seed-first13-rigidity/README.md)
checked the two determining linear systems at stage 13.
Below these systems are recovered solely from (1), so they apply
to every three-internal case even if the silent origin is earlier.

Let \(C=\operatorname{diag}(c)\), and let \(\mathcal H\) be the
literal original eight-dimensional blind carrier. Let \(\ell\)
be the common nonzero functional on it. By the actual
[suffix kernels](../erk16-width25-zero-fifth-eight-seed-suffix/README.md),
\[
 \begin{split}
 U=F_7\cap\mathcal H &=\ker\ell,\\
 F_6 &=\ker\ell\cap\ker(\ell C),\\
 F_5 &=\ker\ell\cap\ker(\ell C)\cap\ker(\ell C^2).
 \end{split}
\]
The three moments are independent. As in equation (1) of the
prior timing comparison, the actual blind row at \(s_j\) is
\(\tau\ell(e_g)P_j(c_g/u)\) on axis \(e_g\), with
\(\tau\ne0\) the coefficient of \(\ell\) at the first output,
and \(\deg P_j\le2\). Stage-order-six and stage-order-eight
identities at those respective rows give
\[
 I_{r_j}(f)= I_1(P_j f)-\sum_{i=1}^3\lambda_iP_j(r_i)f(r_i)
                     +\sum_{i<j}\nu_{ji}f(r_i),
 \qquad f(0)=0,\quad \deg f\le5.                         \tag{1}
\]
Here \(I_a(f)\) is the coefficientwise integral from \(0\) to \(a\);
\(\lambda_i=A_{j_*,s_i}/u\) with \(j_*\) the first nonorigin output,
and \(\nu_{ji}=A_{s_j,s_i}/u\). Any physical earlier zero-clock
origin mate still contributes zero to (1), without a hypothesis
that its row or column is dead.

Put \(W=X\prod_{i=1}^3(X-r_i)\). For \(f=W,XW\) all
tap terms vanish. The common two-by-two moment matrix
\(G_{ab}=I_1(WX^{a+b})\), \(0\le a,b\le1\), is a unit in
the exact replay. It gives \(P_j=P_j^0+z_jV\), with \(P_j^0\)
the unique affine solution for row \(j\) and \(V\) the common
monic quadratic homogeneous solution.

For \(i=1,2,3\) let \(f_i=X\prod_{k\ne i}(X-r_k)\).
For \(j\le i\) the term with \(\nu_{jk}\) is zero by strict
physical order. Put \(R_{ji}=I_1(P_j^0f_i)-I_{r_j}(f_i)\),
\(L_i=I_1(V f_i)\), \(V_i=V(r_i)\). Then
\[
 R_{ji}+z_jL_i
    =\lambda_i f_i(r_i)\bigl(P_j^0(r_i)+z_j V_i\bigr).
\]
Compare row 1 with row 2 at \(i=2,3\), and row 1 with row 3
at \(i=3\), eliminating the common true tap
\(\lambda_i f_i(r_i)\) by cross multiplication. The bilinear
terms cancel, leaving the three linear equations
\[
 (L_iP_j^0(r_i)-R_{ji}V_i)z_1
 +(R_{1i}V_i-L_iP_1^0(r_i))z_j
 =-R_{1i}P_j^0(r_i)+R_{ji}P_1^0(r_i).                     \tag{2}
\]
The exact computed matrix is invertible in each case; this
identifies the actual three quadratics without selecting a
possibly zero tap denominator.

## 2. The pure seventh-to-eighth advance forbids these three polynomials

Write \(p_j=[X]P_j\) and \(z_j=[X^2]P_j\). There is \(v_2\)
in the actual \(F_6\) with \(\ell(C^2v_2)\ne0\), since the
three earned dual moments on \(\mathcal H\) are independent.
The same independence gives \(v_1\in U\) with
\(\ell(Cv_1)\ne0\) and \(\ell(C^2v_1)=0\).
The corresponding blind row formulas give
\[
 (Av_2)_{s_j}=\frac{\tau\ell(C^2v_2)}{u^2}z_j,\qquad
 (Av_1)_{s_j}=\frac{\tau\ell(Cv_1)}{u}p_j.                 \tag{3}
\]
In particular no uncertain leading-coefficient relation is
imported into the selected actual grade. All coordinates of
\(v_1,v_2\) outside \(\mathcal H\) are zero.

The normalized pure seed read of \(F_7\) is the single true \(w\)-line,
whereas \(F_8=\mathcal H+\operatorname{span}(w,Cw)\).
Since \(Av_2\in F_7\) and the checked \(z_j\) are nonzero,
there is one nonzero scalar \(h\), independent of \(j\),
such that \(w_{s_j}=h z_j\). Since \(Av_1\in F_8\),
there are scalars \(a,b\), independent of \(j\), such that
\((Av_1)_{s_j}=(a+b u r_j)w_{s_j}\). It follows from
(3) that the third column in
\[
 \begin{pmatrix}
  z_1 & r_1 z_1 & p_1\\
  z_2 & r_2 z_2 & p_2\\
  z_3 & r_3 z_3 & p_3
 \end{pmatrix}                                             \tag{4}
\]
is a linear combination of the first two columns. This uses
the genuine unary grades \(AF_6\subset F_7\) and
\(AU\subset F_8\), not just a bound on an ambient fitted span.

## 3. Exact contradiction in characteristic zero and \(103\)

The companion replay constructs the rational monic beta Jacobi
polynomial \(J_7\) of weight \(X(1-X)\), checks its exact
orthogonality and reflection parity, and finds all its reduced
roots over \(\mathbb F_{103^4}\). They are simple and avoid \(0,1\).
There are \(7(7\cdot6\cdot5)=1470\) possible ordered quadruples
of the first output clock and the three original provider clocks.
Each is checked: both moment and consistency determinants are
nonzero; each \(z_j\ne0\); and **(4) is nonzero in every case**.
The displayed pairwise coprimality and nonzero direct tap checks
are redundant for this final contradiction.

For characteristic zero, the seven monic Jacobi roots generate
a finite torsion-free, hence finite free, algebra over
\(\mathbb Z_{(103)}\) inside their splitting field. At every
maximal ideal over \(103\) the roots reduce distinctly, avoid
\(0,1\), and give one of the geometric cases tested. All \(u\)'s
and the two linear determinants are units there (hence also
in the finite algebra). Thus the ratios and the unique solved
polynomial coefficients are integral at those places and have
the checked reductions. A zero characteristic-zero determinant
(4) would reduce to zero, impossible. The true coefficients in
any tableau field are the unique solved coefficients, so this
does not require reducing the tableau itself. The same geometric
calculation applies directly in arbitrary fields of characteristic
\(103\), because it lists all the distinct reduced roots in a
splitting field. No claim for other positive characteristics is
made.

Therefore exactly three internal providers are impossible, with
or without the additional silent origin mate before the first
output. Four internal rows, eight physical blind rows, and the
original origin give at least thirteen physically earlier rows,
establishing the stated stage-14 minimum.
At equality the origin mate is not yet present, and exactly
four internal zero-weight mates and all eight blind stages
precede the output.

Run the standalone exact replay with Python and python-flint:

    python3 replay.py
