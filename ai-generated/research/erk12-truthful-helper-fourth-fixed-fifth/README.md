# A truthful output-silent helper in the distinct-old-clock construction

This is a different nine-row prefix for the real 19-stage two-pole search. The physical helper is early, has no intended scalar or mirror mass, and genuinely satisfies the same cofactor traces through size five as the ordinary honest rows. There are nineteen guarded real choices of its clock and the following fourth honest row. That following row has a nonzero tap into the helper. Nevertheless, on the fixed early clocks and cofactor coefficient specified below, none of the choices permits the fifth honest row with the required cubic size-six traces.

## Actual early rows and helper

Use reflected clocks \(T=1-X\), normalized original Butcher weight vectors \(\boldsymbol\Psi_t=(t!/|t|)\boldsymbol\Phi_t(A)\) and \((Jf)(T)=\int_T^1 f(u)\,du\). The three old physical rows use the distinct abscissae \(0,2/3,1\) with
\[
 A_{\rm old}=\begin{pmatrix}0&0&0\\2/3&0&0\\1/4&3/4&0\end{pmatrix},
 \qquad
 D(X)=\left((3X^2-5X+2)/2,\;9X(1-X)/2,\;3X^2-2X\right).
 \tag{1}
\]
For the raw rows use the usual compensated form: their old-three coefficients are the integral of \(D\) to \(X\) minus the contribution of their previous raw coefficients, so their primitive on a tree equals its old integral plus their actual raw row applied to the compensated input \(\mathbf S_t\). The raw physical order is a rough row at \(a=3/5\), three honest rows at
\[
 b=\tfrac15,\qquad x=\tfrac25,\qquad y=\tfrac13,
\]
an output-silent helper at \(h\), then the fourth honest row at \(z\). All these are reflected clocks.

The rough raw row is zero. The compensated inputs through size four span the evaluated polynomials \(K=T(T-1)\), \(TK\), and the profile \(X^3+6(JK)(a)\mathbf e_a\). Require every honest row to satisfy \(B K=JK\), and write their actual next errors as \(U=B(TK)-J(TK)\), \(V=B\mathbf S-X^4/4\) on these latter two inputs. With one raw donor, the first honest row determines \(\rho=V_b/U_b\). The second honest row solves \(BK=JK\) and \(V_x=\rho U_x\).

Use
\[
 \begin{split}
 R(T)&\coloneqq T^2-T+r_0,\\
 J_5(T)&\coloneqq
  (2T-1)(66T^4-132T^3+84T^2-18T+1)/132,\\
 \mathcal W(T)&\coloneqq J_5(T)/R(T).
 \end{split}
 \tag{2}
\]
The third honest row solves the three lower targets with \(V_y=\rho U_y\) and \(U_y=\mathcal W(y)F_1(y)\), where \(F_1\) is the affine interpolation of \(U_b/\mathcal W(b),U_x/\mathcal W(x)\).

For every original tree through size five, let \(F_t\) be the cofactor polynomial of its actual primitive error on these first three honest rows:
\[
 E_t(T_i)\coloneqq A_{T_i}\boldsymbol\Psi_t-(1-T_i)^{|t|}/|t|,
 \qquad
 E_t(T_i)=\mathcal W(T_i)F_t(T_i).
 \tag{3}
\]
It is zero through size three, affine for size four, and quadratic for size five. Rather than using a helper with a separately chosen defect, we impose *all seventeen* of the same literal traces (3) at the next physical helper row. No eventual output or mirror mass is assigned to that helper.

Before the helper there are four raw donors. The rank-four system on their actual compensated inputs is solved using the nonzero pivot whose zero-based original tree indices are \(3,4,7,8\). Here the enumeration runs through all sizes at most five, not just the size-five trees. In a proposed clock \(T\), multiply the target by \(R(T)\) to obtain the polynomial
\[
 R(T)\left(\frac{(1-T)^{|t|}}{|t|}
       -\int_0^{1-T}D(X)\,dX\,\boldsymbol\Psi_t\vert_{\rm old}\right)
      +J_5(T)F_t(T).
 \tag{4}
\]
After applying the four-column solve and subtracting from (4), the five nonzero consistency residuals are those of the original size-five trees at zero-based positions \(3,5,6,7,8\). Divide by \(H_3(T)=(T-b)(T-x)(T-y)\), which divides each residual exactly. All five resulting polynomials have degree four. In the rational function field of \(r_0\) their common gcd is trivial. The gcd of pair resultant numerators in \(r_0\), however, contains an irreducible factor of degree seven, with seven distinct real roots. In the degree-seven number field the common helper-clock gcd is linear. All clock, inverse and cofactor guards are checked in that field, and the actual helper row assembled from the solve satisfies (3) on all seventeen original primitive inputs.

## The following fourth honest row

With those five raw donors, including the literal helper, the rank on inputs through size five is five. Apply the same cofactor targets (4) at the new proposed clock \(z\). The four remaining nonzero consistency residuals have common monic degree-seven factor. Removing the four previous honest-like clocks \(b,x,y,h\) leaves an irreducible cubic \(Q\) over the degree-seven field. It is coprime to \(R,J_5\) and to the numerator of the coefficient of the helper at the new row. Thus every root of this cubic avoids the pole, Jacobi and physical collision guards, and the new row uses the helper nontrivially.

The norm of \(Q\) to the rationals is, up to a scalar, irreducible of degree twenty-one, with nineteen distinct real roots. These roots give nineteen guarded real prefixes through the fourth honest row. For example, there is an embedding whose first cofactor coefficient and two clocks are approximately
\[
 (r_0,h,z)=(0.19714901448,\ 0.73416555423,\ 0.38609580852).
\]
The replay constructs the literal nine-row matrix in the genuine cubic extension of the degree-seven number field, not by evaluating those decimal approximations. It checks all seventeen lower traces on the actual five honest-like rows, including the helper; both original profile recursions agree on all 37 rooted trees through size six.

On the six raw donors the actual input rank is six through size five and remains six through size six. Moreover the helper's actual normalized profile through size six is the same cofactor evaluation as the honest profiles: this follows from (3) on its size-five and lower primitives and the rooted product recursion. The helper nevertheless has a nonzero physical tap into the fourth honest row. This is an actual rank-deficient alternative to the formal-full-span theorem, not a removal of the helper stage.

## Fixed-branch fifth-clock obstruction

Suppose a fifth honest clock \(S\) is to preserve the lower cofactor traces and the cubic trace of each actual size-six primitive. For those size-six trees use \(F_t\) equal to the cubic interpolation of the errors divided by \(\mathcal W\) at the existing four honest clocks \(b,x,y,z\), excluding the silent helper. All such cofactor targets must be met at \(S\) by any continuation within this trace architecture.

The lower input rank six determines the six raw coefficients from a nonsingular minor. Subtract its action on the actual size-six inputs from (4). Each resulting polynomial numerator has degree at most eight and vanishes at \(b,x,y,z\): at those clocks the padded existing row is the same unique solution on the lower input minor and satisfies its own size-six interpolation value. Hence their monic nodal polynomial \(H_4(S)=(S-b)(S-x)(S-y)(S-z)\) divides the residuals. A distinct fifth clock must be a common zero of the resulting polynomials of degree at most four.

To certify a nonzero resultant without carrying the full degree-twenty-one coefficients, reduce the exact degree-\((7,3)\) field calculations at
\[
                  p=101,\quad r_0=19,\quad z=7.
 \tag{5}
\]
The replay checks a simple root of the monic degree-seven polynomial at \(19\) and of the monic remaining cubic at \(7\) after this specialization. All rational denominators in those polynomials and the actual helper and fourth-row coefficient representations are invertible. The physical clocks used in the interpolation remain distinct and avoid the respective zero denominators of \(R\) and \(J_5\) locally at this place. The tableau coefficients are obtained by reducing their *exact field representations*, and their actual rooted profiles are recalculated in the finite field.

The lower pivot, at original zero-based tree indices \(3,4,7,8,11,13\) through size five, has full rank on reduction. Thus the characteristic-zero determinant and its finite reduction are nonzero, and inversion of this minor commutes with reduction. The cofactor interpolation at the four distinct honest clocks also commutes. Dividing by the monic \(H_4\) preserves the reduction. These checks cover every denominator used in the fifth-row residual calculation.

For the two actual size-six tree columns \(0,11\), one nonunary and one unary, the resulting polynomials modulo \(101\), listed in descending coefficient order, are
\[
 (-28,-20,6,0,-49),\qquad
 (-45,-46,18,-18,6).
 \tag{6}
\]
They both have degree four and are coprime in the finite field. Consequently their characteristic-zero degrees are exactly four, and their characteristic-zero Sylvester resultant is nonzero: its reduction is nonzero. This is an exact certificate excluding a common root in the entire irreducible tower, hence all nineteen real embeddings, rather than a numerical failure of one root.

The successful helper and fourth row are a local lower-trace construction. The fifth veto is scoped to the stated fixed rough clock and linear coefficient of \(R\), as well as the preceding physical architecture and cofactor hypotheses. It does not exclude varying those parameters or a general 19-stage method. No ordinary order or unrestricted stage bound improves here.

## Replay

Run with Python 3 and SymPy:
~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
python3 -B replay.py | cmp - replay.expected.txt
~~~
The real-root counts, original literal profiles and finite-place transfer are exact. No Lean formalization is asserted.
