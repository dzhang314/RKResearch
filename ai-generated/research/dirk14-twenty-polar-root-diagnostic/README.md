# Deflate the third chronological gate before certifying a DIRK14 width-20 root

This is an exact scalar and chronological checkpoint in the
[regular 8+12 construction](../dirk14-twenty-repeated-pair-gates/README.md),
not a width-20 order-fourteen tableau. The first eleven rows
require the [moving high-gate reductions](../dirk14-moving-high-two-gates/README.md),
including the actual third-row constraint. This packet supplies an
outward-rounded evaluator of that open scalar problem and certifies a
specific deceptive solution of the **nondeflated** polynomial system:
its third clock is exactly polar, and the actual third determinant
is strictly nonzero on the entire box, even after taking the
regularized value of the high response.

Run with python-flint and SymPy:

    python3 -B replay.py

There are no downloaded data or numerical searches in the replay.
The exact proofs of the degree cuts and divisions are the moving
[fifth-low](../dirk13-14-moving-fifth-square/README.md) and
[first/second-high](../dirk14-moving-high-two-gates/README.md)
identities. The replay is not a substitute for those identities:
intervals containing zero do not prove polynomial cancellations.

## Five exact moving equations, with the extraneous pole removed

Use the first eight prescribed distinct proper labels \(X_i=sY_i\)
(counting the two physical copies at label 1 as one scalar label)
and their nonzero pooled amplitudes \(H_i\); these include the first
two paid high rows. Let \(L_8\) be their monic hull. Put
\[
 \ell_i=\frac{Y_iU(Y_i)}{H_i\prod_{j\ne i}(Y_i-Y_j)},\qquad
 m_j=\sum_i\ell_i J_j(sY_i),\qquad J_j=P_j^{(1,1)}(2X-1).
\]
The first five \(m_j\), divided by the positive Jacobi squared norms,
give the coefficients of a degree-four polynomial \(\mathcal T\)
in the Jacobi basis. Its unscaled density is \(\mathcal T/s^6\).
The quartic contact rule is equivalent to \(m_5=m_6=m_7=0\)
by the [Christoffel peel](../dirk14-twenty-fixed-head-scalar-obstruction/README.md).
Choose a guarded simple root \(x_3\) for the third high clock;
\(y=x_3/s\), \(\mathcal T(x_3)=0\). Define
\[
 I_3=\int_0^1 X(1-X)L_8(X)
      \operatorname{quo}(\mathcal T,X-x_3)\,dX,\qquad
 h_\circ=x_3s^6/I_3,\qquad h_3=U(y)h_\circ .
\]
Here the quotient discards the constant remainder off the exact root
locus; this gives a single differentiable rational formula throughout
a box. On the locus \(I_3\) is the true cofactor integral with its
proper sign and density leading coefficient. Every division is
guarded, and \(\mathcal T\) must have the other three separated real
roots needed for one new stage and two old copies.

In the shifted high coordinates let \(d=Y-m\), \(f=nM-dp\),
\(C=L_1\), \(R=L_2^\mu-d L_1^\mu\) as in the previous packet.
The three **scaled physical** quotient coordinates are
\[
 \mathcal E=d(y)h_3+f(y),\qquad
 \mathcal V=C(y)h_3+(Jf)(y),\qquad
 \mathcal K=R(y)h_\circ-(J^2 f)(y).
\]
On the live chart these equal \(M(y)\) times \(e,V_1,V_2-dV_1\),
respectively. This follows from the exact identities
\(pC+Jf=MB_1\) and \(pR-UJ^2f=MB^\circ\).
Thus the actual fifth equation is
\[
 \Delta_{\rm live}=
   \big((y-t_2)\mathcal E+\mathcal V\big)\mathcal K
      +(y-t_2)\mathcal V^2=0 .
\]
Do **not** multiply this equation by \(U(y)\) and then forget the
pole guard: because the scalar amplitude itself is proportional to
\(U(y)\), the common numerator will acquire that entire extraneous
factor. The formula above also evaluates the unique continuous
regularization at a simple pole, with high numerator times \(h_\circ\)
in place of any \(0/0\) read. The ordinary chart still requires
\(U(y)\ne0\) and \(h_3\ne0\) at its candidate.

## A certified exact false root of the uncleared-pole guard

The rational center and radius \(10^{-63}\) in pole-box.json
select \((r,z,w,s,x_3)\) approximately
\[
 (0.42775094850309,-0.54459093436070,-2.3638382238920,
   0.80149318316161,0.21435432799130).
\]
Use the signs \(+,-,-,-\) for the fourth/fifth/sixth proper
low branch and the monic second high quadratic. The five
equations tested are \(m_5=m_6=m_7=\mathcal T(x_3)=U(y)=0\),
not the intended live fifth equation. Arithmetic and derivative
intervals are outward rounded; midpoint inverse preconditioning
gives a fixed dyadic matrix \(P\). The verified displacement
of the center under \(v\mapsto v-PF(v)\) is below \(3.13\cdot10^{-94}\),
and the sup norm of \(I-PDF\) is below \(1.14\cdot10^{-31}\).
Thus the five equations have an exact common real root in the
closed box. The derivative bound makes \(P\) invertible.
Disjoint endpoint signs give four real simple quartic roots.

On the **whole** box we instead have the strict enclosure
\[
 -9.3\cdot10^{-8}<\Delta_{\rm live}<-9.2\cdot10^{-8}.
\]
This rules out every point in this small box for the actual
width-20 third-row equation, not just the selected polar point.
The claim does not extend to other boxes or to all moving
head branches. No rooted-order assertion follows from the
quartic moments or the nondeflated residual.
