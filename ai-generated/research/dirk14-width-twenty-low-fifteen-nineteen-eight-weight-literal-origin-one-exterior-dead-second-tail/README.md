# The seventh raw in the one-exterior dead-second prefix

In the normalized real width-twenty DIRK14 seven-pair chart with ranks \((12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, and **one** weighted exterior singleton, suppose the second proper retained debut has zero sixth head. By the [dead-prefix theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-prefix/README.md), this debut is an actual ordinary weighted raw at stage \(8\), with clock \(r\) and diagonal zero. All five exterior ghosts precede it. Write \(a\) for the first proper retained clock. Then **the actual stage \(7\) is an exterior ghost with clock \(r\) and diagonal zero**. In particular \(a\) occurs before stage \(7\). This is a prefix restriction, not a contradiction in the dead-second branch or an unrestricted stage bound.

## 1. An exact Gram condition for the trimmed prefix

The dead-prefix theorem provides the actual row tap \(\kappa\alpha\), \(\kappa\ne0\), into the five exterior ghost axes, and the full order-seven stiffly accurate prefix scaled by \(1/r\). Its terminal row \(8\) has zero output and can be deleted, leaving a true order-seven, seven-stage tableau. We first work in the original time units to show the trace of \(E_4\) on the first seven rows is full. Scaling to the trimmed tableau leaves the trace span unchanged by rooted-vector homogeneity and triangularity.

The genuine \(F_4\) in the five physical ghost axes is \(\ker(\alpha,\alpha C,\alpha C^2)\) by the noninvariant flag in the dead-prefix theorem. Any row annihilating the trace of \(E_4\) therefore has ghost restriction \(u\alpha+v\alpha C+w\alpha C^2\). The two other actual rows of this prefix are \(0,a\), with no completed pair. Test the annihilation on
\[
                    P_j(x)=x(x-a)x^j,\qquad j=0,1,2.
\]
Their degrees are at most four, and they vanish at those two non-ghost clocks. To evaluate the three terms in the ghost restriction, the original weighted row \(8\) evaluates the actual scalar primitives for \(P_j,xP_j,x^2P_j\). The highest input degree is six. Although these polynomials need not vanish at \(r\), the own tap \(A_{88}\) is zero. Thus
\[
             0=\int_0^r x(x-a)x^j(u+v x+w x^2)\,dx \quad(j=0,1,2).
\]
Substituting \(x=r y\), the matrix on the three coefficients is obtained by nonzero row and column scalings and a common factor \(r^3\) from the real Gram matrix
\[
            \left[\int_0^1 y(y-z)y^{i+j}\,dy\right]_{0\le i,j\le2},
                      \qquad z=a/r .
\]
The substitution takes the oriented segment to \([0,1]\) and is valid also for \(r<0\). Direct expansion of \([1/(i+j+3)-z/(i+j+2)]\) gives determinant
\[
             -\frac{35z^3-60z^2+30z-4}{1512000}.
\tag{1}
\]
The numerator is the shifted \(J_3(z)\) for weight \(z\,dz\); all we need is the explicit identity (1).

## 2. The ratio cannot be a root in the actual chart

For the seven proper weighted roots of \(W_T=J_7+TJ_6\), form the symmetric norm \(N(T)\) of the homogeneous factor
\[
                          35a^3-60a^2r+30ar^2-4r^3
\]
over every ordered pair of distinct root indices \((a,r)\). There are 42 roles. Dividing by \(r^3\) at the actual nonzero \(r\) gives exactly the numerator of (1). As a symmetric polynomial in the seven roots the norm lies in \(\mathbb Z[1/6435][T]\), because the fixed leading coefficient of \(W_T\) is \(6435\). At large real \(T\) six roots stay bounded near the distinct roots of \(J_6\) and one is \(O(T)\). Only 12 ordered roles use that root and their factors are \(O(T^3)\), so \(\deg N\le36\). This degree bound is obtained before the modular checks.

At \(59\), evaluation on every parameter residue and exact interpolation gives degree \(36\), leading coefficient \(42\), and an irreducible polynomial. The norm is computed as the same polynomial product on all 42 indices, still counting multiplicities when residue labels collide. The leading coefficient is a unit and clearing the fixed rational denominators, then taking primitive integer part, preserves it. Gauss's lemma now gives irreducibility of \(N\) over \(\mathbb Q\).

At \(19\), parameter residue \(9\) has a square-free \(W\) with factor degrees \(1,1,5\). Precisely one factor in the 42-role norm is zero, at \((a,r)=(13,14)\), and its derivative under the unit-derivative root motion is \(4\). The full norm has derivative \(6\), so \(9\) is a simple parameter root of the reduced norm. This is checked by solving each first-order root equation in the algebra of dual numbers; the derivative of a root is \(-J_6(s)/W_9'(s)\), whose division is safe by square-freeness.

Hensel's lemma lifts the root \(9\) to \(\mathbb Q_{19}\), since the coefficients of \(N\) are \(19\)-integral. Irreducibility gives an isomorphism from the field of every characteristic-zero root to the field of this lift over \(\mathbb Q\), hence a place on the actual parameter field with residue \(9\). This is an existence of a valuation, not an assertion about preserving the real order of tableau coefficients. Extending the valuation to the field of the actual coefficients is possible even if they are transcendental, first over a transcendence basis and then through its algebraic extension. The [prime-field projective exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete/README.md) excludes that precise residue in this same genuine chart. Thus no actual proper pair can make (1) zero. The three coefficients \(u,v,w\) vanish, and the two remaining entries of the row on the distinct clocks \(0,a\) vanish by the scalar tests \(1,x\). This proves full \(E_4\) on the seven-stage trimmed prefix.

## 3. The backwards exactness and terminal diagonal

Write \(\widehat A,\widehat{\mathbf b},\widehat C\) for the scaled, **trimmed** seven-stage prefix, and set \(Y=I-\widehat C\). The first adjoint discrepancy
\(\widehat{\mathbf b}^{\mathsf T}\widehat A-\widehat{\mathbf b}^{\mathsf T}Y\) is zero: the parent theorem earned it on the full prefix, and the deleted last row has zero output and was not read by any earlier row. This identity therefore restricts to the actual trimmed coefficient matrix.

The second adjoint row
\[
             \widehat{\mathbf b}^{\mathsf T}Y\widehat A
                              -\tfrac12\widehat{\mathbf b}^{\mathsf T}Y^2
\]
annihilates \(E_4\) for any genuine order-seven tableau. To check signs and degree, let \(t\) have order \(m\le5\). Its extension and the root sum of that extension with \([\bullet]\) give
\(\widehat{\mathbf b}^{\mathsf T}\widehat A\boldsymbol\Phi_t=1/((m+1)t!)\) and
\(\widehat{\mathbf b}^{\mathsf T}\widehat C\widehat A\boldsymbol\Phi_t=1/((m+2)t!)\).
The ordinary, singly multiplied, and twice multiplied weights of \(t\) are \(1/t!, m/((m+1)t!), m/((m+2)t!)\), respectively. One half of their \(1,-2,1\) combination is the same as the difference of the extension weights. The orders used are at most \(m+2\le7\). Thus the stated second adjoint row vanishes by the earned full \(E_4\).

The trimmed stage \(7\) has nonzero output weight; otherwise it could be deleted to give six stages of genuine order seven, contrary to the native lower bound used by the parent. In the actual final column, the first adjoint equation and lower triangularity give \(\widehat A_{77}=1-\widehat c_7\). The second adjoint equation then gives
\[
                   0=\widehat b_7(1-\widehat c_7)^2/2 .
\]
Thus \(\widehat c_7=1,\ \widehat A_{77}=0\), or \(c_7=r,\ A_{77}=0\) in original units. The only two non-ghost raws of the trimmed prefix are stage \(1\) at zero and the first proper row at \(a\ne r\). Hence actual stage \(7\) is an exterior ghost at clock \(r\). The dead second row itself remains stage \(8\). This imposes no claim that the two same-clock rows have equal rooted weights.

## Replay

Both short exact modes verify the Gram determinant, irreducible degree-36 norm, and simple residue root, using the pinned comparison-norm split and interpolation infrastructure. They require python-flint and SymPy. They do not rerun the prime-field exclusion.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
