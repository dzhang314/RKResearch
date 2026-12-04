# A single supported defect still costs a twelfth direction at size seven

There is a real boundary of the [repeated Lobatto inlet](../dirk14-six-row-lobatto-rigidity-and-shear/README.md) on which the original defect at stage four vanishes, so its entrywise square is no longer independent. Does this buy a dimension for constructing a high-order DIRK method? Not by itself: any real continuation of order at least twelve that keeps the defect supported at stage two has **at least twelve independent Butcher weight vectors through tree size seven**. There is no condition on the number of stages, the later clocks, the output weights, their signs, or any preassigned late polynomial model. The assumption that the defect remains supported at the single site is essential.

## The eleven known independent columns

Normalize the six-row inlet scale to one. Its clocks are \(0,u,v,u,1,1\), where \(\{u,v\}\) are the two roots of \(x^2-x+1/5\). In the notation of the previous proof, the interior split is \(l=0\). With
\[
 \mathbf h\coloneqq A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3,\qquad
 \mathbf f\coloneqq A\mathbf h,
 \tag{1}
\]
assume \(A\mathbf1=\mathbf c,\ A\mathbf c=\mathbf c^{\odot2}/2\) throughout the continuation and \(\operatorname{supp}\mathbf h=\{2\}\). The proof only needs the second of the stage-equalities at the inlet, but it holds in the intended construction. The first six values of \(\mathbf f\) at stages \(1,3,4,5,6\) are \(0,(1+\epsilon\sqrt5)/1800,(1-\epsilon\sqrt5)/1800,-1/180,0\), respectively, where \(u=(5-\epsilon\sqrt5)/10\). Thus \(v,u,1\) carry three individually nonzero, known values of \(f\). The lower triangular method at the end need not use row six as its output.

Let \(V_7\) denote its actual span of weight vectors through size seven. It contains
\[
              P_6(\mathbf c)+\mathbf f\odot P_2(\mathbf c)+\mathbb R\mathbf h .
 \tag{2}
\]
Here \(P_j\) is the space of real polynomials of degree at most \(j\). To prove independence, suppose \(P(\mathbf c)+\mathbf f\odot Q(\mathbf c)+a\mathbf h=0\). At the origin \(P(0)=0\). Multiply the relation entrywise by \(1,\mathbf c,\ldots,\mathbf c^{\odot5}\) and apply the actual order-twelve output. Because the exact polynomials for \(\mathbf h,\mathbf f\) are identically zero, this gives \(\int_0^1 P(x)x^k\,dx=0\) for \(0\le k\le5\), with the usual unit time normalization. Taking the polynomial \(P(x)/x\) as a test shows \(P=0\). The three distinct known nonzero marked values now force \(Q=0\); the second physical site forces \(a=0\).

If the inlet was measured at scale \(s\ne0\), use \(A/s,\mathbf c/s,\mathbf h/s^3,\mathbf f/s^4\) in the calculations. The scalar measure after the change of variable is the image of uniform measure under \(t\mapsto t/s\); in particular \(\int_0^1(t/s)H(t/s)^2dt=0\) forces \(H=0\) for any real nonzero \(s\). All the independence and projection statements below apply without assuming the physical final time was the inlet's time.

The goal is to rule out equality in (2). For the rest of that argument suppose these eleven vectors span \(V_7\). When \(\mathbf E\) is a formal combination of inputs of size at most six with exact polynomial \(P\), its unary extension \(A\mathbf E\) has an expression
\[
                  A\mathbf E=(JP)(\mathbf c)+\mathbf f\odot B(\mathbf c)+a\mathbf h,
                  \qquad (JP)(x)\coloneqq\int_0^x P(t)\,dt,
 \tag{3}
\]
with \(B\in P_2\). Indeed in (2) the scalar part initially is an unknown polynomial \(D\) of degree at most six. The output moments through scalar degree five give \(D-JP\perp P_5\), since the largest tree size is \(7+5=12\). Its value at the zero first row vanishes; applying the same positivity argument to \(D-JP\) proves (3). No external polynomial-trace assumption was made.

## Three inputs that isolate the first new abscissa

Use the monic product \(N=x(x-u)(x-v)(x-1)\). Consider three weight columns of the form \(P_j(\mathbf c)+\mathbf f\odot Q_j(\mathbf c)+a_j\mathbf h\), with
\[
 (P_0,Q_0)=(N,0),\quad (P_1,Q_1)=(xN,0),\quad
 (P_2,Q_2)=(-x(x-1)(2x-1)/180,\ x-1).
 \tag{4}
\]
All are combinations of trees of size at most six. The first two vanish on the first six physical rows. In the third, \(P_2\) interpolates \((1-x)f\) at \(0,v,u,1\), using stages one, three, four and five. At six the evaluation is again zero. Choose \(a_2\) to cancel the second component, which is possible since \(h_2\ne0\); \(a_0=a_1=0\). Therefore all three unary outputs also vanish at the first six rows. In (3), their polynomials \(B_j\) are now uniquely determined by their values \(-JP_j(x)/f\) at \(v,u,1\). Both real Lobatto embeddings give the *same rational polynomials*:
\[
 B_0=\tfrac{18}{5}(x-1),\qquad
 B_1=6x^2-\tfrac{36}{5}x+\tfrac65,\qquad
 B_2=-x^2+\tfrac32x-\tfrac12 .
 \tag{5}
\]

Suppose the three inputs vanish on all earlier coordinates of a new stage with clock \(x\), mark \(z\), and diagonal \(\sigma\). Lower triangularity and \(h=0\) at that stage give
\[
       JP_j(x)+zB_j(x)=\sigma(P_j(x)+zQ_j(x)),\qquad j=0,1,2 .
 \tag{6}
\]
The first two equations eliminate \(\sigma\) directly:
\((B_1-xB_0)z=xJP_0-JP_1\).
For \(x\ne1\), cancel \(x-1\), obtaining \(D(x)z=U(x)\), where
\[
       D(x)\coloneqq (12x-6)/5,\qquad U(x)\coloneqq x^3(x-1)^2/30.
 \tag{7}
\]
The midpoint cannot work: \(D(1/2)=0\) but \(U(1/2)\ne0\). Otherwise set \(E_j=DP_j+UQ_j,\ W_j=DJP_j+UB_j\). Eliminating the diagonal in (6) gives the exact identity
\[
   0=E_0W_2-E_2W_0
    =-\tfrac1{10}x^4(x-1)^4(x^2-x+1/5)^2 .
 \tag{8}
\]
Thus no new abscissa is allowed. When reusing an old abscissa we must also rule out the possibility of creating a new nonzero input for a later stage. At \(0\), (6) with \(j=0\) forces \(z=0\). At \(u,v\), it forces the old marked value because \(B_0\ne0\) there. At \(1\), *any* \(z\) still makes all three inputs in (4) zero. All three inputs thus remain zero on the new stage, and induction applies regardless of the number and chronological ordering of duplicates.

If every clock belongs to the original four, scalar quadrature cannot integrate \(N^2\): all evaluations vanish but its real integral is positive. Its degree is eight, well within order twelve. This rules out equality in (2), proving \(\dim V_7\ge12\).

The new direction need not be a second independently supported square: on this branch \(\mathbf h^{\odot2}=h_2\mathbf h\). The conclusion is a rank restriction, not an impossibility theorem for arbitrary twenty-stage methods. The calculation is exact rational/algebraic arithmetic; it is not a native Lean proof.
