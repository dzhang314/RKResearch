# A Hermite rank obstruction forces the ninth row to preserve the low defect rank

Retain the first eight physical rows of either original radical-clock donor. In the [disjoint, live-origin, degree-nine 14+6 chart](../dirk14-degree-nine-six-new-jacobi-obstruction/README.md), suppose rows 1, 8, 10, and 11 are measured, have distinct nonzero reflected clocks, and are exact on all stage profiles through size seven. The ninth row can be replaced freely, subject to retaining \(\dim F_6=4\) as required by the old decoder. **An order-fourteen completion requires \(\dim F_7=5\) on these first nine rows.** In particular the entire rank-six region of the [five-parameter pilot family](../dirk14-degree-nine-five-parameter-ninth-row/README.md) is excluded, and there are at most 24 possible ninth abscissae. This result does not exclude an unrestricted twenty-stage DIRK method or a different starting block.

The key observation is not a large order-condition calculation. If the ninth row introduces another independent seventh-order defect, the errors of two distinct later rows would have to be proportional on four polynomials. Hermite interpolation says that they **cannot** be proportional, for any choice of the two rows.

## Independent quadrature residuals

Let \(u_1,\ldots,u_k\) be distinct nodes, and let \(B\) be a polynomial nonzero at these nodes. For arbitrary real coefficients \(a_{ir}\), the following \(k\) functionals on polynomials of degree at most \(2k-1\) are linearly independent:
\[
 R_i(f)\coloneqq \sum_{r=1}^k a_{ir}(Bf)'(u_r)-B(u_i)f(u_i). \tag{1}
\]
Indeed Hermite interpolation makes all \(k\) values and \(k\) first derivatives independent coordinates. In any relation \(\sum_i w_i R_i=0\), the coefficient of \(f'(u_r)\) first gives \(\sum_i w_i a_{ir}=0\) since \(B(u_r)\ne0\). The coefficient of \(f(u_r)\) then gives \(-w_rB(u_r)=0\). This proves independence. Triangularity, signs of the coefficients, and distinctness of their diagonal entries are irrelevant to (1).

## The new defect would determine the entire ninth column on the measured rows

Denote the old stage abscissae by \(c_i\) and use \(F_n\) for the span of original stage defects through size \(n\). The first eight rows have \(\dim F_7=5\). If adding row 9 raises it to six, the kernel of restriction to the first eight rows is exactly the ninth coordinate axis. In particular \(\mathbf e_9\) is a linear combination of genuine defects through size seven on these nine rows. All subsequent measured old stages are exact through size seven; hence through row 11 that same linear combination is still \(\mathbf e_9\), with zeros at 10 and 11.

The [Jacobi condition](../dirk14-degree-nine-jacobi-ninth-rigidity/README.md) makes every eighth-order defect on these sites a multiple of \(j(y)=yJ_6(1-y)\), where \(y\) denotes the physical abscissa. Applying \(A\) to a size-seven stage defect gives a combination of eighth-order defects; applying \(A\) to lower ones vanishes on measured rows. Therefore one constant \(\eta\) satisfies
\[
 a_{i9}=(A\mathbf e_9)_i=\eta j(c_i)\qquad(i=10,11). \tag{2}
\]
No division by a Jacobi value, individual stage coefficient, or output weight is involved.

## Why the four polynomials are precisely derivatives of quartic multiples

The first eight rows admit a unique decomposition into scalar degree at most three and four independent columns in \(F_6\), by a physical eight-by-eight minor. Write \(p_{\mathbf f}\) for the polynomial part of \(\mathbf f\) there. Put \(s=c_8\ne0\); row 1 is the zero row, and row 8 is exact through size eight in the original donor. For \(m=4,5,6\), and for \(\mathbf d=C^3(A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3)\), consider
\[
 P_m(Y)\coloneqq Y^m-p_{\mathbf c^{\odot m}}(Y),\qquad
 P_d(Y)\coloneqq p_{\mathbf d}(Y),\qquad
 B(Y)\coloneqq Y^2(Y-s)^2. \tag{3}
\]
All four polynomials vanish at 0 and \(s\): the low defects vanish at both sites, and so does \(\mathbf d\). Their integrals from 0 to \(s\) vanish as well. In fact row 8 integrates scalar powers through six, kills \(F_6\), and has \((A\mathbf d)_8=0\) by its exactness through size eight. The three \(P_m\) are monic of degrees 4, 5, and 6. The fourth is nonzero of degree at most three, since \(\mathbf d\notin F_6\) on these eight rows. Thus the four polynomials are independent.

It follows that their span is exactly
\[
 \{(Bf)' : \deg f\le3\}. \tag{4}
\]
Indeed a polynomial of degree at most six vanishing at 0 and \(s\), whose integral from 0 to \(s\) is zero, has a primitive with double zeros at both endpoints. Its primitive normalized to vanish at zero is therefore \(Bf\) for a cubic or lower-degree \(f\). This four-dimensional description uses only the endpoint and rank hypotheses.

## The contradiction already occurs at rows 10 and 11

For each of the four polynomials \(P\) in (3) there is a scalar \(\lambda(P)\), independent of \(i\), such that
\[
 \sum_{r=10}^{i} a_{ir}P(c_r)-\int_0^{c_i}P(Y)\,dY
       =\lambda(P)j(c_i)\qquad (i=10,11). \tag{5}
\]
To see why, take the scalar input \(\mathbf c^{\odot m}\). Subtract its old cubic polynomial part and its four old low-defect columns, extending those actual columns to row 11. The residual is zero on 1–8, arbitrary at 9, and \(P_m(c_r)\) at 10 and 11 because the low defects vanish there. The action of row \(i\) on the polynomial part is its integral; it kills the four low defects. Its correction from the ninth entry is a constant times (2). Finally the actual scalar primitive defect is zero for \(m=4,5\), and a multiple of \(j\) for \(m=6\). These are exactly the assertions in (5). For \(\mathbf d\) the residual at 10 and 11 is instead \(-P_d(c_r)\), since \(\mathbf d\) vanishes there; the actual \(A\mathbf d\) is an eighth-order defect, again a multiple of \(j\). Moving that term to the other side gives the same form (5).

Since (3) is a basis, (5) defines one common linear functional \(\lambda\) on (4). Set \(u=c_{10}\) and \(v=c_{11}\), both distinct from each other and from \(0,s\). For \(P=(Bf)'\), its integral in (5) is \(B(c_i)f(c_i)\). Thus the two left sides of (5) are exactly the functionals (1) on cubics, with \(a_{10,11}=0\) by causality. Equation (5) says they span at most one dimension, whereas (1) says they span two. This contradiction also covers zero values of \(j(u)\) or \(j(v)\).

Hence row 9 must retain rank five at size seven. The finite clock reduction and the two possible rows at the original exceptional clock come from the [ninth-row calculation](../dirk14-degree-nine-five-parameter-ninth-row/README.md). Nothing here establishes sufficiency of those remaining rows. The abstract proof of (1) is independent of the particular seeds, so the same argument applies to other cores once the stated old ranks, endpoint integrals, isolated coordinate, and common defect direction have been justified.

The replay checks the symbolic confluent determinant \(B(u)B(v)(v-u)^4\), the two actual decompositions and cubic spaces, and both anchor entries for all 200 original trees through size eight. It uses outward real arithmetic; this packet is not a Lean formalization.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
