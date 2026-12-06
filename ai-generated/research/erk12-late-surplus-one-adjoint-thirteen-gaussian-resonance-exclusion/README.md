# The first cubic-varying clock cannot be Gaussian in the thirteen-clock chart

**Theorem.** Consider the real nineteen-stage, thirteen-clock neutral aligned late-surplus chart with head-one single-clock second adjoint and an interior minimal donor with three genuine Gaussian recipients. Its first cubic-varying abscissa \(e=2s\) is not one of those Gaussian nodes. This covers the remaining positive fixed choice for the second cubic-varying clock. Neither the non-Gaussian-\(e\) charts nor the unrestricted real ERK12 interval \(19\)–\(20\) are decided here.

If \(e\) is Gaussian the second varying label \(H\) cannot be [nonfixed](../erk12-late-surplus-one-adjoint-thirteen-resonant-gaussian-nonfixed-exclusion/README.md) or the [origin](../erk12-late-surplus-one-adjoint-thirteen-resonant-gaussian-origin-exclusion/README.md). Write \(h=H/s\) for the remaining positive fixed one. By the [first-nine-stage theorem](../erk12-late-surplus-one-adjoint-thirteen-resonant-positive-fixed-prefix/README.md) the six nonzero clean abscissae are \(1,2,h,a,b,x\) in normalized coordinates: \(a,b\) are the other Gaussian nodes and \(x\) the remaining nonfixed, non-Gaussian one. All precede the first truthful positive fixed stage; the only additional numerical clean predecessor is 0. There are two cubic classes on 2, only one nonzero cubic class on \(h\) in the prefix, and no late input to it. The [preceding exclusion](../erk12-late-surplus-one-adjoint-thirteen-resonant-positive-fixed-alignment/README.md) puts \(x\) among the first four labels.

The first four distinct nonzero clean labels are \(1,2,x,z_0\), allowing either order for the last two. Denote the fifth and sixth by \(w,l\). Up to assigning the ordinary Gaussian names \(a,b\), exactly these cases remain:
\[
\begin{array}{c|ccc|c}
 & z_0&w&l&\text{free cubic }k\\ \hline
 A&h&a&b&v_a\\
 B&a&b&h&v_h\\
 C&a&h&b&v_h
\end{array}
\]
In particular the ordinary Gaussian labels are regarded as ordered, not interchangeable weights. We prove that the actual six early rows would require an impossible joint rank. Two scalar parameters suffice: the unknown abscissa \(x\), whose row is aligned, and the cubic \(k\). No precursor coefficient or numerical abscissa is rounded or sampled.

## Recover the marked values on the five known labels

Use the earlier definitions \(u_z=(z-2)v_z\), \(P=z^2(z-2)/4,\ B=(z-2)P,\ J=z^3(3z^2-15z+20)/48,\ D_0=-(z-2)(z+7)/4,\ K=J+D_0P\).
On the aligned rows \(1,2,z_0,x\) both inputs \(u,\chi\) agree with \(B,K\), including both classes at 2. On \(w\),
\[
                         \chi_w=J(w)+D_0(w)v_w,\qquad v_w\ne P(w).
\]
Let \(\kappa\) be the common ratio \(\chi_h/u_h\) on the early (nonzero-cubic) class at \(h\); the later class there is truthful. The two constant-defect Gaussian means are exactly
\[
      \omega_a(a-h)u_a+\omega_b(b-h)u_b=0,\qquad
      \omega_2/3+\omega_a\chi_a+\omega_b\chi_b
                         =\kappa(\omega_a u_a+\omega_b u_b).
\]
These determine all \(u,\chi\) on \(1,2,h,a,b\) in terms of \(k\). In A, \(\kappa=K(h)/B(h)\), \(u_a=(a-2)k\), and \(\chi_a=J(a)+D_0(a)k\); solve the two means for \(u_b,\chi_b\). In B and C, \(a\) is aligned, so \(u_b\) is known. In B, \(w=b\) also gives \(\chi_b\); solve the second mean for \(\kappa\), then \(\chi_h=\kappa(h-2)k\). Its denominator \(\omega_a u_a+\omega_b u_b=\omega_a B(a)(b-a)/(b-h)\) is nonzero. In C, \(\kappa=(J(h)+D_0(h)k)/((h-2)k)\) gives \(\chi_b\); this only divides by the actual nonzero cubic at \(h\).

## Use all columns on the same tableau

At the last label \(l\), set \(c=4(\chi_l-J(l)-D_0(l)v_l)/5\). If \(\lambda\) is the grouped original incoming coefficient there from \(w\), then \(\lambda(u_w-B(w))=c\) by the original quartic difference. As [proved for these same two primitives](../erk12-late-surplus-one-adjoint-thirteen-resonant-positive-fixed-alignment/README.md), the corrected grade-six primitives \(Y,V\) for the marked inputs \(\chi,Zu\) equal \(I_K(z),I_{zB}(z)\) on every prefix row except \(l\), where the respective corrections are \(-c(w+7)/4,cw\). Here \(I_S(z)=\int_0^z S(t)\,dt\). The fixed marker is \(m_z=F(sz)\), with \(F(y)=y(132y^5-330y^4+300y^3-120y^2+20y-1)\); no prefix row is terminal.

Each of \(Y,V,m\) agrees on the two classes at 2 and therefore has values in the span of the **same five** columns
\[
                     u,\ Zu,\ Z^2u,\ \chi,\ Z\chi .
\]
Use their six-row evaluations on \(1,2,h,a,b,x\). Form one six-column determinant of these five columns and \(m\), and all seven six-column determinants taken from these five columns together with \(Y,V\). Every determinant must vanish: this does not assume that any chosen five columns are independent. In particular this joint condition keeps the minors with both primitive columns even if a separate five-row fit loses rank.

For the last row use the indeterminate \(X\) and the aligned values \(B(X),K(X),I_K(X),I_{zB}(X),F(sX)\), with the indicated powers of \(X\) on the marked columns. The other rows do not depend on \(X\). Each determinant is polynomial of degree at most six in \(X\). All vanish at \(1,2,z_0\), where the aligned row coincides with an existing row (up to the nonzero scale specified below), and at zero, where every scalar entry vanishes. Without the marker they vanish to order at least two at zero. Divide the marker determinant by \(X(X-1)(X-2)(X-z_0)\), the other seven by \(X^2(X-1)(X-2)(X-z_0)\). These factors are nonzero at the true \(x\). We obtain one quadratic \(c_0+c_1X+c_2X^2\) and seven lines \(A_i+B_iX\), all required to vanish at the same \(X=x\).

The coefficients have degree at most \(d=2,1,2\) in \(k\) in A,B,C respectively. In A only rows \(a,b\) depend on \(k\), both affinely, with the last-row primitive corrections also affine. In B just the \(h\) row depends on \(k\), affinely. In C multiply the entire known \(b\) row by \(k\); it is then affine, including both primitive corrections, since its possible denominator is \(k\). The \(h\) row is affine and all others constant. These degree bounds justify the verifier's reconstruction from \(d+1\) exact evaluations; the evaluations are not assumptions on the tableau.

## Eliminate both unknowns without losing degree-drop branches

A common root \(x\) requires all 21 determinants \(A_iB_j-A_jB_i\) and all seven expressions \(c_0 B_i^2-c_1 A_iB_i+c_2 A_i^2\) to vanish. No \(B_i\) is divided out. These polynomials have \(k\)-degrees at most \(2d\) and \(3d\). In A,C all have the structural factor \(k-P(w)\): at that value the fifth row \(w\) is itself aligned, so taking \(X=w\) duplicates that row, with the normalization denominators nonzero. Both primitives still take their pure values at \(w\), and in C \(P(h)\ne0\). The factor can be divided out since the true fifth label has \(v_w\ne P(w)\). There is no such division in B.

At the common place of the fixed Gaussian number field above \(10{,}000{,}019\), all original fixed-field denominators and all interpolation divisions are units. For every choice of five donors, three indices of \(e\), either ordering of \(a,b\), and six positive fixed \(H\), the 28 resulting polynomials attain their respective full degree bounds and have joint gcd one, separately in A,B,C. Thus they cannot have a common characteristic-zero root. For instance, a full-degree first polynomial has unit leading coefficient at this place; any common root would be integral at a prolongation and would give a common root over an algebraic closure of the residue field. This argument is about necessary scalar polynomials, not a presumption that the unknown tableau lies in the valuation ring.

This exhausts the positive-fixed-secondary prefix and hence the entire Gaussian-\(e\) chart.

Run the shared input verifier and the exact Python replay with SymPy and python-flint.
