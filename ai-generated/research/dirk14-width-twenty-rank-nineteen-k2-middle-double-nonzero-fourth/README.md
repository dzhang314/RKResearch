# A nonzero complement forces a genuine fourth diagonal

**Theorem (real, scoped).** In the original real ordinary lower triangular 20-stage Runge–Kutta order-fourteen window \((e_6,e_7,e_{11})=(13,14,19)\), suppose zero ordinary weighted moving coupling, \(\dim U_r=2\), \(U_r\not\subset M_4\), and \((\dim M_4,\dim M_5)=(3,5)\). After projecting just \(M_2\), suppose the complementary local clock \(\rho\ne0\). In actual retained reflected chronology there is no unweighted head-live row strictly before the fourth distinct weighted witness, and the fourth witness has both nonzero head and nonzero actual diagonal. This does not exclude the nonzero-complement chart or improve the stage interval.

We use the first three witnesses to determine the head-to-weight ratio throughout the strict fourth prefix. An extra head-only row would refund the fourth diagonal but force an impossible paired primitive determinant. Without such a row, the true marked primitive itself proves that the fourth diagonal cannot vanish.

## 1. Calibrate the whole strict fourth prefix

Write \(N'\), \(X\), \(\mathbf v\), \(\mathbf h\), and \(\overline{\mathbf r}\) for the partial projected operator, clock, ordinary weight vector, genuine moving head, and last local line. These are the same-clock projection of the true \(M_2=\mathbb R\mathbf q\) as in the [rank-three clock dispatcher](../dirk14-width-twenty-rank-nineteen-k2-rank-three-clock-dispatch/README.md); the removed pivot is the original terminal, so \(N'\) is the literal principal submatrix by original triangularity. Grade is rooted tree size minus one. The bands are
\[
 \pi M_3=\mathbb R\mathbf h,\qquad
 \pi M_4=\mathbf h\mathcal P_1(X),\qquad
 \pi M_5=\mathbf h\mathcal P_2(X)+\mathbb R\overline{\mathbf r}.
\]
The first two are forced by the actual rank-three fourth space; the third follows from the degree cap and the true rank five. The projected scalar primitive error
\[
             R(P)\coloneqq N'(\mathbf v\odot P(X))-\mathbf v\odot JP(X),
             \qquad JP(x)=\int_0^xP(t)\,dt
\]
lies respectively in these bands through degrees two, three and four. These are the actual \(M_{\deg P+1}\) errors; the projection correction uses \(N\mathbf q\in M_3\). For scalar cubics the projected commutator \(K_{N'}=XN'-N'X-(N')^2\) has output in the third band, since its genuine grade is \(M_5\) and its projection corrections use \(N\mathbf q,YN\mathbf q,N^2\mathbf q\) in \(M_4\). Also \(N'\mathbf h\in\mathbf h\mathcal P_1(X)\) by genuine unary advance of its \(M_3\) lift and the \(N\mathbf q\) correction. The entire retained weight block at \(\rho\) is a nonzero multiple of \(\overline{\mathbf r}\) by the zero-moving local weight identity. In particular a zero-weight row at \(\rho\) has zero local entry, whereas any true weighted \(\rho\) witness has nonzero local entry.

Let \(a,b,c,d\) be the labels at the actual first four distinct weighted witnesses. There are no weighted origins, and the first three contain the single non-Gauss label \(\rho\), so \(d\) is a proper Gauss label. The dispatcher proves the third diagonal is zero and
\[
                         G(a,b,c)=2ab(a+b)+c(a^2+b^2-6ab)=0 .
\]
Set \(V_2=(x-a)(x-b)\), \(V_3=(x-c)V_2\), and
\[
                      E\coloneqq JV_2,\qquad
                      P\coloneqq JV_3,\qquad Q\coloneqq J(xV_3).
\]
The output on \(V_2\) is zero at the first three witnesses, since the input is zero strictly before the third and the third is explicit. Its error is in the constant head line. The values \(E(a),E(b),E(c)\) are nonzero by the [exact algebraic-role guards](../dirk14-width-twenty-rank-nineteen-k2-last-double-nonzero-complement-exclusion/README.md), and the same units are replayed here. Thus at these witnesses \(h_i=\kappa v_i E(X_i)\) for one nonzero constant \(\kappa\). On \(V_3\) all weighted inputs in the strict fourth prefix are zero, including at every repeat of the three labels. Its scalar error has an affine head multiplier, with **no** local term, despite the fifth space's extra direction. The new guards \(P(a),P(b),P(c)\ne0\) imply this multiplier is nonzero at each of those labels. Every weighted repeat in the strict fourth prefix therefore has exactly the same ratio \(h_i/v_i=\kappa E(X_i)\) as its first witness. At an unweighted head-live row on this prefix, the same read forces the affine multiplier to have a root at that row's clock.

## 2. An extra head-only row would refund the fourth diagonal

Suppose \(o\) is such an unweighted head-live row, at clock \(\sigma\) strictly before the fourth weighted witness. Its root is distinct from \(a,b,c\) by the preceding nonzero checks. In particular it has zero local entry. The commutator on \(\mathbf v\odot V_3(X)\) is zero on the entire strict fourth prefix. Write its output as a quadratic head term plus a constant multiple of \(\overline{\mathbf r}\). The two actual proper Gauss witnesses among the first three and the actual row \(o\) give three distinct roots of that quadratic, because their heads are nonzero and their local entries are zero. The quadratic is identically zero. **Now** the actual weighted \(\rho\) witness has nonzero local entry and zero numerical output, so it kills the remaining constant local coefficient. This is not the evaluation of a pooled cancellation. At the fourth row the current input is nonzero and all preceding inputs vanish; the commutator diagonal is the negative square of the true diagonal. Thus the fourth diagonal must be zero.

On both scalar inputs \(V_3,xV_3\) the numerical outputs through that explicit fourth are zero. At \(o\), the affine multiplier of the former and the quadratic multiplier of the latter both vanish at \(\sigma\), since there are no ordinary or local entries at that row. The affine multiplier is not identically zero by §1, so the quadratic is its product with an affine polynomial. At each of the two proper Gauss witnesses \(g,h\) among the first three and at \(d\), the local term is zero. Dividing the scalar equations only by their nonzero ordinary weights, not by any head, shows \(Q\) is \(P\) times that affine polynomial at all three labels. Therefore
\[
                        \det(P(z),\,z P(z),\,Q(z))_{z=g,h,d}=0 .                \tag{1}
\]
The exact whole-quotient checks exclude (1) in every role. Thus no such early unweighted head is possible.

## 3. The fourth is neither head-silent nor explicit

With the head-only rows excluded, \(h_i=\kappa v_i E(X_i)\) holds at **every** row in the strict fourth prefix by §1; if \(v_i=0\) both sides vanish. Suppose first that \(h_d=0\) at the fourth witness. The degree-three scalar read on \(E\) is exactly primitive there and \(N'\mathbf h\) is zero there. Subtracting the two inputs at this row, only the current diagonal times the mismatch at \(d\) can contribute, so \(JE(d)=N'_{dd}E(d)\). The scalar read on \(V_3\) gives \(N'_{dd}V_3(d)=P(d)\), since all its previous inputs are zero. Thus
\[
                              JE(d)V_3(d)-P(d)E(d)=0 ,                        \tag{2}
\]
which the whole-quotient checks also exclude.

Finally suppose \(N'_{dd}=0\). For each of the four witnesses the numerical marked output satisfies \(N'\mathbf h=\kappa N'(\mathbf v\odot E(X))\) at that row. For the first three this holds from the actual prefix ratios, including the current entries; at the fourth it holds because the current diagonal is zero. Write \(N'\mathbf h=\mathbf h L(X)\), \(R(E)=\mathbf h B(X)\), \(R(V_3)=\mathbf h A(X)\), with all three multipliers affine. As \(V_3\) has zero numerical output at the four witnesses, addition of the two actual scalar/marked primitive relations gives
\[
                    \kappa v_i \bigl(JE(X_i)+P(X_i)\bigr)
                            =h_i\bigl(L-\kappa B-\kappa A\bigr)(X_i).
\]
The identity \(JE(x)+P(x)=(x-c)E(x)\) follows by integrating the derivative of \((x-c)E(x)\). The affine coefficient on the right is \(x-c\), since this equality at the first three witnesses uses \(h_i=\kappa v_i E(X_i)\ne0\). As \(d\ne c\), the fourth row therefore has \(h_d=\kappa v_d E(d)\). Now \(P(z)=-\kappa E(z)A(z)\) at \(a,b,d\). Since \(P=J(xV_2)-cE\), the [same cubic clock determinant](../dirk14-width-twenty-rank-nineteen-k2-rank-three-clock-dispatch/README.md) forces \(G(a,b,d)=0\). The polynomial \(G(a,b,x)\) already vanishes at \(c\) and is not identically zero: vanishing of its constant term for nonzero \(a,b\) gives \(a+b=0\), in which case its linear coefficient is \(8a^2\ne0\). It cannot vanish also at the distinct \(d\). Thus the true fourth diagonal is nonzero.

## Exact roles and replay

If \(\rho=c\), the two Gauss values \(a,b\) may be unordered in the checks and \(c=2ab(a+b)/(6ab-a^2-b^2)\). If \(\rho\) is first or second, exchange \(a,b\) for the symmetric checks only, so \(a=\rho\) satisfies
\[
                  (2b+c)a^2+(2b^2-6bc)a+b^2c=0 .
\]
There are 105 linear roles and 210 quadratic roles, including each actual choice of fourth proper Gauss label \(d\). The quotient arithmetic is reused from the pinned package. At the good split places the seven simple Gauss roots reduce bijectively, and the normalization denominators and quadratic leading coefficients are units. The role comparisons are evaluated in the **whole** quadratic quotient, not just on its roots present in the base residue field. Integral reduction of the normalized candidate \(\rho\) therefore makes a checked unit nonzero at every possible real candidate after passage to its number field.

Both modes check the coefficient and inner primitive guards. They test (1) and (2) at 2819 and 3877, using direct primitive integration and determinants in the second mode. The proof is real and scoped, not a whole-tableau Lean verification.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
