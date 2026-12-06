# Minimal-stage falsification of chain-only coefficient conditioning

Status: mathematical proof and exact rational-function replay. The four-stage and three-stage constructions, their signed and absolute chain derivatives, their bush derivatives, and the stability-preserving nonlinear perturbations were independently peer audited. Both constructions use the minimum possible stage count.

**Theorem.** There is a one-parameter family of real four-stage explicit RK methods of exact order four, all with the same stability polynomial as classical RK4, for which the actual componentwise relative coefficient condition numbers of every chain tree approach their theoretical minima. The absolute chain monomial factors approach their minima as well. Nevertheless the actual signed relative coefficient condition number of the four-vertex bush diverges linearly in the parameter.

Thus neither the stability polynomial nor its paid chain sensitivities, even together and even within the minimum-stage family, can detect all nonlinear elementary-weight ill-conditioning.

## 1. The tableau and its order

Let \(M>1\). Set
\[
 A=\begin{pmatrix}
0&0&0&0\\
M&0&0&0\\
-\dfrac{2M(M-1)}{2M-1}&-\dfrac{M}{2M-1}&0&0\\
1-\dfrac{M^2+M-2}{6M^2(2M^2-1)}
 &\dfrac{(2M^2+2M+1)(M-1)}{6M^2(2M^2-1)}
 &-\dfrac{(2M-1)(M^2-1)}{6M^2(2M^2-1)}&0
\end{pmatrix}
\tag{1}
\]
and
\[
 \mathbf b=\begin{pmatrix}
 \dfrac12-\dfrac1{12M^2}\\[2pt]
 -\dfrac{2M+1}{24M^2(M-1)}\\[2pt]
 -\dfrac{2M-1}{24M^2(M+1)}\\[2pt]
 \dfrac{2M^2-1}{4(M^2-1)}
 \end{pmatrix}.
\tag{2}
\]
The row sums are \(\mathbf c=(0,M,-M,1)^\top\). The choice of the opposite large abscissae is deliberate: their small signed output weights preserve all low quadrature moments, although the magnitudes of the separate cubic contributions grow without bound.

Here are all the order conditions directly. The output weights are the degree-three interpolation quadrature weights at the four distinct clocks. Equivalently, their formulas give
\[
 b_2+b_3=-\frac{2M^2+1}{12M^2(M^2-1)},\qquad
 b_2-b_3=-\frac1{4M(M^2-1)}
\]
and hence
\[
 \mathbf b^\top\mathbf1=1,\quad
 \mathbf b^\top\mathbf c=\frac12,\quad
 \mathbf b^\top\mathbf c^{\odot2}=\frac13,\quad
 \mathbf b^\top\mathbf c^{\odot3}=\frac14.
\tag{3}
\]
Put \(C=\operatorname{diag}(\mathbf c)\). The last two nontrivial column equations in (1) were chosen to enforce
\[
             b_4a_{43}=b_3(1+M),\qquad
             b_3a_{32}+b_4a_{42}=b_2(1-M).
\]
Together with the row sums and (3), these give the whole identity
\[
                         \mathbf b^\top\! A
                              =\mathbf b^\top(I-C).
\tag{4}
\]
Indeed the sum of the four entries on either side is \(1/2\) and the fourth entry vanishes, so the first equation follows from the second and third.

It follows that
\[
 \mathbf b^\top\! A\mathbf c=\frac12-\frac13=\frac16,\qquad
 \mathbf b^\top\! A\mathbf c^{\odot2}=\frac13-\frac14=\frac1{12}.
\tag{5}
\]
The single longest chain has the weight
\[
 \mathbf b^\top\! A^2\mathbf c
       =b_4a_{43}a_{32}a_{21}
       =\frac1{24},
\tag{6}
\]
as follows at once from
\(b_4a_{43}=-(2M-1)/(24M^2)\) and \(a_{32}=-M/(2M-1)\).
Finally (4) gives
\[
        \mathbf b^\top\! CA\mathbf c
          =\mathbf b^\top\! A\mathbf c-\mathbf b^\top\! A^2\mathbf c
          =\frac18 .
\tag{7}
\]
Equations (3),(5)–(7) are precisely all eight order-at-most-four conditions. The next chain is zero because \(A^4=0\), so the method has exact order four.

The construction is minimal-stage: an explicit order-four method must have a nonzero chain with three edges, hence at least four stages. Its full-series realization is minimal as well: the four distinct clocks separate every stage, and every output weight is nonzero. The weight-vector algebra therefore spans all four stage coordinates (already by powers of \(\mathbf c\)), and output stump rows given by those coordinate indicators span their dual. The tree/stump pairing rank is four.

## 2. Actual signed chain derivatives

For the \(n\)-vertex chain, write \(f_n=\mathbf b^\top\! A^{n-1}\mathbf1\). Define
\[
 \kappa_n\coloneqq
    n!\left(\sum_i|b_i\,\partial_{b_i}f_n|
              +\sum_{i>j}|a_{ij}\,\partial_{a_{ij}}f_n|\right).
\tag{8}
\]
This is the actual signed-polynomial first derivative norm for independently bounded relative coefficient perturbations. Euler homogeneity and the exact chain equation give \(\kappa_n\ge n\).

For \(M>1\), the signs in (1)–(2) are
\[
 \begin{array}{c|rrrr}
 &b_1&b_2&b_3&b_4\\\hline
 \text{sign}&+&-&-&+
 \end{array},
 \qquad
 (a_{21},a_{31},a_{32},a_{41},a_{42},a_{43})
                    \text{ have signs }(+,-,-,+,+,-).
\]
In particular \(a_{41}>0\), as its subtracted fraction in (1) is less than one.

The first condition number is merely the absolute sum of the output weights, so
\[
                \kappa_1-1=2(|b_2|+|b_3|)
                       =\frac{2M^2+1}{6M^2(M^2-1)}.
\tag{9}
\]
For the second chain, the relative output derivatives are the numbers \(b_i c_i\), and only \(b_2c_2\) is negative. The relative stage derivatives are \(b_i a_{ij}\); among these only \(b_2a_{21}\) and \(b_4a_{43}\) are negative. Both signed sums equal \(1/2\). Thus
\[
 \begin{split}
 \kappa_2-2&=8|b_2|M+4b_4|a_{43}|\\
            &=\frac{2M+1}{3M(M-1)}
                            +\frac{2M-1}{6M^2}.
 \end{split}
\tag{10}
\]
For the third chain there are four possible nonzero path monomials,
\[
 b_3a_{32}a_{21},\quad b_4a_{42}a_{21},\quad
 b_4a_{43}a_{31},\quad b_4a_{43}a_{32}.
\]
All are positive by the signs above. Every signed relative derivative is a sum of such monomials, so homogeneity is attained without a negative derivative part. For the fourth chain there is just the positive monomial (6). Consequently
\[
                              \kappa_3=3,\qquad \kappa_4=4 .
\tag{11}
\]
The largest excess of the four is (10) (indeed \(|b_2|>|b_3|\) and \(M>1\)). In particular
\[
               \max_{1\le n\le4}(\kappa_n-n)
                           =M^{-1}+O(M^{-2}).
\tag{12}
\]

The absolute monomial chain factors \(\chi_n=n!|\mathbf b|^\top|A|^{n-1}\mathbf1\) do not rescue this comparison: \(\chi_1-1\) equals (9),
\[
                    \chi_2-1=
                \frac{2M+1}{6M(M-1)}
                    +\frac{2M-1}{6M^2},
           \qquad \chi_3=\chi_4=1 .
\tag{13}
\]
Thus the entire absolute chain profile also tends to its ideal values. All these tableaux have the same stability polynomial
\(1+z+z^2/2+z^3/6+z^4/24\), since they are explicit four-stage order-four methods. The example therefore holds even at fixed stability region and fixed minimum stage count.

## 3. The nonlinear coefficient derivative grows without bound

For the four-vertex bush \(t\), the elementary weight is \(w_t=\mathbf b^\top\mathbf c^{\odot3}\) and \(t!=4\). Its actual relative coefficient condition number, with the same convention as (8), is
\[
 \begin{split}
 \kappa_t
  &=4\sum_i |b_i|\left(|c_i|^3+
                          3c_i^2\sum_j|a_{ij}|\right).
 \end{split}
\tag{14}
\]
This follows by differentiating \(b_i c_i^3\) in the output weights and in the row entries defining \(c_i\), not by substituting an absolute majorant for the derivative.

The second and third row absolute sums equal \(M\), while the fourth equals \(1+2|a_{43}|\). Consequently (14) is
\[
 \begin{split}
 \kappa_t
   &=16M^3(|b_2|+|b_3|)+16b_4+24b_4|a_{43}|\\
   &=\frac{8M}{3}+8+\frac4{M-1}
                              +\frac{2M-1}{M^2}.
 \end{split}
\tag{15}
\]
This diverges linearly with \(M\), in stark contrast to (12). More precisely the product of the maximal chain excess and the bush condition number tends to \(8/3\).

The mechanism is visible in the order condition itself: \(b_2M^3\) and \(b_3(-M)^3\) have opposite signs, grow in magnitude like \(M/12\), and nearly cancel. The exact chain weights involve different products and do not record this cancellation. This is an intrinsic coefficient-perturbation obstruction, not a claim that the realized roundoff grows on every test ODE. It shows why a general accuracy scorecard must retain some genuinely nonlinear tableau information, even within the classical four-stage order-four family.

The companion replay verifies all eight order conditions symbolically as rational functions of \(M\), the next vanishing chain, the signs for the entire range \(M>1\) (by shifting the numerator and denominator polynomials by one), and the exact signed, absolute-chain and bush derivative formulas. It does not rely on fitting numerical values.

## Appendix: an even smaller order-three example

The same phenomenon first becomes possible among paid tree conditions at order three. There is a particularly short minimal three-stage witness. For \(M>4/3\), set
\[
 A=\begin{pmatrix}
0&0&0\\
M&0&0\\
-\dfrac{M(3M-4)}{3M-2}&-\dfrac{2M}{3M-2}&0
\end{pmatrix},
\qquad
 \mathbf b=\begin{pmatrix}
 1-\dfrac1{3M^2}\\[2pt]
 \dfrac{3M+2}{12M^2}\\[2pt]
 \dfrac{2-3M}{12M^2}
 \end{pmatrix}.
\tag{16}
\]
The clocks are \((0,M,-M)^\top\). The output weights sum to one, and
\(b_2-b_3=1/(2M)\), \(b_2+b_3=1/(3M^2)\) give
\(\mathbf b^\top\mathbf c=1/2\) and
\(\mathbf b^\top\mathbf c^{\odot2}=1/3\).
The only three-vertex chain weight is
\[
                   b_3a_{32}a_{21}=\frac16 .
\]
These are all four order-at-most-three equations, and the next chain is zero. Thus (16) has exact order three with the minimum three stages. It is also a minimal full-series realization, by its distinct clocks and nonzero output weights.

Here \(b_2>0,b_3<0\), while the third row entries of \(A\) are both negative. Every nonzero path product of positive length from the output is therefore positive: at length one this follows immediately from the signs, and the sole length-two path is the positive chain product above. Consequently, with the normalization (8),
\[
           \kappa_1-1=\frac{3M-2}{6M^2},\qquad
                 \kappa_2=2,\quad\kappa_3=3 .
\tag{17}
\]
The absolute chain monomial excesses are the same first excess and two zeros. But the actual relative derivative of the exact three-vertex bush weight \(\mathbf b^\top\mathbf c^{\odot2}\) has condition number
\[
                   9M^2(|b_2|+|b_3|)=\frac{9M}{2}.
\tag{18}
\]
Indeed the last two row absolute sums both equal \(M\), so the differentiated output and row contributions have the displayed factor of nine, and \(|b_2|+|b_3|=1/(2M)\). This is the smallest paid-order example of the obstruction: orders one and two have only chains. Its stability polynomial is the fixed third-order truncated exponential. The companion script verifies (16)–(18) identically, including the signs for \(M>4/3\).

For order two, chain-only information can already miss nonlinear *truncation*, even with nonnegative coefficients: the two-stage tableau \(a_{21}=M,\ b_2=1/(2M),\ b_1=1-b_2\) for \(M>1/2\) has exact order two and ideal paid chain conditioning, but its first bush residual at order three equals \(3M/2-1\). This is distinct from the paid-weight coefficient-conditioning phenomenon of (16)–(18).


## Stability-preserving nonlinear perturbations

The examples above establish a discrepancy between the chain and nonlinear condition numbers. In fact the discrepancy holds even when the admissible coefficient perturbations are required to preserve every chain weight exactly, together with all the lower-order conditions.

Let \(T\) be a lower triangular invertible matrix satisfying \(T\mathbf1=\mathbf1\). Then
\[
  \widetilde A=TAT^{-1},
       \qquad \widetilde{\mathbf b}^{\top}=\mathbf b^\top T^{-1}
\tag{19}
\]
defines an explicit tableau with
\(\widetilde{\mathbf c}=T\mathbf c\). Strict triangularity is preserved under lower triangular similarity, and
\[
       \widetilde{\mathbf b}^{\top}\widetilde A^j\mathbf1
                      =\mathbf b^\top\! A^j\mathbf1
                 \qquad(j\ge0).
\tag{20}
\]
In particular the stability polynomial is unchanged exactly, for every sufficiently small finite perturbation, not only to first order.

For (16), choose \(T\) equal to the identity except that the second row is \((-\varepsilon,1+\varepsilon,0)\). Then \(\widetilde c_2=(1+\varepsilon)M\), \(\widetilde b_2=b_2/(1+\varepsilon)\); \(c_1=0\), \(c_3=-M\), and \(b_3\) are unchanged. All order-at-most-two equations hold exactly by (20). But the normalized three-vertex bush residual changes by
\[
  3\left(\widetilde{\mathbf b}^\top
                 \widetilde{\mathbf c}^{\odot2}
                 -\mathbf b^\top\mathbf c^{\odot2}\right)
            =3b_2M^2\varepsilon
            =\frac{3M+2}{4}\varepsilon .
\tag{21}
\]
The relative tangent at \(\varepsilon=0\) has magnitude at most one in every coefficient for \(M\ge2\). Indeed \(a_{21}\) scales by \(1+\varepsilon\), while \(a_{32}\) and \(b_2\) scale by its reciprocal. The changes to \(a_{31}\) and \(b_1\) are respectively \(\varepsilon a_{32}/(1+\varepsilon)\) and \(\varepsilon b_2/(1+\varepsilon)\), and both \(|a_{32}/a_{31}|\) and \(|b_2/b_1|\) are at most one in this range.

For the order-four construction (1)–(2), there is one additional lower-order equation to preserve: the three-vertex bush. Scale the second and third rows of \(T\) about their common zero first clock, so these rows are \((-\varepsilon,1+\varepsilon,0,0)\) and \((-\theta,0,1+\theta,0)\), respectively, where
\[
                   \theta=-\frac{b_2}{b_3}\varepsilon .
\tag{22}
\]
The clocks and output weights at stages two and three scale reciprocally as above. Hence
\[
     \widetilde{\mathbf b}^\top
                   \widetilde{\mathbf c}^{\odot2}
                        -\mathbf b^\top\mathbf c^{\odot2}
             =M^2(b_2\varepsilon+b_3\theta)=0 .
\]
Together with (20), this preserves all order-at-most-three equations exactly. The normalized four-vertex bush residual changes by
\[
 4M^3\left[b_2\big((1+\varepsilon)^2-1\big)
             -b_3\big((1+\theta)^2-1\big)\right].
\tag{23}
\]
Its derivative at zero is
\[
               16b_2M^3=-\frac{2M(2M+1)}{3(M-1)} ,
\tag{24}
\]
whose magnitude diverges linearly with \(M\).

The relative tangent is uniformly bounded by six for \(M\ge2\). To see this directly, put \(\theta'=-b_2/b_3\), so \(|\theta'|\le5\). The relative stage derivatives at zero, in the order of entries used in Section 2, are
\[
 \left(1,\ \theta'+a_{32}/a_{31},\ \theta'-1,\
         (a_{42}+\theta'a_{43})/a_{41},\ -1,\ -\theta'\right).
\]
The relative output derivatives are \((0,-1,-\theta',0)\). These formulas follow by multiplying out (19). In the stated range \(|a_{32}/a_{31}|\le1/2\), and \(|a_{42}/a_{41}|,|a_{43}/a_{41}|\le1/4\). Dividing the tangent by six therefore yields an admissible unit relative coefficient direction.

Thus even if the maximal relative coefficient perturbation is bounded and the complete linear stability function and every lower-order equation must remain unchanged, the nonlinear order-\(p\) bush sensitivity can grow without bound at the minimum stage count, for \(p=3,4\). The companion replay also verifies the chain invariance, lower-order bush equality, and (21),(23) as rational identities in \(M\) for \(\varepsilon=\pm1/100\), and checks the uniform ratio bounds by shifting \(M\) by two. The proofs of (19)–(24) hold for every sufficiently small real \(\varepsilon\).
