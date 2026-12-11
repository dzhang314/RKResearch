# M6-double: all zero-pool two-reverse-core tableaux excluded by an unanchored primitive bank

**Theorem.** No original real ordinary lower triangular twenty-stage order-fourteen Runge–Kutta tableau has the original ranks
\[
                 (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,17,18,19,20),
                    \qquad \dim U_r=2,
]
and zero numerical pool of its escaping reverse head at every clock.

This completes the entire zero-pool, two-reverse-core M6-double branch, including non-C(2) and the genuine extra forward scalar \(L_7\) line. It does not exclude the nonzero-pool branch or change the unrestricted real stage interval. The new argument is a universal **unanchored** numerical obstruction requiring only scalar degrees through five and marked degrees through one. It never uses scalar degree six, the primitive of a quadratic mark, or the absence of the grade-seven scalar leakage.

## 1. The last genuine branch earns the unanchored bank with no base-live zero

The [complete fixed-grid C(2) exclusion](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-c2-complete/README.md), [non-C(2) zero-pool rank dispatch](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-nonc2-rank-dispatch/README.md), and [final fourth-rank reduction](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-nonc2-fourth-rank/README.md) give the following sole surviving branch. Grades are rooted order minus one; \(F_j\) denotes the actual pure forward space. Write \(U=U_f\) for its genuine maximal clock-invariant part in \(F_6\). There are seven raw head-support labels, \(\dim U=3, f_3=2, F_3\subset U\), and
\[
               F_4=U+\mathbb Rh,\quad F_5=U+h\mathcal P_1,
                       \quad F_6=U+h\mathcal P_2
\tag{1}
\]
for an actual grade-four head \(h\). The only surviving grade-seven allocation has an extra pure scalar \(L_7(\mathbf c)\) line. The pointwise terminal relation \(e_s=H_s(\mathbf c)+u_s\), \(u_s\in U\), gives the ordinary mesh of the seven roots of the normalized degree-seven \(H_s\), plus the literal terminal. Every off-grid nonterminal fibre indicator belongs to \(U\). If the full forward quotient along \(U\) has a base-live zero, then \(H_s(0)=0\) and the fixed Lobatto mesh is earned. Section 1 of the final fourth-rank reduction proves that the complete reverse fixed-grid zero-pool exclusion transfers then, without needing original C(2). Thus a surviving full forward quotient has **no base-live zero at all**.

Use the true causal local projection \(\pi\) along this \(U\), zero reinsertion \(E\), \(T=\pi A E\), \(\beta=\pi\mathbf1\), \(W=\pi h\), and \(X\) the actual retained clock diagonal. Scalar quadrature remains exact through thirteen under the projected ordinary linear functional \(b^{\mathsf T}E\), because every localized pure direction has zero ordinary pairing. By (1) the omitted \(AU\) correction advances only inside \(F_5\), with affine projected head multiplier. The actual scalar primitive error through degree four is in \(F_5\) and through degree five in \(F_6\). The marked lifts \(h,Ch\) are true grades four/five. Hence
\[
\begin{array}{c|cc}
  \deg p\le&4&5\\\hline
 T(\beta p)-\beta Jp\text{ belongs to}&W\mathcal P_1&W\mathcal P_2
\end{array}
                         \qquad TW\in W\mathcal P_1,\quad T(XW)\in W\mathcal P_2,
                 \qquad Jp(x)=\int_0^x p(t)\,dt .
\tag{2}
\]
These are genuine laws for **unanchored** scalar inputs, including constants. No grade-seven primitive is used. 

We now prove that the bank (2) is impossible for a triangular array with no base-live zero and enough distinct nonzero base-live labels. The exact scalar moments ensure at least seven such labels: otherwise \(x\prod(x-\xi)^2\), over the at most six nonzero labels, is a degree-at-most-thirteen polynomial with zero scalar discrete value but strictly positive integral.

Retain at each clock the earliest independent numerical pairs \((\beta_i,W_i)\), reconstructing every dependent pair linearly from earlier pairs at the same clock and every zero pair by zero. All inputs and outputs in (2) are fixed by this reconstruction and the new array is triangular. Since no base-live zero exists, at clock zero there is at most one head-only row after this compression; no unanchored scalar term is improperly deleted. The distinct base-live labels are unchanged. We continue to write \(T,\beta,W,X\) for this actual numeric array. It is not claimed to be a smaller nonlinear RK tableau.

The actual commutator \(K=XT-TX-T^2\) has the following two low consequences of (2):
\[
\begin{aligned}
 K(\beta p-WR)&\in W\mathcal P_2
                                  &&(\deg p\le4,\ R\text{ constant}),\\
 K(\beta p)&\in W\mathcal P_1
       &&\bigl(\deg p\le3,\ T(\beta p)-\beta Jp\in\mathbb R W\bigr).
\end{aligned}
\tag{3}
\]
For the first expansion, the first primitive error is affine, its next clock and marked advances are quadratic, and the scalar \(xp,Jp\) have degree at most five. The constant marked input's next shift is affine. For the second, the first primitive error is constant, \(xp,Jp\) have degree at most four, and both next marked/clock advances are affine. Scalar parts cancel by \(xJp-J(xp)-J^2p=0\). At a first nonzero input entry the commutator is minus the squared actual diagonal times that entry. Enough earlier distinct live-head zero entries of a capped multiplier force it identically zero.

## 2. The first three rows are proper and live, and the fourth is explicit

A proper debut means the first nonzero-base row at a distinct nonzero clock. All other retained rows are extras.

Let \(a,b\) be the first two distinct proper labels. The unanchored family \((x-a)(x-b)\mathcal P_2\) of degree at most four has zero inputs and outputs through the strict third proper-debut prefix, because no base-live zero exists. Its primitive values at \(a,b\) have rank two: already on the two-dimensional affine factor family a primitive vanishing at both would have five roots counted with multiplicity (zero and the two double roots) in degree at most four. By (2) these outputs fit an affine head multiplier. Thus both proper representatives have nonzero heads. A fresh head-only extra, or an independent same-clock pair at either proper label, would force all these affine multipliers to have a common root at its actual clock (in the repeated case use both independent zero-output equations). This would leave rank at most one, impossible. Hence the first two retained rows are uninterrupted proper live-head debuts.

Let \(c\) be the third proper label. The unanchored family
\[
                          V_3\mathcal P_2,qquad
                         V_3=(x-a)(x-b)(x-c)
\]
has degree at most five and zero inputs and outputs through the strict fourth proper-debut prefix. Its three primitive values at \(a,b,c\) are independent: a kernel primitive of degree at most six would have three double roots and the distinct origin root. These outputs fit quadratic head multipliers by (2), of dimension three. It follows by the same extra-root and local independent-pair argument that all three heads are live and there is no extra before the fourth proper debut. Therefore the first four actual rows are distinct nonzero proper labels \(a,b,c,d\), the first three head-live. For the scalar input \(\beta V_3\), the first three inputs vanish and the actual commutator in the first line of (3) has three earlier live-head zeros. The multiplier vanishes identically, so the first nonzero input at the fourth proves its actual diagonal zero. Its head has not yet been assumed live.

## 3. A third explicit row is impossible

Assume the third numerical diagonal is zero. Normalize the heads of the first three rows to one by diagonal similarity commuting with the clock. Write \(r_i=\beta_i/W_i\) for their scalar ratios in the original compressed coordinates, all nonzero. Denote the highest divided difference on the first \(m\) distinct live-head labels by \(\delta_m\); its coefficient at a label \(x_i\) is \(1/\prod_{j\ne i}(x_i-x_j)\).

The functional \(\delta_3 T\) is supported on the first two rows (actual explicitness at the third). It annihilates the constant mark by (2), and so equals \(k_3\delta_2\) on that prefix. With \(B_j=\delta_3(r x^j)\) and \(z=c\), the true scalar reads on **unanchored** monomials \(x^j,0\le j\le4\) (their errors affine) give
\[
                ((j+1)k_3-1)B_{j+1}=(j+1)k_3 z B_j ,
                                           \qquad 0\le j\le4 .
\tag{4}
\]
Here and below \(\delta_{m-1}(r x^j)=\delta_m((x-x_m)r x^j)\) by the exact divided-difference coefficients.

First suppose the fourth head is live and normalize it to one too. Its diagonal is zero by §2. The functional \(\delta_4 T\) on the four distinct head labels is supported on the first three and annihilates the constant and linear marks by (2), hence equals \(k_4\delta_3\). With \(M_j=\delta_4(r x^j)\), \(t=d\), the true scalar laws through degree five (quadratic errors killed by \(\delta_4\)) give
\[
                ((j+1)k_4-1)M_{j+1}=(j+1)k_4 t M_j ,
                                          \qquad 0\le j\le5 .
\tag{5}
\]
If \(k_4=0\), the moments \(M_1,\ldots,M_6\) vanish, impossible by four-node Vandermonde on the nonzero weights of \(x r\). Thus \(k_4\ne0\). Put \(S=1/k_4\). By (5) and the divided difference identity,
\[
                    B_j=M_{j+1}-t M_j= S M_{j+1}/(j+1)
                                         \quad(0\le j\le5).
\]
Substitute this into (4) and apply (5) at the next index, obtaining
\[
   \big(((j+1)k_3-1)t-(j+2-S)k_3 z\big)M_{j+2}=0,
                                      \qquad0\le j\le4 .
\tag{6}
\]
Since \(t\ne0\), (5) backwards shows \(M_6\ne0\) (otherwise all moments vanish). Thus (6) at \(j=4\) forces \(k_3\ne0\). The coefficient is affine in \(j\) with nonzero slope \(k_3(t-z)\), since the proper labels are distinct. Its unique zero is at \(j=4\), so \(M_2,M_3,M_4,M_5=0\); backwards (5) also gives \(M_1,M_0=0\). This contradicts the four-node Vandermonde rank and the nonzero scalar ratios.

If instead the fourth is head-dead, its actual row functional (supported on the first three since its diagonal is zero) annihilates both marked inputs \(W,XW\) by (2): the actual outputs have a head factor. Its support and this two-moment kernel make it a scalar multiple of \(\delta_3\). Applying all six unanchored scalar monomials with degrees zero through five gives
\[
                     B_j=\lambda t^{j+1}/(j+1)
                               \quad(0\le j\le5),\qquad\lambda\ne0 ,
\]
where \(t=d\ne0\); the row multiplier is nonzero because the exact scalar primitive at this nonzero proper label is nonzero. Substitution in (4) gives
\[
                      ((j+1)k_3-1)t=(j+2)k_3 z\qquad(0\le j\le4).
\]
Subtract consecutive indices: \(k_3(t-z)=0\). Since \(t\ne z\), this would give \(k_3=0\) and hence \(t=0\), impossible. The third explicit branch is excluded with either fourth head status.

## 4. A third implicit row forces an exact four-node primitive fit

Assume the third diagonal is nonzero. On the two-dimensional scalar family \((x-a)(x-b)\mathcal P_1\), the actual affine error in (2) has a linear leading coefficient (the multiplier is unique on the at least three distinct live heads). Its kernel contains a nonzero polynomial \(p\), whose first primitive error is constant. By the second line of (3), its commutator has two earlier live-head zeros, hence is identically zero. The nonzero third diagonal forces \(p(c)=0\). Thus \(p\) is a nonzero multiple of \(V_3\), and the scalar input \(\beta V_3\) has a constant primitive error. Its input is zero through the first three and its output also zero at the explicit fourth. Therefore
\[
                       \beta_i JV_3(x_i)=H W_i
                            \quad(i=1,2,3,4),\qquad H\ne0 .
\tag{7}
\]
The constant \(H\) cannot vanish, as the primitive values would all be zero at the first three proper labels with derivative zero there and at the origin in degree four. Write \(w_i=W_i/\beta_i\) for the first four proper rows (all scalar bases are nonzero, even if \(w_4=0\) as yet).

Consider the three-dimensional parameter space of inputs \(f=\beta p-WR\), \(p\in\mathcal P_4\) unanchored and \(R\) constant, with zero values on the first three rows. The three input constraints are independent by scalar interpolation at \(a,b,c\); the projection to the scalar parameter \(p\) is injective because the first three heads are live. Every such output is zero through the fourth row by actual explicitness, and its actual affine-marked primitive error means the scalar primitive evaluations at the four proper labels lie in a subspace of dimension at most two (multiples of one affine head polynomial). Thus there is a nonzero scalar member with all four primitive values zero. The primitive has degree at most five and origin zero, so it is \(Jp=\lambda x V_4\), \(\lambda\ne0\), where
\[
                                V_4=(x-d)V_3 .
\]
On the first three labels differentiation and the zero-input constraints give \(\lambda x_i V_4'(x_i)=w_i R\). These scalar values are nonzero, so \(R\ne0\), and for some \(k\ne0\),
\[
                           w_i=k x_i V_4'(x_i)\quad(i=1,2,3).
\tag{8}
\]

There is a fifth row. We earn its actual zero diagonal in every placement. If it is a fresh proper label, use scalar \(\beta V_4\) of degree four, zero through the first four, with the quadratic commutator (3) killed by its first three live-head zeros. If it is any extra, interpolate the four ratios \(w_i\) (including a possible zero \(w_4\)) by \(P\in\mathcal P_3\), and use \(\beta P-W\). Its inputs vanish through the fourth, its commutator is quadratic with the same three earlier live-head zeros, and its fifth value is nonzero (a head-only row, including zero, or an independent local repeat). The first nonzero input proves the fifth explicit in either case.

Now take the dimension-four parameter space \(p\in\mathcal P_5, R\in\mathcal P_1\) with \(\beta p-WR=0\) on the first four proper rows. Scalar projection is injective since three distinct earlier live heads force a pure affine mark zero. Its actual outputs vanish through the explicit fifth and fit quadratic marks by (2).

* If the fifth is a new proper label \(e\), the five primitive evaluations have image of dimension at most three on that parameter space. Thus the scalar primitive kernel contains a nonzero polynomial \(Jp=\mu x V_5\) with \(V_5=(x-e)V_4, \mu\ne0\). On the first three rows, their zero-input conditions and (8) imply \(R(x_i)=(\mu/k)(x_i-e)\), so this is the exact affine \(R\) everywhere. Its value at \(d\) is nonzero and the fourth zero-input condition yields \(w_4=k d V_4'(d)\).
* If the fifth is an extra at \(e\), each output multiplier gains the root \(e\) by the actual head-only or independent repeat comparison. The primitive evaluation map on the four proper labels therefore has image dimension at most two, leaving a kernel of dimension at least two in the scalar parameter space. The entire ambient scalar primitive kernel is exactly the two-dimensional space \(xV_4\mathcal P_1\) (degree at most six, zero at origin and four proper nodes), so that whole kernel occurs among the allowed parameters. In particular choose the nonzero primitive \(Jp=xV_4\). On the first three labels its zero-input conditions give \(R(x_i)=1/k\); hence \(R=1/k\) constant, and again the fourth input forces \(w_4=k d V_4'(d)\).

Thus in either placement the fourth head is live and
\[
                         w_i=k x_i V_4'(x_i)\quad(i=1,2,3,4).
\]
Combine with (7): dividing only by the nonzero proper labels, the two cubic polynomials \(JV_3(x)/x\) and \(Hk V_4'(x)\) agree at four distinct points, so agree identically. Leading coefficients give
\[
                          JV_3(x)=xV_4'(x)/16 .
\tag{9}
\]
Here the primitive has an origin root even though \(V_3\) is unanchored. Differentiate (9), using \(V_4=(x-d)V_3\), to obtain
\[
               x(x-d)V_3''+(3x-d)V_3'-15V_3=0 .
\]
Comparison of the lower coefficients of monic cubic \(V_3\) gives the exact formula
\[
                        V_3=x^3-\frac{9d}{7}x^2
                                     +\frac{3d^2}{7}x-\frac{d^3}{35}.
\tag{10}
\]

## 5. The fifth and sixth chronology is now impossible

The actual scalar inputs \(\beta V_4\) and \(\beta xV_4\) vanish through the first four proper rows, and both their outputs are also zero at the explicit fifth. Their true errors are affine and quadratic respectively by (2). Let the opposite error multipliers be \(R_1,R_2\), so that zero outputs mean \(\beta_i JV_4(x_i)=W_i R_1(x_i)\) and similarly for \(xV_4\). Since all four initial heads are live, (7) and the exact polynomials (10) determine both multipliers uniquely:
\[
             R_1=H L_1,\quad R_2=H L_2,\qquad
               L_1=\frac{16}{15}(x-d),\quad
               L_2=\frac4{45}(x-d)(15x-d).
\tag{11}
\]
Indeed these give \(JV_4-L_1 JV_3\) and \(J(xV_4)-L_2 JV_3\) divisible by \(V_4\), as checked by exact polynomial arithmetic. The degrees one and two give uniqueness on the four distinct initial head labels. The same replay verifies the crucial exact identity
\[
              L_1 J(xV_4)-L_2 JV_4
                             =-\frac4{45}x(x-d)^3V_3 .
\tag{12}
\]

If the fifth is a fresh proper label, its scalar base is nonzero; eliminating its head from the two actual zero primitive outputs by (11) forces the left side of (12) zero at that label, impossible for a fresh nonzero clock distinct from all four. If the fifth is an extra, its head-only or local independent repeat zero-output comparison forces \(R_1\) zero at that label. By (11) the only root is \(d\), so it must be precisely the independent same-clock peer of the fourth. This uses no division by a head value at the fifth.

The sixth row exists by scalar moment positivity. If it is an extra, the scalar input \(\beta V_4\) is zero throughout the prefix through that row. Its primitive output is therefore zero there, forcing the same root \(d\) of \(R_1\) by the extra comparison. A third independent local pair at \(d\) is impossible by the causal trace compression. Consequently the sixth is a new proper label. The scalar input \(\beta V_4\) first becomes nonzero there, its quadratic commutator (3) vanishes on the first three distinct live heads and hence globally, so this sixth diagonal is zero. Both scalar outputs for \(V_4,xV_4\) are now zero there too, contradicting (12) at the new proper label exactly as before.

This excludes the implicit-third branch as well. The universal no-base-live-zero bank (2) is thus impossible. It was earned in the last remaining non-C(2) zero-pool M6 two-core allocation in §1, completing the theorem.

## Replay

The mathematical proof uses the preceding genuine rank dispatch and fixed-grid/zero-pool endpoints, pinned byte-exactly. The new replay checks (9)--(12) by exact rational polynomial arithmetic at \(d=1\), with all other nonzero \(d\) obtained by the homogeneous rescaling \(x=d s\). No numerical tableau, unknown clock or coefficient is reduced modulo a prime. This is an exact written mathematical exclusion, not yet a whole-tableau Lean certificate or any unrestricted stronger stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
