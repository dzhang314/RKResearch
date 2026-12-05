# A generic four-mask, one-cut obstruction: the fourth proper head must be live

**Standalone array theorem.** Let \(T\) be a real lower triangular array in its actual physical order, with numerical clock matrix \(C\), a head vector \(\mathbf h\), literal first zero row at clock zero and first head value zero. There are at least five distinct nonzero numerical clocks. Each numerical clock occurs at most twice; when repeated, its two actual head values differ. Write \(Jp(X)=\int_0^X p(x)\,dx\), and let scalar polynomial expressions on the array denote their actual clock evaluations. Assume the genuine laws
\[
 \begin{array}{ll}
 Tp-Jp\in\mathbf h\mathcal P_2,&\deg p\le6,\\
 T\mathbf h,\ T(C\mathbf h)\in\mathbf h\mathcal P_2,\\
 Tp-Jp\in\mathbf h\mathcal P_1,
                  &\deg p\le5,\ \lambda(p)=0,
 \end{array}
\tag{1}
\]
where \(\lambda\) is some linear functional on the degree-at-most-five scalar polynomials, possibly zero. Then the fourth distinct nonzero numerical debut in actual physical order has **nonzero head**.

Unlike earlier mesh-specific fourth-head arguments, no rational profile of the head, Gauss-compatible ordinary weight, terminal mark, or fifth diagonal is needed. This follows purely from the paid quadratic band through degree six and the one-cut affine band. In particular it applies to the two residual fifth ranks of the [zero-eight exact-pair case](../dirk14-width-twenty-nonterminal-zero-eight-c2-exact-pairs/README.md), and the four-axis cases of the [fifteen-live census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md) and [sixteen-live singleton restriction](../dirk14-width-twenty-nonterminal-c2-sixteen-live-invariant-pair/README.md). In those applications, the array is the principal exterior array of the actual tableau, not an asserted smaller RK method. This is an exclusion of the dead-fourth subcase, not the whole stage-count chart.

## 1. Three live heads, then a dead fourth would be explicit

Denote the first three distinct nonzero clock debuts by \(a,b,c\) and their hull by \(V_3\). The family \(p=XV_3q,\ \deg q\le2\), has zero numerical input throughout the physical prefix strictly before the fourth proper debut, including any copies of its three clocks or origin. Its primitive evaluations at \(a,b,c\) have rank three: a kernel primitive of degree at most seven would have double roots at \(0,a,b,c\). The numerical \(T\)-outputs are zero there, so (1) supplies the whole rank three in the quadratic head band. In particular the three actual witness heads are nonzero. If a numerical pair completed anywhere before the fourth debut, the identical scalar primitive values at the two physical peers with unequal heads force every quadratic multiplier for these inputs to vanish at that label, cutting the rank to two. Contradiction. Thus there is no interposed repeat before the fourth proper debut.

Let \(r\ne0\) be the fourth proper debut, and assume its head is zero; let \(e\ne0,r,a,b,c\) be the fifth proper debut. On inputs of degree at most five on the cut \(\lambda(p)=0\), expanding (1) gives the commutator
\[
                          (CT-TC-T^2)p\in\mathbf h\mathcal P_2 .
\tag{2}
\]
Indeed the first scalar primitive error has an affine multiplier; advancing or multiplying it by \(X\) uses the quadratic band and the two head laws; the other scalar applications have degree at most six, and \(XJ-JX=J^2\) cancels the scalar terms.

If the fourth diagonal were nonzero, apply (2) to \(XV_3\mathcal P_1\) on the cut. At the three earlier live heads the commutator is zero by actual input-prefix zeros, so its quadratic multiplier is zero everywhere. Its literal fourth pivot value would be minus the square of this diagonal times its input value. The cut restricted to that two-dimensional space must therefore be proportional to evaluation at \(r\), nonzero, and \(XV_4=X(X-r)V_3\) belongs to the cut. Applying (2) to \(XV_4\) forces the actual fifth diagonal zero in the same way, even if copies of earlier clocks or a later numeric origin intervene.

But a dead fourth and explicit fifth cannot coexist. Let \(D\) be the set of completed numerical repeated labels strictly before the fifth debut (including the origin if repeated). Write \(s=|D|\). Use pairs \(f\in X\mathcal P_5,\ q\in\mathcal P_1\) such that \(q|_D=0\) and \(f\) agrees with \(\mathbf h q\) at the first four proper distinct witness rows. This gives dimension at least \(6+\max(0,2-s)-4\), and projects injectively to \(f\) since the first three nonzero heads would force an affine \(q\) to vanish at three distinct labels if \(f=0\). The numerical input \(f-\mathbf hq\) is zero throughout the strict fifth prefix including any repeated labels, and has zero numerical \(T\)-output through the fifth because it is explicit. Its primitive evaluation vector on the five proper labels is in the quadratic head band by (1). At each completed repeat the multiplier has a root by the unequal heads. Its rank is therefore at most \(\max(0,3-s)\). The displayed input dimension exceeds this for every \(s\ge0\). Hence some nonzero \(f\) has primitive zero at all five proper labels. Its primitive also has a double root at origin, with degree at most seven, so
\[
                       Jf=\kappa X^2 V_5,\qquad\kappa\ne0
\]
for their five-label hull \(V_5\). Its derivative at \(r\) is nonzero, contradicting \(f(r)=h_r q(r)=0\). This proves that a dead fourth must itself be explicit; the argument uses no fifth head. Repetitions in this part have not been silently skipped.

## 2. The dead explicit fourth fixes the actual three donor values

Normalize the fourth clock to one by dilating all numerical clocks and \(T\) by \(1/r\). These preserve (1) (scalar primitive rescaling and the head multiplier degrees), regardless of the sign of \(r\). Keep \(X\) for the normalized variable, and let \(t_1,t_2,t_3\) be the first three proper distinct clocks; their monic hull is \(U\).

At the dead, explicit fourth row the true scalar primitive is exact through degree six. Its earlier exterior inputs have only the literal origin and three distinct proper donor clocks, with no repeats before this fourth. For \(XU\mathcal P_2\), all previous inputs vanish, and the fourth diagonal is zero. Thus \(U\) is orthogonal to \(\mathcal P_2\) for \(x\,dx\) on \([0,1]\), and the positive Gram gives the unique monic cubic
\[
                        U=X^3-\frac{12}{7}X^2+\frac67 X-\frac4{35}.
\tag{3}
\]
The actual fourth-row taps \(T_{4,i}\) at the three donors, multiplied by their normalized clocks \(t_i\), are precisely the degree-five three-node quadrature weights \(\lambda_i\) for \(x\,dx\) (apply the scalar primitive to \(Xp,\deg p\le5\)). Each is strictly positive by integrating the square of its degree-two cardinal polynomial, and all \(t_i\ne0\).

Both \(T\mathbf h\) and \(T(C\mathbf h)\) vanish at this dead fourth by (1). Thus the three actual marked taps \(T_{4,i}h_i\) annihilate scalar degrees zero and one at the donor clocks. They are nonzero since those taps and donor heads are nonzero, hence proportional to \(1/U'(t_i)\). Rescale the head by that common nonzero proportion. Define
\[
                 N(X)\coloneqq\int_0^1 x\,\frac{U(x)-U(X)}{x-X}\,dx
                           =\frac{42X^2-44X+9}{84}.
\tag{4}
\]
This is an ordinary polynomial integral (the quotient is polynomial). The quadrature weights satisfy \(\lambda_i=N(t_i)/U'(t_i)\). Therefore the actual scaled heads at the first three proper donor rows are
\[
                                    h_i=\frac{t_i}{N(t_i)}.
\tag{5}
\]
The denominators are nonzero by the cardinal-square weights. The fourth head is zero, and the literal origin head is still zero.

For any scalar polynomial \(P\) with \(P(0)=0\), define its quadratic donor primitive multiplier
\[
                          R_P=\operatorname{rem}_U\!\left(N\,\frac{JP}{X}\right).
\tag{6}
\]
Whenever its compensated physical inputs vanish through those three donors and its desired primitive defect is in the quadratic band, this is the uniquely required multiplier on those rows, by (5). For the scalar input \(p=X(X-1)U\), of degree five, all values are zero at origin and the first four proper labels. The computation (6) gives
\[
                                R_p=-\frac{15X-14}{220500}.
\tag{7}
\]
It is nonzero at all five of those numerical labels: its sole root \(14/15\) has \(U(14/15)=128/23625\ne0\), and differs from zero and one.

If a repeated label occurred between the fourth and fifth proper debuts, the scalar input \(p\) would be zero at its two actual peers and throughout their preceding prefix. The zero numerical outputs and equal scalar primitives, together with unequal heads, force \(R_p\) to vanish at their label. By (7) this is impossible (including the later origin case). Hence the prefix preceding the fifth consists of just the literal origin and the four distinct proper rows. All earlier omitted original masks were paid in the principal array laws (1).

## 3. Two primitive comparisons without any division by the fifth head

Define the degree-four scalar polynomial
\[
                        W\coloneqq -420X(X-1)(5X^2-5X+1).
\tag{8}
\]
It vanishes at origin and the dead fourth, and \(NW-X\) is divisible by the cubic \(U\). Thus it agrees with the actual head at every one of the first four proper rows, and at origin, by (5). Let \(e\) now be the normalized fifth distinct nonzero proper clock and \(\delta\) its actual diagonal, with no assumption on its head or on \(\delta\).

Use the two scalar inputs \(p,Xp\), of degrees five and six. They vanish through the entire preceding prefix, and their numerical \(T\)-values at \(e\) are \(\delta p(e),\delta e p(e)\). Their true discrepancies in (1) give
\[
                       J^2p(e)
                              =h_e(eR_p(e)-R_{Xp}(e)).
\tag{9}
\]
This is obtained by multiplying the first primitive equation by \(e\) and subtracting the other; it spends the quadratic band only.

Similarly compare the actual numerical inputs \(W-\mathbf h\) and \(XW-C\mathbf h\) using the scalar and head laws (1). Their numerical values are zero through the entire preceding prefix by (8), so at the fifth their outputs are \(\delta(W(e)-h_e)\) and \(\delta e(W(e)-h_e)\). The ordinary scalar primitive \(JW\) and \(J(XW)\) discrepancies after these compensated inputs are in the quadratic band; at the first three donors their multipliers are exactly (6), since the compensated inputs and images vanish there. Subtracting the two fifth equations after the same multiplication gives
\[
                       J^2W(e)
                              =h_e(eR_W(e)-R_{XW}(e)).
\tag{10}
\]
No division by the fifth head, diagonal or any fifth multiplier has occurred.

The compact exact polynomial calculation from (3)--(8) gives
\[
 \begin{split}
 J^2p(X)(XR_W-R_{XW})
           -J^2W(X)(XR_p-R_{Xp})
       &=\frac{X^3(X-1)^3(35X^3-60X^2+30X-4)}{2940}.
 \end{split}
\tag{11}
\]
By (9)--(10) the left side is zero at \(e\), but (11) is nonzero there because the fifth proper debut is different from origin, the actual fourth clock one, and each of the three donors. This is a contradiction. The fourth head is therefore necessarily nonzero.

## 4. Physical transfers

For the cited four-literal-mask one-cut charts, omit the four pure axes \(K_*\subset F_6\) in the actual principal array. The genuine degree-six scalar error and the omitted correction are in \(F_7\) because \(AK_*\subset F_7\), giving the quadratic law. The head and its first clock multiple are actual \(F_6\), giving the two marked laws. The dimension-three \(F_5\cap K_*\) defines a single linear cut on the mask scalar values; if the cut vanishes the omitted input is in \(F_5\) and the primitive error is affine, exactly (1).

The sole actual first origin lies outside the four selected masks and has zero head by \(C(2)\). Equal-clock exterior peers, if any, have unequal heads (exact pairs directly; otherwise equality would place the coordinate difference in the true \(M_6=d\mathcal P_4\) despite too many other dirty labels, or a nonzero coordinate where \(d=0\)). Hence all hypotheses of this lemma hold for those stated four-mask branches, including a later dirty origin and an interposed proper repeat. No inference is made on the five-dimensional exterior pure band, triple-label cases, or the width-20 rank windows where these hypotheses are not paid.

## Replay

The shared verifier pins the exact rank and one-cut inputs. The two exact modes check the weight-\(x\) cubic, donor numerator and interpolant, all no-repeat coefficient guards, and the final undivided identity (11). The actual rank and chronology proof above is mathematical, not a native Lean theorem or unrestricted stage lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
