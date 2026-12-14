# No adjacent terminal double with clock 1 in scalar homogeneous ERK6

**Result.** A six-stage explicit tableau of scalar time-dependent homogeneous order at least six cannot have exactly five distinct abscissae with the last two equal and a clock equal to \(1\). The argument works over characteristic-zero fields (including all ordered fields). It is a written proof with a small exact rational-algebra replay, not a Lean result or a classification of all five-clock tableaux.

Use the nonzero row \(r=\mathbf b^{\mathsf T}(A+C-I)\) and the moment identities from the [fixed-clock pole proof](ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md). With exactly five distinct clocks, \(r\) vanishes on every clock function by interpolation in degrees at most four. Thus it is supported on the unique doubled clock and is a nonzero signed pair there. The doubled clock is not \(1\): if stage six is a singleton, its zero residual forces \(c_6=1\), which would not be a singleton; if stage six is a copy of \(1\), its residual \(-b_6(1-c_6)\) is again zero. Here \(b_6\) and the adjacent subdiagonal entries are nonzero by the tall path. More generally the second copy cannot be before stage four: \(rA\) kills \(\mathbf 1\) and the clock vector, and has a nonzero last entry at the stage preceding the second copy. If there are at most two preceding stages, those two vectors span their clock functions. The vanishing on the clock vector follows from the first three coefficients of the shared resolvent identity, since \(A+C\) sends \(\mathbf1\) to twice the clock vector and \(r\) kills the degree-two clock function.

## 1. The terminal condition leaves one clock parameter

Write \(x=c_5=c_6\) and \(\{0,1,a,b\}\) for the distinct first four abscissae. Let \(S=a+b,\ T=ab\). For \(F(t)=t(t-1)(t^2-St+T)\), quadrature gives \(\int tF=x\int F\). Also \(D=\int(1-t)F=(\mathbf b^{\mathsf T}\!A)_5 F(x)\ne0\). All integrals are on \([0,1]\) and mean their rational polynomial functionals over the field. The shared terminal condition \(H(0)=D\) for the adjacent repeat gives the second identity below (equivalently expand \(Q_x'(0)=D\)):
\[
 \begin{split}
 (3-5x)S+(10x-5)T&=2-3x,\\
 (15x-15)S+(45-60x)T&=3x-5.
 \end{split} \tag{1}
\]
Their determinant is \(30\Delta\), where \(\Delta=5x^2-6x+2\). If it vanished, the first Cramer numerator would give \(30x^2-38x+13=0\). Its difference from \(6\Delta\) is \(1-2x\), and \(\Delta(1/2)=1/4\). Thus
\[
 S=\frac{30x^2-38x+13}{6\Delta},\qquad
 T=\frac{30x^2-41x+15}{30\Delta}. \tag{2}
\]
In particular there is no division by \(2x-1\).

## 2. The first four rows and a centered cube restrict \(x\) to a finite exact list

Consider the five distinct clocks in chronological order (delete the last copy of \(x\)). Put \(\Pi(t)=\prod_z(t-z)\), \(J(z)=\int\Pi(t)/(t-z)\), and \(m_z=J(z)/\Pi'(z)\). These are aggregate quadrature masses. For two distinct clocks let \(W_{st}\) be the total weight of the unordered pairs of those clocks. The pair moment formula in the [shared tail proof](ERK6-SCALAR-HOMOGENEOUS-SHARED-TAIL.md) gives
\[
 W_{st}=m_s m_t+
 \frac{(L(s)+L(t))/2+(s-t)^2[\mu+\nu(s+t)]}{\Pi'(s)\Pi'(t)},
 \tag{3}
\]
where the cubic \(L\) takes value \(-J(z)^2\) at the four singleton clocks. The second and third stage row sums are \(W_{0c_2}=m_{c_2}c_2\) and \(W_{0c_3}+W_{c_2c_3}=m_{c_3}c_3\). The first fixes \(\mu+c_2\nu\), since the coefficient of \(\mu\) is nonzero. After this substitution write the second equation as \(p\nu=h\).

For clock orders \((1,a,b),(a,1,b),(a,b,1)\) after the initial zero, the gcd of the numerator norms of \(p,h\) is a power of \(\Delta\) (respectively \(2,1,1\)). Here a norm is multiplication by the expression with \(a,b\) interchanged, reduced via \(a^2-Sa+T=0\). The only denominators so far are \(\Delta\), nonzero differences of clocks, and nonzero integers, also nonzero under the interchange. Hence \(p=0\) would force \(h=0\), impossible. When the three nonorigin singleton masses are nonzero, all first-four off-diagonal entries are therefore known: \(A_{ji}=W_{c_i c_j}/m_{c_j}\) for \(i<j\le4\).

Test the scalar rate proportional to \(t-x\). It kills the two terminal stages. The cubic response must be \((1/2-x)^3/6\), since all homogeneous cubic jet monomials involving only \(X_0,X_1\) have weight at most six. Its computed coefficient on the remaining four stages is
\[
 \sum_{i<j<k\le4}m_{c_k}A_{kj}A_{ji}(c_i-x)(c_j-x)(c_k-x). \tag{4}
\]
The checker uses \(pA_{ji}\), computed from (3) with \(p\nu=h\) and no division by \(p\). It then subtracts the target after multiplying by \(p^2\). Thus even if the conjugate chronological determinant vanishes, the *scaled* residual and its quadratic norm are defined there. The remaining denominators use only \(\Delta\), clock differences, and nonzero masses at singleton clocks, all safe at both conjugates. The norm numerator factors as a power of \(\Delta\) times one irreducible, of degree \(18,22,16\) in the three chronologies. No root approximations are used.

## 3. Reconstruct the fifth row and contradict the terminal identity

At the repeated pole \(\theta=1/x\), only paths containing both stage five and stage six contribute to the numerator. Their common tail is the adjacent edge and final weight, with nonzero product \(b_6a_{65}\). The result, after division by the universal factors and normalization at \(u=0\), forces the stage-five incoming polynomial
\[
 F_5(u)=\frac{(1+u)\,[Q_x(u)/u]}{Q_x'(0)}. \tag{5}
\]
At the same pole the four previous stages have responses \(uV_i(u)\), where \(V_i=(1+u\sum_{j<i} A_{ij}V_j)/(x-c_i)\). Thus \((F_5-1)/u=\sum_{i=1}^4 A_{5i}V_i\). Their degrees \(0,1,2,3\) follow from the nonzero adjacent taps, so descending coefficients give the fifth row uniquely.

Let \(A_0,C_0\) be the first-five-stage matrices and \(\ell\) the difference of the last two rows of \(A\), restricted to coordinates \(1,\ldots,5\). In the coordinates “first five, then last minus fifth,” \(A+C\) has blocks \(A_0+C_0,0,\ell,x\). Because the first five coordinate coefficients of the transformed \(r\) vanish, \(\mathbf b\) in these coordinates gives \(b_6\ell=\mathbf m^{\mathsf T}(I-C_0-A_0)\). The exact rate with pole amplitude \(u=1\) gives \(r(I-\theta(A+C))^{-1}\mathbf1=0\), since one clock is \(1\) (equation (7) of the shared tail proof). The signed-pair coefficient \(r_6\ne0\) then implies \(\ell(I-\theta(A_0+C_0))^{-1}\mathbf1=0\). Its coefficient of \(\theta^2\), using \(A_0\mathbf1=C_0\mathbf1\), requires
\[
 \mathbf m^{\mathsf T}(I-C_0-A_0)(A_0C_0\mathbf1+C_0^2\mathbf1)=0. \tag{6}
\]
The checker evaluates (3) and (5) over the exact rational number field of each irreducible from (4), with the quadratic relation for the two other clocks adjoined. Every required division is verified by its nonzero norm, covering either root in every characteristic-zero embedding; the left-hand side of (6) has nonzero norm in each of the three checks.

## 4. Zero singleton masses

The same \(J\) formula gives \(J(a)J(b)=-(5x^2-5x+1)/3600\) and \(J(1)=-(30x^3-56x^2+36x-9)/(360\Delta)\). The two numerator polynomials are coprime irreducibles. In the quadratic case the zero-mass clock is \((x+2)/6\) and the other is \(1-x\), as follows from the linear expression for \(J(a)\) in \(a\), with slope \((2x-1)/12\). Exactly one of the three nonorigin singleton masses vanishes. The same exact fields, with no division by that mass, give the following contradictions:
- If the stage-two mass is zero, use \(A_{21}=c_2\) instead of dividing by the mass. The other rows still follow from the pair weights, and the centered cube fails.
- At a later zero-mass singleton, every pair into its stage from an earlier singleton has zero weight. Either \(p=0,\ h\ne0\), or a required zero pair has nonzero scaled weight in (3).

The six quadratic chronologies (the zero-mass clock named first in the replay) give cube, cube, pair, pair, singular pivot, pair. The three cubic chronologies give cube, pair, pair. No zero mass at the origin has to be excluded or divided by. This completes the stated adjacent-terminal-repeat case only.

The [exact replay](verify-erk6-adjacent-terminal-double-clock-one.py) uses SymPy and checks the stated polynomial degrees, endpoint obstructions, and zero-mass cases.
