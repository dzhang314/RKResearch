# One omitted stage yields a shared amplitude condition

There is a clock-only test on the generic nonzero-tap \((4,6)\) chart that does not reconstruct \(A_{42}\) or divide by the repeated mass \(m_x\). It comes from the constant and linear terms of the scalar rational response at one below the full tall length. The same argument applies to every repeat chronology, including one whose repeated clock is zero.

## The shared identity

Suppose an explicit \(n\)-stage tableau has formal scalar homogeneous order at least \(n\). For each stage \(j\), let \(\gamma_j\) be the weight of the chronological path through all stages except \(j\), divided by the full tall path weight \(1/n!\). Then
\[
 \sum_j\gamma_j=n,\qquad
 \sum_j c_j\gamma_j=n\sum_j c_j-\binom n2. \tag{1}
\]
This holds over a nonzero commutative unital coefficient ring whenever the order equations are paid: the tall equation makes \(n!\) and the full path weight units. It requires no clock separations.

Indeed, for the rational rate \(\tau/(1-\theta t)\) put \(P(\theta)=\prod_j(1-\theta c_j)\), counting repeats. The coefficient of \(\tau^{n-1}\) in \(P(\theta)R(\tau,\theta)\) is the sum of the one-omission path weights times the omitted factors \(1-\theta c_j\). On the exact side only the order-\((n-1)\) and order-\(n\) terms of the rising-factorial response contribute. Multiplying their coefficient by \(n!\) gives \(n(1-\theta\sum_j c_j)+\binom n2\theta\), which proves (1).

In particular the linear combination
\[
 \sum_{j\ne k}(c_j-c_k)\gamma_j=n\sum_{j\ne k}c_j-\binom n2 \tag{2}
\]
removes any chosen unknown chord \(\gamma_k\). With the first copy of a terminal repeat at stage \(i\), the one-omission ratio involving the unknown \(A_{i,i-2}\) is precisely \(\gamma_{i-1}\). Equation (2) can eliminate it, even in other chronologies. If the full tall product has already determined \(A_{i,i-1}\), the omission paths do not use any other earlier entries of row \(i\). When the same scalar numerator coefficient is already matched at two distinct nonzero clock poles over a field, (1) is redundant: those are its two affine evaluations. At one pole it still has one independent affine coefficient.

## Apply it to the two-clock chart

In \((0,a,b,x,z,x)\), let
\[
 d=a A_{32},\qquad T=m_x(1-x)-W_{xx}=m_z A_{54},
 \qquad \gamma_5=\frac{W_{xx}}{(1-z)T}. \tag{3}
\]
The tall path and the signed-pair adjoint guard make \(d,T,1-z\) nonzero. The omission ratios obey
\[
 \begin{split}
 \gamma_1&=1/a,\qquad
 \gamma_2=(b-A_{32})/d,\qquad
 \gamma_3=A_{42}/(A_{43}A_{32}),\\
 \gamma_4&=720(1-z)d W_{bz},\qquad
 \gamma_6=1/(1-z).
 \end{split}
\]
For \(\gamma_4\), the shortened path replaces \(A_{54}A_{43}\) by \(A_{53}\); use \(b_6A_{65}=m_z(1-z)\) and \(m_zA_{53}=W_{bz}\). Eliminating \(\gamma_3\) with \(k=3\) in (2) gives
\[
 \frac{b(a-b)}{d}
 +(x-b)\left(720(1-z)d W_{bz}+\frac1{1-z}\right)
 +(z-b)\gamma_5
 =6(a+2x+z)-14. \tag{4}
\]
In the generic clock chart, insert \(d=aW_{ab}/m_b\), take \(W_{ab},W_{bz}\) from the first-two-row pair solve, and use \(W_{xx}=q_1/(720\Pi'(x))\). Thus (4) has no table unknowns. To get a symmetric two-clock necessary equation, first clear the denominators, then take the norm under \(a\leftrightarrow b\). In particular, clear \(m_b\) by multiplying (4) by \(d m_b^2\) and substituting \(d m_b=aW_{ab}\); this gives a necessary equality also when \(m_b=0\), though it can then be vacuous. No claim that either the zero-mass or the zero-pivot subchart is eliminated follows from this calculation.

The same condition follows directly by dividing the repeated-pole bridge. Write its normalized incoming quotient as \(1+h_1u+h_2u^2\). Comparing its two high coefficients gives \(h_1/h_2=q_3-(x-z)\gamma_5\), since \(q_4=1\). From the first three rows and the row sum at the first \(x\), the actual incoming coefficients give
\[
 \frac{h_1}{h_2}=(x-b)\gamma_3+\frac{b(x-a)}{d}.
\]
Imposing the unweighted tall-five identity \(\sum\gamma_j=6\) eliminates \(\gamma_3\). Using \(q_3=14-6(a+b+x+z)\) yields exactly (4). Thus the repeated-pole subleading coefficient supplies one affine combination of the omitted-path weights; the unweighted tall-five coefficient is the complementary input. This is a reduction of the regular chart, not an exclusion of its remaining solutions.


## The remaining regular clock lists are finite

The same coefficient comparison also gives a compact equation for the bridge curve itself. Let \(D_0=(x-z)q_1\), \(D_1=(1-z)[720(1-x)J_x-q_1]\), as in the clock-only bridge. The slope \(D_1\) is nonzero on an actual tableau. Solve the two highest coefficients for \(h_2,h_1\), and then use the linear coefficient of the repeated-pole numerator. This gives
\[
 D_1^3-(x-z)q_2D_1^2+(x-z)^2q_1q_3D_1-(x-z)^3q_1^2=0. \tag{5}
\]
There is no division by \(q_1\): at zero direct tap, (5) retains exactly the normalization of the \(q_2\) coefficient. For nonzero tap it is the bridge divisor equation with its spurious universal factor \(q_1\) removed.

Substitute the earlier two linear clock formulas for \(S,V\) into (5). Clear and cancel the clock determinant denominator, then remove the nonzero factors \(x-1,(x-z)^3\). The primitive numerator \(B(x,z)\) is irreducible over \(\mathbb Q\), with bidegree \((9,14)\). This is a sparse polynomial factorization, not a joint resultant with the one-omission equation.

To compare (4) against \(B\) even at zero early mass or a zero chronological pivot, let \(P\) be the actual coefficient of \(\nu\) in the stage-three pair equation after the stage-two substitution. The usual circuit gives the rational expressions \(P W_{ab}, P W_{bz}\) without dividing by \(P\), by substituting \(P\nu=h\). Define \(C=(x-b)/(1-z)+(z-b)\gamma_5-6(a+2x+z)+14\). Multiplying (4) by \(d m_b^2 P^3\) gives the necessary equality
\[
 b(a-b)m_b^2 P^3+
 720(1-z)(x-b)(a P W_{ab})^2(P W_{bz})
 + C P^2 a(P W_{ab})m_b=0. \tag{6}
\]
Every expression in (6) is defined without dividing by \(m_b\) or \(P\). Other denominators consist of clock differences, the clock determinant, the paid integer constants, \(1-z\), and \(T\); all are nonzero on this chart. Taking the quadratic norm using \(a+b=S,\ ab=V\) and clearing those denominators produces a necessary polynomial \(N(x,z)\) over \(\mathbb Q\), including the two early degeneracies. Their positions need not satisfy a nonzero norm guard to be in the zero set of \(N\).

Use the single residue \((x,z)=(16,30)\bmod31\), a zero of \(B\). The clock determinant and the clock differences remain units. The older pair and moment calculation gives \(S,V=9,17\), and the norms of \(P,m_b,d,T,\gamma_5\) there are \(2,23,19,4,10\), respectively. The norm of (4) is \(2\bmod31\), and the norm of the literal cleared expression (6) is \(19\bmod31\). In particular \(N\) can be cleared with a denominator that is a unit at this residue and has nonzero reduction there. This is a nondivisibility certificate: if the primitive \(B\) divided \(N\) over \(\mathbb Q[x,z]\), Gauss's lemma over \(\mathbb Z_{(31)}\) would make its reduction divide the reduction of \(N\). The displayed residue forbids that. No actual tableau is inferred from the modular point.

Since \(B\) is irreducible with positive \(z\)-degree, it and \(N\) have nonzero resultant over \(\mathbb Q(x)\). Its vanishing leaves only finitely many \(x\), whether or not one computes that resultant; the primitive \(B\) in \(z\) then allows only finitely many \(z\) for each \(x\). Regular clock geometry supplies the remaining early clocks by a quadratic. Thus there are finitely many possible regular \((4,6)\) clock lists over characteristic-zero fields. This does not enumerate them, exclude them all, or assert finitely many tableaux on a list.

The exact arithmetic companion `erk6-homogeneous-repeat-four-six-one-omission-check.py` (SHA-256 `a3f3a0f0fe48b9331cb9628d187a04adf486ecb8f2ca5c7dabe2eee86f748f7f`) replays the irreducible bridge and the one finite field check in the same two pinned helper/geometry prefixes as the zero-pair proof. It never constructs the large characteristic-zero numerator \(N\) or its resultant. The only new computation is the sparse bridge factorization and this one fiber.
